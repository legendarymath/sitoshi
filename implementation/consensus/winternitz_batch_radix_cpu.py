"""Measure serialized prefix batches from one 1,024-leaf Winternitz tree.

Synthetic test keys only. Each leaf signs one digest across all replays. The
three addressed SHA-256 constructions are experimental parameter comparisons.
This is neither an RFC WOTS+ implementation nor a Bitcoin script interpreter.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'winternitz_batch_radix_cpu.json'
SIZES = (16, 64, 256, 1024)
HEIGHT = 10
LEAVES = 1 << HEIGHT
NAMES = ('radix16', 'radix4096', 'mixed_11_12', 'mldsa44')
# Widths are in bits, least significant digit first. The second tuple covers
# the complement checksum. Its radix product must exceed the largest sum.
LAYOUTS = (([4] * 64, [4] * 3), ([12] * 22, [12] * 2),
           ([11] * 8 + [12] * 14, [9, 8]))
U8P = ct.c_char_p

C = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>

static unsigned message_len(unsigned suite) { return suite == 0 ? 64 : 22; }
static unsigned width(unsigned suite, unsigned j) {
    if (suite == 0) return 4;
    if (suite == 1) return 12;
    if (j < 8) return 11;
    if (j < 22) return 12;
    return j == 22 ? 9 : 8;
}

static void digits(unsigned s, const uint8_t *msg, unsigned *out) {
    unsigned bit = 0, checksum = 0, m = message_len(s);
    for (unsigned j = 0; j < m; ++j) {
        unsigned w = width(s, j), value = 0;
        for (unsigned b = 0; b < w; ++b, ++bit) {
            if (bit < 256) value |= ((msg[bit / 8] >> (bit % 8)) & 1U) << b;
        }
        out[j] = value;
        checksum += (1U << w) - 1 - value;
    }
    unsigned count = m + (s == 0 ? 3 : 2);
    for (unsigned j = m; j < count; ++j) {
        unsigned w = width(s, j);
        out[j] = checksum & ((1U << w) - 1);
        checksum >>= w;
    }
}

static void digest39(const uint8_t *record, uint8_t *out) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, record, 39);
    SHA256_Final(out, &ctx);
}

/* During fixture setup, traverse each chain once, saving the opening and
   endpoint. During verification, start at the supplied opening. Python checks
   all buffer dimensions before handing a serialized batch to this function. */
uint64_t fold(unsigned suite, unsigned n, const uint8_t *messages,
              const uint8_t *received, const uint8_t *seed,
              uint8_t *created, uint8_t *leaves) {
    unsigned m = message_len(suite), count = m + (suite == 0 ? 3 : 2);
    uint64_t steps = 0;
    for (unsigned i = 0; i < n; ++i) {
        unsigned d[67];
        digits(suite, messages + 32*i, d);
        uint8_t hdr[4] = {'L', (uint8_t)suite, (uint8_t)(i >> 8), (uint8_t)i};
        SHA256_CTX leaf;
        SHA256_Init(&leaf);
        SHA256_Update(&leaf, hdr, sizeof hdr);
        for (unsigned j = 0; j < count; ++j) {
            uint8_t rec[39] = {'S', (uint8_t)suite, hdr[2], hdr[3], (uint8_t)j, 0, 0};
            uint8_t value[32];
            unsigned pos = d[j], end = (1U << width(suite, j)) - 1;
            size_t offset = 32*((size_t)i*count + j);
            if (seed) {
                memcpy(rec + 7, seed, 32);
                digest39(rec, value);
                pos = 0;
                if (d[j] == 0) memcpy(created + offset, value, 32);
            } else {
                memcpy(value, received + offset, 32);
            }
            rec[0] = 'C';
            steps += end - pos;
            for (; pos < end; ++pos) {
                rec[5] = (uint8_t)(pos >> 8);
                rec[6] = (uint8_t)pos;
                memcpy(rec + 7, value, 32);
                digest39(rec, value);
                if (seed && pos+1 == d[j]) memcpy(created + offset, value, 32);
            }
            SHA256_Update(&leaf, value, 32);
        }
        SHA256_Final(leaves + 32*i, &leaf);
    }
    return steps;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def split_integer(value, widths):
    result = []
    for width in widths:
        result.append(value % (1 << width))
        value //= 1 << width
    require(value == 0, 'integer exceeds digit layout')
    return result


def positions(suite, digest):
    msg, check = LAYOUTS[suite]
    values = split_integer(int.from_bytes(digest, 'little'), msg)
    checksum = sum((1 << w) - 1 - digit for w, digit in zip(msg, values))
    return values + split_integer(checksum, check)


def reference_leaf(suite, index, digest, openings):
    widths = sum(LAYOUTS[suite], [])
    prefix = bytes([suite]) + index.to_bytes(2, 'big')
    leaf = hashlib.sha256(b'L' + prefix)
    for j, (w, digit) in enumerate(zip(widths, positions(suite, digest))):
        value = openings[j*32:(j+1)*32]
        chain = b'C' + prefix + bytes([j])
        for step in range(digit, (1 << w) - 1):
            value = sha(chain + step.to_bytes(2, 'big') + value)
        leaf.update(value)
    return leaf.digest()


def parent(suite, level, left, right):
    return sha(b'N' + bytes([suite, level]) + left + right)


def tree(suite, leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        cur = levels[-1]
        levels.append([parent(suite, len(levels)-1, cur[i], cur[i+1])
                       for i in range(0, len(cur), 2)])
    return levels


def header(suite, n):
    # This wire format supports consecutive, aligned prefixes starting at zero.
    # The caller supplies the expected suite, input count, ordered messages and root.
    return b'QW01' + bytes([suite, n.bit_length()-1])


def stride(suite):
    return 32 * sum(map(len, LAYOUTS[suite]))


def fixture(fold, suite, messages, seed):
    size = stride(suite)
    signatures = ct.create_string_buffer(size*LEAVES)
    raw_leaves = ct.create_string_buffer(32*LEAVES)
    setup_steps = fold(suite, LEAVES, messages, None, seed, signatures, raw_leaves)
    openings, raw = signatures.raw, raw_leaves.raw
    leaves = [raw[i:i+32] for i in range(0, len(raw), 32)]
    for i in (0, 1, 63, 255, 1023):
        check = reference_leaf(suite, i, messages[32*i:32*i+32], openings[size*i:size*(i+1)])
        require(check == leaves[i], f'independent endpoint mismatch at {suite}/{i}')
    levels = tree(suite, leaves)
    packets = {}
    for n in (1, *SIZES):
        path = b''.join(levels[h][1] for h in range(n.bit_length()-1, HEIGHT))
        packets[n] = header(suite, n) + openings[:size*n] + path
    return levels[-1][0], packets, setup_steps


def verify(fold, suite, n, messages, root, packet):
    if suite not in range(3) or not 1 <= n <= LEAVES or n & (n-1):
        return False, 0
    h = n.bit_length()-1
    end = 6 + n*stride(suite)
    if (len(messages) != 32*n or packet[:6] != header(suite, n)
            or len(packet) != end + 32*(HEIGHT-h)):
        return False, 0
    raw = ct.create_string_buffer(32*n)
    steps = fold(suite, n, messages, packet[6:end], None, None, raw)
    nodes = raw.raw
    top = tree(suite, [nodes[i:i+32] for i in range(0, len(nodes), 32)])[-1][0]
    for level in range(h, HEIGHT):
        offset = end + 32*(level-h)
        top = parent(suite, level, top, packet[offset:offset+32])
    return top == root, int(steps)


def changed(blob, index):
    result = bytearray(blob)
    result[index] ^= 1
    return bytes(result)


def write_dataset(data):
    DEST.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DEST.parent, delete=False) as temp:
        path = Path(temp.name)
        try:
            temp.write(payload)
            temp.flush()
            os.fsync(temp.fileno())
        except BaseException:
            temp.close()
            path.unlink(missing_ok=True)
            raise
    try:
        os.replace(path, DEST)
    finally:
        path.unlink(missing_ok=True)
    return hashlib.sha256(payload).hexdigest()


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    digests = [sha(b'Sitoshi/radix-batch/message/' + i.to_bytes(4, 'big')) for i in range(LEAVES)]
    # Two edge vectors exercise zero digits, leading padding and checksum carries.
    digests[0], digests[1] = bytes(32), b'\xff'*32
    messages = b''.join(digests)
    batches = {n: messages[:32*n] for n in SIZES}
    seed = sha(b'Sitoshi/radix-batch/PUBLIC-test-key/v1')
    rows = []
    roots, packets, setup_steps, work = {}, {}, {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        src, lib = Path(tmp)/'chains.c', Path(tmp)/'chains.so'
        src.write_text(C)
        cmd = ['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations', str(src), '-lcrypto', '-o', str(lib)]
        subprocess.run(cmd, check=True)
        native = ct.CDLL(str(lib))
        fold = native.fold
        fold.argtypes = [ct.c_uint, ct.c_uint, U8P, U8P, U8P, ct.c_void_p, ct.c_void_p]
        fold.restype = ct.c_uint64
        for s, (mw, cw) in enumerate(LAYOUTS):
            require(sum(mw) >= 256 and (1 << sum(cw)) > sum((1 << w)-1 for w in mw), 'layout capacity')
            roots[s], packets[s], setup_steps[s] = fixture(fold, s, messages, seed)
            p, msg = packets[s][1], digests[0]
            require(verify(fold, s, 1, msg, roots[s], p)[0], 'single opening failed')
            for bad in (p[:-1], p+b'\0', changed(p, 4), changed(p, 5), changed(p, 6), changed(p, -1)):
                require(not verify(fold, s, 1, msg, roots[s], bad)[0], 'bad framing, opening or path accepted')
            require(not verify(fold, s, 1, digests[1], roots[s], p)[0], 'wrong digest accepted')
            require(not verify(fold, s, 1, msg, changed(roots[s], 0), p)[0], 'wrong public root accepted')
            swapped = digests[1]+digests[0]+batches[16][64:]
            require(not verify(fold, s, 16, swapped, roots[s], packets[s][16])[0], 'reordered input digests accepted')
            widths = mw+cw
            for n in SIZES:
                work[s,n] = sum((1 << w)-1-d for digest in digests[:n]
                                for w, d in zip(widths, positions(s, digest)))
        with oqs.Signature('ML-DSA-44') as oq:
            pk = oq.generate_keypair()
            sigs = [oq.sign(m) for m in digests]
            require(not oq.verify(digests[1], sigs[0], pk), 'ML control ignored digest')
            require(len(set(map(len, sigs))) == 1, 'ML control requires fixed-width signatures')
            for n in SIZES:
                samples = [[] for _ in NAMES]
                order = []
                for r in range(len(NAMES)):
                    sequence = [(r+i) % len(NAMES) for i in range(len(NAMES))]
                    order.append([NAMES[s] for s in sequence])
                    for s in sequence:
                        if s == 3:
                            start = time.thread_time_ns()
                            valid = all(oq.verify(digests[i], sigs[i], pk) for i in range(n))
                            elapsed = time.thread_time_ns()-start
                        else:
                            start = time.thread_time_ns()
                            valid, steps = verify(fold, s, n, batches[n], roots[s], packets[s][n])
                            elapsed = time.thread_time_ns()-start
                            require(steps == work[s,n], 'measured chain steps disagree with independent digits')
                        require(valid and elapsed > 0, f'verification failed at {s}/{n}')
                        samples[s].append(elapsed)
                for s, name in enumerate(NAMES):
                    row = dict(inputs=n, implementation=name, cpu_ns=samples[s], timing_order=order,
                               median_verify_ms=statistics.median(samples[s])/1e6)
                    if s == 3:
                        row.update(signature_payload_B=sum(map(len, sigs[:n])), common_public_key_B=len(pk))
                    else:
                        wire = packets[s][n]
                        row.update(serialized_batch_B=len(wire), opening_B=n*stride(s),
                                   authentication_B=len(wire)-6-n*stride(s), header_B=6,
                                   common_root_B=len(roots[s]), verify_chain_steps=work[s,n],
                                   below_50000_B=len(wire)<50000, packet_sha256=sha(wire).hex())
                    rows.append(row)
    at64 = {row['implementation']: row for row in rows if row['inputs']==64}
    require(not at64['radix16']['below_50000_B'], 'radix16 control unexpectedly fits')
    require(all(at64[k]['below_50000_B'] for k in ('radix4096','mixed_11_12')), 'wide batch missed byte target')
    require(at64['mixed_11_12']['serialized_batch_B'] == at64['radix4096']['serialized_batch_B'], 'unmatched byte budgets')
    require(at64['mixed_11_12']['verify_chain_steps'] < at64['radix4096']['verify_chain_steps'], 'mixed encoding failed to reduce chain work on this corpus')
    info = dict(status='PASS', cpu_affinity=cpu, machine=platform.machine(), platform=platform.platform(),
                compiler=subprocess.check_output(['cc','--version'], text=True).splitlines()[0],
                liboqs_version=oqs.oqs_version(), clock='thread_time_ns', rows=rows,
                layouts={NAMES[s]:dict(message_widths=mw,checksum_widths=cw,root=roots[s].hex(),
                                       setup_chain_steps=setup_steps[s]) for s,(mw,cw) in enumerate(LAYOUTS)},
                scope='Synthetic ordered digests and precommitted common root. Batch includes header, every opening and the shared path. The 32-byte root is external. Native SHA-256 chains plus Python framing and Merkle reconstruction are timed. ML-DSA-44 measures liboqs-python verification of individual signatures under one disclosed key and reports payload only. Excludes signing, transaction framing, consensus charges, and script execution. Stateful keys, aligned prefix batches, and experimental chain parameters. No STARK, independent-key aggregation or security-level claim.')
    receipt = write_dataset(info)
    print(json.dumps(dict(status='PASS', dataset=str(DEST.relative_to(ROOT)), sha256=receipt,
                          at_64={k:{field:v for field,v in row.items() if field in ('serialized_batch_B','signature_payload_B','median_verify_ms','verify_chain_steps')} for k,row in at64.items()})))


if __name__ == '__main__':
    main()
