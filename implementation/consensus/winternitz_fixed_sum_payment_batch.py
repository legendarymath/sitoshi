"""Compare two one-time chain encodings with a common hash kernel and wire format.

Run from any directory with Python 3.9+, cc, OpenSSL headers and liboqs-python.
All hash-chain keys are deterministic, public benchmark fixtures. The experiment
models preassigned positions in one 64-leaf tree. It does not measure a STARK,
independent-wallet aggregation, Bitcoin transaction weight or restore safety.
"""
import ctypes as ct
import hashlib
import itertools
import json
import math
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'winternitz_fixed_sum_payment_batch.json'
H = lambda value: hashlib.sha256(value).digest()
LABEL = b'Sitoshi/fixed-sum-payment-comparison/v1/'
CHAINS = 24
LEAVES = 64
OPENING = CHAINS * 32
MIXED = (2047,) * 8 + (4095,) * 14 + (511,) * 2
CAP = sum(MIXED) // CHAINS
FIXED = (CAP,) * CHAINS
NAMES = ('mixed_checksum', 'fixed_sum')
CLOCK = time.thread_time_ns

C_SOURCE = r'''
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <stdint.h>
#include <string.h>
const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }
/* Hash tag | public seed | leaf index | chain index | step | chain value.
   All integer fields are big-endian. The caller owns all input/output memory. */
int advance(const unsigned char *seed, uint32_t leaf, const unsigned char *values,
            const uint16_t *begin, const uint16_t *end, unsigned char *out) {
    unsigned char frame[72] = {0};
    memcpy(frame + 1, seed, 32);
    for (unsigned j = 0; j < 4; ++j) frame[33+j] = (unsigned char)(leaf >> (24-8*j));
    for (unsigned c = 0; c < 24; ++c) {
        if (begin[c] > end[c]) return 0;
        frame[37] = (unsigned char)c;
        memcpy(frame + 40, values + 32*c, 32);
        for (unsigned s = begin[c]; s < end[c]; ++s) {
            SHA256_CTX ctx;
            frame[38] = (unsigned char)(s >> 8);
            frame[39] = (unsigned char)s;
            if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, frame, sizeof(frame)) ||
                !SHA256_Final(frame + 40, &ctx)) return 0;
        }
        memcpy(out + 32*c, frame + 40, 32);
    }
    return 1;
}
'''


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def native(directory):
    source = Path(directory) / 'chains.c'
    so = Path(directory) / 'chains.so'
    source.write_text(C_SOURCE)
    subprocess.run(['cc', '-std=c11', '-O3', '-shared', '-fPIC', str(source), '-lcrypto', '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    ptr = ct.POINTER(ct.c_uint16)
    lib.advance.argtypes = [ct.c_char_p, ct.c_uint32, ct.c_char_p, ptr, ptr, ct.c_void_p]
    lib.advance.restype = ct.c_int
    lib.crypto_version.restype = ct.c_char_p
    return lib


def advance(lib, seed, leaf, values, begin, end):
    require(len(values) == OPENING and len(seed) == 32, 'native input length')
    vector = ct.c_uint16 * CHAINS
    out = ct.create_string_buffer(OPENING)
    require(lib.advance(seed, leaf, values, vector(*begin), vector(*end), out) == 1, 'chain interval')
    return out.raw


def bounded_prefix(k, s, cap):
    """Number of k-tuples in [0,cap]^k with coordinate sum <= s."""
    if s < 0:
        return 0
    if s >= k * cap:
        return (cap + 1) ** k
    width = cap + 1
    return sum((-1)**j * math.comb(k, j) * math.comb(s - j*width + k, k)
               for j in range(min(k, s // width) + 1))


def capacity(k, s, cap):
    return bounded_prefix(k, s, cap) - bounded_prefix(k, s - 1, cap)


def choose_sum():
    # Coefficients of (1+x+...+x^CAP)^CHAINS increase to the midpoint.
    lo, hi = 0, CHAINS * CAP // 2
    require(capacity(CHAINS, hi, CAP) >= 1 << 256, 'insufficient encoding capacity')
    while lo < hi:
        mid = (lo + hi) // 2
        if capacity(CHAINS, mid, CAP) < 1 << 256:
            lo = mid + 1
        else:
            hi = mid
    require(capacity(CHAINS, lo-1, CAP) < 1 << 256 <= capacity(CHAINS, lo, CAP), 'sum boundary')
    return lo


def unrank(index, length, total, cap):
    digits = []
    for k in range(length - 1, 0, -1):
        base = bounded_prefix(k, total, cap)
        lo, hi = max(0, total-k*cap), min(total, cap)
        while lo < hi:
            mid = (lo + hi) // 2
            through_mid = base - bounded_prefix(k, total-mid-1, cap)
            if index < through_mid:
                hi = mid
            else:
                lo = mid + 1
        index -= base - bounded_prefix(k, total-lo, cap)
        digits.append(lo)
        total -= lo
    require(index == 0 and 0 <= total <= cap, 'invalid terminal rank')
    return tuple(digits + [total])


def rank(digits, cap):
    total = sum(digits)
    result = 0
    for i, digit in enumerate(digits[:-1]):
        k = len(digits) - i - 1
        result += bounded_prefix(k, total, cap) - bounded_prefix(k, total-digit, cap)
        total -= digit
    return result


def positions(scheme, digest, fixed_sum):
    value = int.from_bytes(digest, 'big')
    if scheme == 1:
        remaining = unrank(value, CHAINS, fixed_sum, CAP)
        return tuple(CAP - d for d in remaining)
    message = []
    for maximum in reversed(MIXED[:-2]):
        value, digit = divmod(value, maximum + 1)
        message.append(digit)
    require(value == 0, 'mixed digest overflow')
    message.reverse()
    checksum = sum(MIXED[:-2]) - sum(message)
    return tuple(message) + divmod(checksum, 512)


def check_encoding(total, digests):
    groups = {}
    for digits in itertools.product(range(4), repeat=5):
        groups.setdefault(sum(digits), []).append(digits)
    for weight, group in groups.items():
        require(capacity(5, weight, 3) == len(group), 'small-space count')
        for i, expected in enumerate(group):
            require(unrank(i, 5, weight, 3) == expected and rank(expected, 3) == i, 'small-space bijection')
    for digest in [bytes(32), b'\xff'*32, *digests]:
        remaining = tuple(CAP-d for d in positions(1, digest, total))
        require(sum(remaining) == total and rank(remaining, CAP) == int.from_bytes(digest, 'big'), 'payment rank')
        mixed = positions(0, digest, total)
        raw = 0
        for digit, maximum in zip(mixed[:-2], MIXED[:-2]):
            raw = raw * (maximum + 1) + digit
        require(raw.to_bytes(32, 'big') == digest and 512*mixed[-2]+mixed[-1] == sum(MIXED[:-2])-sum(mixed[:-2]), 'mixed checksum')
        require(all(0 <= d <= m for d, m in zip(mixed, MIXED)), 'mixed range')


def leaf_hash(seed, i, endpoints):
    return H(b'\x01' + seed + struct.pack('>I', i) + endpoints)


def parent(seed, left, right):
    return H(b'\x02' + seed + left + right)


def next_level(seed, nodes):
    return [parent(seed, nodes[i], nodes[i+1]) for i in range(0, len(nodes), 2)]


def fixture(lib, scheme, digests, total):
    label = LABEL + bytes([scheme])
    seed = H(label + b'public')
    limits = (MIXED, FIXED)[scheme]
    zeros = (0,) * CHAINS
    secrets = [b''.join(H(label + b'start' + bytes([i, c])) for c in range(CHAINS)) for i in range(LEAVES)]
    # Commit every public endpoint before computing any signature.
    start = CLOCK()
    leaves = [leaf_hash(seed, i, advance(lib, seed, i, sk, zeros, limits)) for i, sk in enumerate(secrets)]
    levels = [leaves]
    while len(levels[-1]) > 1:
        levels.append(next_level(seed, levels[-1]))
    keygen_ns = CLOCK() - start
    start = CLOCK()
    signatures, signed_steps = [], []
    for i, digest in enumerate(digests):
        pos = positions(scheme, digest, total)
        signatures.append(advance(lib, seed, i, secrets[i], zeros, pos))
        signed_steps.append(sum(pos))
    sign_ns = CLOCK() - start
    blobs = {}
    for n in (16, 64):
        level = n.bit_length() - 1
        path = b''.join(row[1] for row in levels[level:-1])
        blobs[n] = struct.pack('>4sBB', b'WFS1', scheme, n) + seed + b''.join(signatures[:n]) + path
    return levels[-1][0], blobs, signed_steps, {'full_tree_keygen_cpu_ns': keygen_ns, 'sign_64_cpu_ns': sign_ns,
            'full_tree_keygen_chain_steps': LEAVES * sum(limits), 'sign_64_chain_steps': sum(signed_steps)}


def verify(lib, scheme, blob, digests, total, root):
    n = len(digests)
    depth = LEAVES.bit_length() - n.bit_length()
    if n not in (16, 64) or len(blob) != 38 + n*OPENING + depth*32:
        return False
    if blob[:6] != struct.pack('>4sBB', b'WFS1', scheme, n):
        return False
    seed = blob[6:38]
    limits = (MIXED, FIXED)[scheme]
    nodes = []
    offset = 38
    for i, digest in enumerate(digests):
        pos = positions(scheme, digest, total)
        endpoints = advance(lib, seed, i, blob[offset:offset+OPENING], pos, limits)
        nodes.append(leaf_hash(seed, i, endpoints))
        offset += OPENING
    while len(nodes) > 1:
        nodes = next_level(seed, nodes)
    result = nodes[0]
    while offset < len(blob):
        result = parent(seed, result, blob[offset:offset+32])
        offset += 32
    return result == root


def native_oracle(lib):
    seed = H(b'kernel check')
    values = b''.join(H(bytes([c])) for c in range(CHAINS))
    begin = tuple(250+c for c in range(CHAINS))
    end = tuple(s+(c % 5) for c, s in enumerate(begin))
    expected = bytearray()
    for c in range(CHAINS):
        node = values[32*c:32*c+32]
        for s in range(begin[c], end[c]):
            node = H(b'\x00' + seed + struct.pack('>IBH', 258, c, s) + node)
        expected.extend(node)
    require(advance(lib, seed, 258, values, begin, end) == expected, 'hashlib kernel oracle')


def mldsa(digests):
    with oqs.Signature('ML-DSA-44') as verifier:
        fixtures = []
        for digest in digests:
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(digest)
            require(verifier.verify(digest, sig, pk), 'ML-DSA fixture')
            fixtures.append((digest, sig, pk))
        require(not verifier.verify(H(digests[0]), fixtures[0][1], fixtures[0][2]), 'ML-DSA digest binding')
        result = {}
        for n in (16, 64):
            batch = fixtures[:n]
            samples = []
            for _ in range(8):
                start = CLOCK()
                valid = all(verifier.verify(d, s, p) for d, s, p in batch)
                samples.append(CLOCK()-start)
                require(valid, 'ML-DSA control')
            result[n] = {'verify_cpu_ns': samples, 'signature_payload_B': sum(len(x[1]) for x in batch),
                         'public_keys_B': sum(len(x[2]) for x in batch)}
        return result


def run(lib):
    native_oracle(lib)
    total = choose_sum()
    digests = [H(LABEL + b'payment' + bytes([i])) for i in range(LEAVES)]
    check_encoding(total, digests)
    fixtures = [fixture(lib, s, digests, total) for s in range(2)]
    rows = []
    for n in (16, 64):
        batch = digests[:n]
        samples = []
        counts = {}
        for s in range(2):
            root, blobs, signed, _ = fixtures[s]
            wire = blobs[n]
            require(verify(lib, s, wire, batch, total, root), 'positive payment batch')
            altered = bytearray(wire)
            altered[38] ^= 1
            wrong_digests = [H(batch[0]), *batch[1:]]
            for bad in (bytes(altered), wire[:-1], wire+b'\x00', wire[:-1]+bytes([wire[-1]^1])):
                require(not verify(lib, s, bad, batch, total, root), 'wire mutation accepted')
            require(not verify(lib, s, wire, wrong_digests, total, root), 'wrong digest accepted')
            require(not verify(lib, s, wire, batch, total, bytes(32)), 'wrong root accepted')
            steps = n * sum((MIXED, FIXED)[s]) - sum(signed[:n])
            if s == 1:
                require(steps == n*total, 'fixed verifier work')
            counts[NAMES[s]] = {'wire_B': len(wire), 'verify_chain_steps': steps, 'root_hex': root.hex(),
                                'wire_sha256': H(wire).hex()}
        require(len(fixtures[0][1][n]) == len(fixtures[1][1][n]) < 50000, 'wire budget')
        for pair in range(8):
            order = (pair % 2, 1-pair % 2)
            record = {'order': [NAMES[s] for s in order]}
            for s in order:
                root, blobs, _, _ = fixtures[s]
                start = CLOCK()
                valid = verify(lib, s, blobs[n], batch, total, root)
                elapsed = CLOCK() - start
                require(valid, 'timed verification')
                start = CLOCK()
                for digest in batch:
                    positions(s, digest, total)
                record[NAMES[s]] = {'full_verify_ns': elapsed, 'standalone_decode_ns': CLOCK()-start}
            samples.append(record)
        ratio = statistics.median(p['fixed_sum']['full_verify_ns']/p['mixed_checksum']['full_verify_ns'] for p in samples)
        rows.append({'inputs': n, 'counts': counts, 'samples_thread_cpu_ns': samples, 'median_paired_fixed_over_mixed': ratio})
    return {'status': 'PASS', 'schema': 1, 'rows': rows, 'setup': {NAMES[s]: fixtures[s][3] for s in range(2)},
            'mldsa44_primitive_control': mldsa(digests), 'fixed_digit_cap': CAP, 'fixed_sum': total,
            'fixed_layer_size': str(capacity(CHAINS, total, CAP)), 'preceding_layer_size': str(capacity(CHAINS, total-1, CAP)),
            'mixed_digit_maxima': MIXED, 'digest_corpus_sha256': H(b''.join(digests)).hex(),
            'scope': 'Synthetic one-time keys under a common 64-leaf root; consecutive positions starting at zero. Wire includes scheme, count, seed, openings and sibling nodes. Root and payment digests are verifier inputs. Mixed baseline uses 8 x 11-bit and 14 x 12-bit message digits and two base-512 checksum digits. Both encodings use the same addressed SHA-256 kernel. Full verification includes Python integer decoding, native chain hashing, Merkle checks and parsing. Setup timing excludes derivation of fixture start values. ML-DSA control measures independent primitive calls with resident public keys. No Bitcoin transactions or production security reduction are measured.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as work:
        lib = native(work)
        data = run(lib)
        data['environment'] = {'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
                               'python': platform.python_version(), 'crypto': lib.crypto_version().decode(),
                               'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                               'liboqs': oqs.oqs_version()}
    encoded = (json.dumps(data, indent=2, sort_keys=True)+'\n').encode()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as staged:
        staged.write(encoded)
    os.replace(staged.name, DATA)
    require(DATA.read_bytes() == encoded, 'dataset readback')
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': H(encoded).hex(),
                      'fixed_sum': data['fixed_sum'], 'rows': [{'inputs': r['inputs'], 'counts': r['counts'],
                      'median_paired_fixed_over_mixed': r['median_paired_fixed_over_mixed']} for r in data['rows']]}))


if __name__ == '__main__':
    main()
