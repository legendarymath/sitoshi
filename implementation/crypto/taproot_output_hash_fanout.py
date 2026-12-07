"""Measure the marginal cost of constructing BIP341 sha_outputs for ordinary payout batches."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import tempfile
import time

import oqs


OUTPUT_COUNTS = (2, 16, 64, 252, 253, 512)
PAYMENTS = 32
REPEATS = 16
ROUNDS = 12
VALUE = 1_000_000
FEE = 1_000
ALGORITHMS = ('Falcon-padded-512', 'ML-DSA-44')

NATIVE = r'''
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <stddef.h>
#include <string.h>

static void hash_bytes(const unsigned char *src, size_t len, unsigned char *out) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, src, len);
    SHA256_Final(out, &ctx);
}

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

/* Each prefix includes the tag hashes, epoch, hash type, version, locktime
   and four input-component hashes. The suffix selects the input and tapleaf. */
void digest_batch(const unsigned char *prefix, const unsigned char *outputs,
                  size_t stride, const unsigned char *cached, const unsigned char *suffix,
                  size_t count, unsigned int repeats, int rebuild, unsigned char *result) {
    unsigned char transcript[202 + 32 + 42];
    for (unsigned int r = 0; r < repeats; ++r) {
        for (size_t i = 0; i < count; ++i) {
            memcpy(transcript, prefix + 202*i, 202);
            if (rebuild) hash_bytes(outputs + stride*i, stride, transcript + 202);
            else memcpy(transcript + 202, cached + 32*i, 32);
            memcpy(transcript + 234, suffix, 42);
            hash_bytes(transcript, sizeof(transcript), result + 32*i);
        }
    }
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def h(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    domain = h(tag.encode('ascii'))
    return h(domain + domain + data)


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def taproot_fixture():
    # Single OP_TRUE leaf with G as the internal key. Used only for the
    # script-path digest fixture. PQ signatures are checked independently.
    prime = 2**256 - 2**32 - 977
    generator = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16),
                 int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))
    order = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
    leaf = tagged('TapLeaf', b'\xc0\x01\x51')
    tweak = int.from_bytes(tagged('TapTweak', generator[0].to_bytes(32, 'big') + leaf), 'big')
    require(tweak < order and (tweak + 1) % order != 0, 'invalid fixture tweak')

    def add(a, b):
        if a is None:
            return b
        if b is None:
            return a
        x, y = a
        z, w = b
        if x == z and (y + w) % prime == 0:
            return None
        numerator, denominator = (3*x*x, 2*y) if a == b else (w-y, z-x)
        slope = numerator * pow(denominator, -1, prime) % prime
        result_x = (slope*slope - x - z) % prime
        return result_x, (slope*(x-result_x) - y) % prime

    point = None
    for bit in bin(1 + tweak)[2:]:
        point = add(point, point)
        if bit == '1':
            point = add(point, generator)
    script = b'\x51\x20' + point[0].to_bytes(32, 'big')
    return script, leaf


def make_payment(slot, n, prev_script, leaf):
    outpoint = h(b'Sitoshi/output-fanout/prev' + u32(slot)) + u32(0)
    sequence = u32(0xfffffffd)
    quotient, remainder = divmod(VALUE - FEE, n)
    outputs = bytearray()
    for recipient in range(n):
        program = h(b'Sitoshi/output-fanout/pay' + u32(slot) + u32(recipient))[:20]
        spk = b'\x00\x14' + program
        outputs.extend(u64(quotient + (recipient < remainder)) + compact(len(spk)) + spk)
    outputs = bytes(outputs)
    tx = u32(2) + b'\x01' + outpoint + b'\x00' + sequence + compact(n) + outputs + u32(0)
    input_hashes = h(outpoint) + h(u64(VALUE)) + h(compact(len(prev_script)) + prev_script) + h(sequence)
    common = b'\x00\x00' + u32(2) + u32(0) + input_hashes
    suffix = b'\x02' + u32(0) + leaf + b'\x00' + u32(0xffffffff)
    domain = h(b'TapSighash')
    return tx, outputs, domain + domain + common, suffix


def digest_from_wire(tx, prev_script, leaf):
    # Independent reader for the supported one-input, native-SegWit fixtures.
    # The output count is on the transaction wire and outside sha_outputs.
    require(tx[4] == 1 and tx[41] == 0, 'unexpected fixture input')
    count_pos = 46
    marker = tx[count_pos]
    if marker == 253:
        n = int.from_bytes(tx[47:49], 'little')
        require(n >= 253, 'nonminimal output count')
        pos = 49
    else:
        require(marker < 253, 'unsupported count width')
        n, pos = marker, 47
    output_start = pos
    total = 0
    for _ in range(n):
        require(pos + 31 <= len(tx)-4 and tx[pos+8:pos+11] == b'\x16\x00\x14', 'invalid payout')
        total += int.from_bytes(tx[pos:pos+8], 'little')
        pos += 31
    require(pos == len(tx)-4 and total == VALUE-FEE, 'output boundary or value mismatch')
    pieces = [b'\x00', tx[:4], tx[-4:], h(tx[5:41]), h(u64(VALUE)),
              h(bytes([len(prev_script)]) + prev_script), h(tx[42:46]), h(tx[output_start:pos]),
              b'\x02', bytes(4), leaf, b'\x00', bytes.fromhex('ffffffff')]
    return tagged('TapSighash', b'\x00' + b''.join(pieces)), n


def build(directory):
    src = Path(directory) / 'digest.c'
    lib = Path(directory) / 'digest.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror',
                    '-Wno-deprecated-declarations', '-shared', '-fPIC', str(src), '-lcrypto', '-o', str(lib)], check=True)
    api = ctypes.CDLL(str(lib))
    pointer = ctypes.c_void_p
    api.digest_batch.argtypes = [pointer, pointer, ctypes.c_size_t, pointer, pointer,
                                 ctypes.c_size_t, ctypes.c_uint, ctypes.c_int, pointer]
    api.digest_batch.restype = None
    api.crypto_version.argtypes = []
    api.crypto_version.restype = ctypes.c_char_p
    return api


def run_cell(api, n, prev_script, leaf, signers):
    raw = [make_payment(i, n, prev_script, leaf) for i in range(PAYMENTS)]
    txs, vectors, prefixes, suffixes = zip(*raw)
    require(len(set(suffixes)) == 1 and len(suffixes[0]) == 42, 'suffix layout')
    require(all(len(p) == 202 for p in prefixes), 'prefix layout')
    stride = len(vectors[0])
    require(all(len(v) == stride for v in vectors), 'nonuniform output stride')
    digests = []
    rejections = {name: 0 for name in ALGORITHMS}
    for tx in txs:
        digest, parsed_count = digest_from_wire(tx, prev_script, leaf)
        require(parsed_count == n, 'wire count')
        changed = bytearray(tx)
        changed[-5] ^= 1  # Last byte of the last recipient's witness program.
        different, _ = digest_from_wire(bytes(changed), prev_script, leaf)
        require(digest != different, 'changed recipient retained digest')
        for name, signer, pk in signers:
            sig = signer.sign(digest)
            require(signer.verify(digest, sig, pk), 'intended digest failed: ' + name)
            require(not signer.verify(different, sig, pk), 'changed recipient accepted: ' + name)
            rejections[name] += 1
        digests.append(digest)
    expected = b''.join(digests)
    packed = [ctypes.create_string_buffer(x) for x in
              (b''.join(prefixes), b''.join(vectors), b''.join(h(v) for v in vectors), suffixes[0])]
    prefix, outputs, cached, suffix = packed
    result = ctypes.create_string_buffer(len(expected))

    def visit(mode, repeats):
        start = time.perf_counter_ns()
        api.digest_batch(prefix, outputs, stride, cached, suffix, PAYMENTS, repeats, mode, result)
        elapsed = time.perf_counter_ns() - start
        require(result.raw == expected, 'native and parsed-wire digests disagree')
        return elapsed

    for mode in (0, 1):
        visit(mode, 2)
    visits = []
    differences = []
    for r in range(ROUNDS):
        order = (0, 1) if r % 2 == 0 else (1, 0)
        elapsed = {mode: visit(mode, REPEATS) for mode in order}
        visits.append({'first': order[0], 'cached_ns': elapsed[0], 'rebuilt_ns': elapsed[1]})
        differences.append((elapsed[1]-elapsed[0]) / (PAYMENTS*REPEATS))
    require(len(set(map(len, txs))) == 1 and len(set(digests)) == PAYMENTS, 'fixture diversity or length')
    return {'output_count': n, 'sha_outputs_preimage_B': stride, 'stripped_tx_B': len(txs[0]),
            'output_count_field_B': len(compact(n)), 'output_hash_sha256_blocks': (stride+9+63)//64,
            'output_vector_working_set_B': PAYMENTS*stride, 'fixture_sha256': h(expected).hex(),
            'paired_median_rebuild_minus_cached_ns_per_tx': statistics.median(differences),
            'rebuild_slower_pairs': sum(x > 0 for x in differences),
            'recipient_change_rejections': rejections, 'visits': visits}


def main():
    from contextlib import ExitStack
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    prev_script, leaf = taproot_fixture()
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        api = build(tmp)
        signers = []
        for name in ALGORITHMS:
            signer = stack.enter_context(oqs.Signature(name))
            signers.append((name, signer, signer.generate_keypair()))
        rows = [run_cell(api, n, prev_script, leaf, signers) for n in OUTPUT_COUNTS]
        crypto_version = api.crypto_version().decode()
    base = rows[0]
    for row in rows:
        extra_weight = 4*(row['stripped_tx_B']-base['stripped_tx_B'])
        delta = row['paired_median_rebuild_minus_cached_ns_per_tx'] - base['paired_median_rebuild_minus_cached_ns_per_tx']
        row.update(extra_base_WU_vs_two_outputs=extra_weight, extra_output_hash_ns_vs_two_outputs=delta,
                   incremental_ns_per_extra_base_WU=delta/extra_weight if extra_weight else None)
    before, after = rows[3:5]
    require(after['sha_outputs_preimage_B']-before['sha_outputs_preimage_B'] == 31, 'hash-vector boundary')
    require(after['stripped_tx_B']-before['stripped_tx_B'] == 33, 'transaction CompactSize boundary')
    print(json.dumps({'status': 'PASS', 'architecture': platform.machine(), 'cpu': cpu,
                      'openssl': crypto_version, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                      'payments_per_layout': PAYMENTS, 'batch_repeats': REPEATS, 'paired_rounds': ROUNDS,
                      'funding_value_sat': VALUE, 'fee_sat': FEE, 'rows': rows,
                      'scope': 'One host with warm repeated payment batches. Both native paths rebuild the final TapSighash. Only sha_outputs cache construction differs. Signature checks run outside timing. The fixture uses an OP_TRUE leaf. Block validation, physical-wallet performance and a consensus price are outside this measurement.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
