"""Measure copying a transaction-local SHA-256 state during BIP341 script-path hashing.

The common case under test is SIGHASH_DEFAULT, ext_flag=1, no annex,
key_version=0 and no executed OP_CODESEPARATOR. Inputs supply opaque leaf hashes
and prevout programs. Detached PQ signatures check digest interoperability.
This measures the digest stage only. It does not execute a script or a Core block.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'pq_batch_tapsighash_prefix_state.json'
NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

/* The tag and the five aggregate hashes are available in both paths. A new
   transaction-local context is built inside every timed batch repetition. */
int batch_hash(const unsigned char *tag64, const unsigned char *prefix171,
               const unsigned char *leaves, uint32_t inputs, uint32_t repeats,
               int share, unsigned char *out) {
    SHA256_CTX tagged;
    if (!inputs || !repeats || !SHA256_Init(&tagged) ||
        !SHA256_Update(&tagged, tag64, 64)) return 0;
    for (uint32_t rep = 0; rep < repeats; ++rep) {
        SHA256_CTX start = tagged;
        if (share && !SHA256_Update(&start, prefix171, 171)) return 0;
        for (uint32_t i = 0; i < inputs; ++i) {
            SHA256_CTX ctx = start;
            unsigned char tail[41];
            tail[0] = (unsigned char)i;
            tail[1] = (unsigned char)(i >> 8);
            tail[2] = (unsigned char)(i >> 16);
            tail[3] = (unsigned char)(i >> 24);
            memcpy(tail + 4, leaves + (size_t)i * 32, 32);
            tail[36] = 0;
            memset(tail + 37, 0xff, 4);
            if ((!share && !SHA256_Update(&ctx, prefix171, 171)) ||
                !SHA256_Update(&ctx, tail, sizeof tail) ||
                !SHA256_Final(out + (size_t)i * 32, &ctx)) return 0;
        }
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


TAG = sha(b'TapSighash') * 2


def fixture(n):
    fields = {name: [] for name in ('outpoints', 'amounts', 'scripts', 'sequences', 'outputs')}
    leaves = []
    for i in range(n):
        label = u32(n) + u32(i)
        # The scriptPubKey and TxOut serializations include their CompactSize lengths.
        fields['outpoints'].append(sha(b'prevout' + label) + u32(i))
        fields['amounts'].append(u64(100000 + i))
        fields['scripts'].append(b'\x22\x52\x20' + sha(b'source' + label))
        fields['sequences'].append(u32(0xfffffffd))
        fields['outputs'].append(u64(99000 + i) + b'\x22\x52\x20' + sha(b'dest' + label))
        leaves.append(sha(b'opaque fixture tapleaf' + label))
    return fields, leaves


def make_prefix(fields, version=2, locktime=0):
    column_order = ('outpoints', 'amounts', 'scripts', 'sequences', 'outputs')
    aggregates = b''.join(sha(b''.join(fields[name])) for name in column_order)
    # Epoch, hash type, nVersion, nLockTime, aggregate hashes, spend_type.
    prefix = b'\x00\x00' + u32(version) + u32(locktime) + aggregates + b'\x02'
    require(len(prefix) == 171, 'common prefix length')
    return prefix


def reference(prefix, leaves):
    return [sha(TAG + prefix + u32(i) + leaf + b'\x00\xff\xff\xff\xff')
            for i, leaf in enumerate(leaves)]


def build(tmp):
    source = tmp / 'batch.c'
    binary = tmp / 'batch.so'
    source.write_text(NATIVE, encoding='utf-8')
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler required')
    flags = ['-O3', '-std=c11', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(source), '-o', str(binary), '-lcrypto'], check=True)
    lib = ct.CDLL(str(binary))
    lib.crypto_version.restype = ct.c_char_p
    lib.batch_hash.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_uint32,
                               ct.c_uint32, ct.c_int, ct.POINTER(ct.c_ubyte)]
    lib.batch_hash.restype = ct.c_int
    compiler_version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return lib, compiler_version, flags


def runner(lib, prefix, leaves):
    require(len(prefix) == 171 and leaves and all(len(x) == 32 for x in leaves), 'native buffer lengths')
    wire = b''.join(leaves)
    out = (ct.c_ubyte * len(wire))()

    def run(share, repeats=1):
        start = time.thread_time_ns()
        rc = lib.batch_hash(TAG, prefix, wire, len(leaves), repeats, int(share), out)
        elapsed = time.thread_time_ns() - start
        require(rc == 1, 'OpenSSL hashing failed')
        return elapsed, bytes(out)

    return run


def check_both(lib, prefix, leaves):
    expected = reference(prefix, leaves)
    run = runner(lib, prefix, leaves)
    for share in (False, True):
        require(run(share)[1] == b''.join(expected), 'native/hashlib disagreement')
    return expected


def controls(lib, fields, leaves, prefix, digests, signed):
    changed = {}
    for name, values in fields.items():
        other = dict(fields)
        replacement = bytearray(values[-1])
        replacement[-1] ^= 1
        other[name] = values[:-1] + [bytes(replacement)]
        changed[name] = make_prefix(other)
    changed['version'] = make_prefix(fields, version=3)
    changed['locktime'] = make_prefix(fields, locktime=1)
    for name, other_prefix in changed.items():
        after = check_both(lib, other_prefix, leaves)
        require(all(a != b for a, b in zip(digests, after)), f'{name} failed to bind every input')
        for signer, pk, signatures in signed:
            require(not signer.verify(after[0], signatures[0], pk), f'{name} signature accepted')
    other_leaves = [sha(leaves[0])] + leaves[1:]
    after = check_both(lib, prefix, other_leaves)
    require(after[0] != digests[0] and after[1:] == digests[1:], 'per-input leaf isolation')
    for signer, pk, signatures in signed:
        require(not signer.verify(after[0], signatures[0], pk), 'wrong leaf signature accepted')
    # Equalize all leaves to isolate the input index as the only varying byte field.
    equal = check_both(lib, prefix, [leaves[0]] * len(leaves))
    require(len(set(equal)) == len(leaves) and equal[0] == digests[0], 'input index binding')
    return sorted(changed)


def panel(lib, n, schemes):
    fields, leaves = fixture(n)
    prefix = make_prefix(fields)
    digests = check_both(lib, prefix, leaves)
    signed = []
    for signer, pk in schemes:
        signatures = [signer.sign(digest) for digest in digests]
        require(all(signer.verify(d, s, pk) for d, s in zip(digests, signatures)), 'valid signature rejected')
        signed.append((signer, pk, signatures))
    mutations = controls(lib, fields, leaves, prefix, digests, signed)
    run = runner(lib, prefix, leaves)
    expected = b''.join(digests)
    repeats = 8192 // n
    for share in (False, True):
        require(run(share, max(1, repeats // 8))[1] == expected, 'warmup output mismatch')
    pairs = []
    for pair in range(12):
        order = ('per_input', 'shared') if pair % 2 == 0 else ('shared', 'per_input')
        row = {'order': list(order)}
        for mode in order:
            elapsed, actual = run(mode == 'shared', repeats)
            require(actual == expected and elapsed > 0, 'timed digest check failed')
            row[mode] = elapsed
        pairs.append(row)
    ratios = [row['shared'] / row['per_input'] for row in pairs]
    savings = [(row['per_input'] - row['shared']) / (n * repeats) for row in pairs]
    return {'inputs': n, 'transactions_per_timed_call': repeats, 'pairs_thread_cpu_ns': pairs,
            'median_paired_shared_over_per_input': statistics.median(ratios),
            'median_paired_ns_saved_per_input': statistics.median(savings),
            'pairs_with_lower_shared_cpu': sum(r < 1 for r in ratios),
            'shared_field_mutations': mutations, 'leaf_and_index_controls_passed': True,
            'valid_detached_signatures': len(schemes) * n, 'digests_sha256': sha(expected).hex()}


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        with tempfile.TemporaryDirectory() as work:
            lib, compiler, flags = build(Path(work))
            with oqs.Signature('Falcon-padded-512') as falcon, oqs.Signature('ML-DSA-44') as ml:
                schemes = [(s, s.generate_keypair()) for s in (falcon, ml)]
                panels = [panel(lib, n, schemes) for n in (1, 16, 64)]
            record = {'status': 'PASS', 'platform': platform.platform(), 'cpu': cpu,
                      'cpu_model': next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine()),
                      'compiler': compiler, 'flags': flags, 'openssl': lib.crypto_version().decode(),
                      'schemes': ['Falcon-padded-512', 'ML-DSA-44'],
                      'liboqs': oqs.oqs_version(), 'python': sys.version.split()[0],
                      'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'panels': panels,
                      'scope': 'Warm digest-stage thread CPU on one pinned logical CPU. Both paths start with the five aggregate hashes available. Input indexing, leaf extensions, SHA state copies and finalization are timed. Signing, PQ verification, constructing the five aggregates and Bitcoin Core script execution are outside the timer.'}
    finally:
        os.sched_setaffinity(0, allowed)
    data = (json.dumps(record, indent=2, allow_nan=False) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DEST.parent, delete=False) as pending:
        tmp = Path(pending.name)
    try:
        tmp.write_bytes(data)
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    require(DEST.read_bytes() == data, 'dataset readback failed')
    print(json.dumps({'status': 'PASS', 'dataset': DEST.relative_to(ROOT).as_posix(),
                      'sha256': sha(data).hex(), 'median_shared_over_per_input':
                      {p['inputs']: p['median_paired_shared_over_per_input'] for p in panels},
                      'valid_detached_signatures': sum(p['valid_detached_signatures'] for p in panels)}))


if __name__ == '__main__':
    main()
