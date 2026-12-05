"""Check the fixed-length Falcon disclosure floor and the cost of reaching it.

Run from the repository checkout with Python, z3-solver, liboqs-python, a C99
compiler and Typst. Only --archive changes the archival draft. The experimental
item is expanded to an ordinary Falcon public key before signature verification.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q, N, TAG = 12289, 512, 9
GROUPS = (17,) * 30 + (2,)
MECH = 'Falcon-padded-512'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
T1032 = '40a7015ec55d68f4fe55d4afd74e335678edddcdda09313fd6ee568bdb6c290e'
MARK = '// release-editor: falcon-disclosure-fixed-length-floor-v1'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def width(n):
    return (Q ** n - 1).bit_length()


BITS = sum(map(width, GROUPS))
PAYLOAD = (BITS + 7) // 8


def certificate():
    alphabet = Q ** N
    floor = (width(N) + 7) // 8
    check(256 ** (floor - 1) < alphabet <= 256 ** floor, 'cardinality interval')
    check(sum(GROUPS) == N and PAYLOAD == floor == 870, 'construction misses floor')
    check(width(17) == 231 and width(2) == 28 and BITS == 6958, 'packet widths')
    # Relax group counts to nonnegative reals. Infeasibility also excludes
    # integral partitions, including nonuniform group sizes and all orders.
    solver = z3.Solver()
    counts = [z3.Real('groups_%d' % k) for k in range(1, 17)]
    solver.add(*[c >= 0 for c in counts])
    solver.add(z3.Sum([k*c for k, c in enumerate(counts, 1)]) == N)
    solver.add(z3.Sum([width(k)*c for k, c in enumerate(counts, 1)]) <= 8 * floor)
    check(solver.check() == z3.unsat, 'smaller independently rounded groups may fit')
    # Each native long-division step takes an incoming remainder and one byte.
    r, b = z3.Ints('remainder limb')
    solver = z3.Solver()
    solver.add(r >= 0, r < Q, b >= 0, b < 256)
    step = 256*r + b
    solver.add(z3.Or(step >= 2**32, step / Q >= 256, step % Q >= Q))
    check(solver.check() == z3.unsat, 'native division bounds')
    return {'coefficient_bits_lower_bound': width(N), 'minimum_payload_bytes': floor,
            'used_payload_bits': BITS, 'fixed_tag_bytes': 1, 'compactsize_bytes': 3,
            'framed_bytes': 3 + 1 + floor, 'minimum_max_group_in_independently_rounded_model': 17,
            'max_16_real_relaxation': 'unsat', 'division_overflow_or_wide_quotient': 'unsat'}


def digits_of(key):
    check(len(key) == 897 and key[0] == TAG, 'unexpected standard key format')
    raw = int.from_bytes(key[1:], 'big')
    digits = [(raw >> (14*(N-1-i))) & 16383 for i in range(N)]
    check(all(d < Q for d in digits), 'standard key has invalid coefficient')
    return digits


def standard(digits):
    check(len(digits) == N and all(0 <= d < Q for d in digits), 'bad coefficient vector')
    x = 0
    for d in digits:
        x = (x << 14) | d
    return bytes([TAG]) + x.to_bytes(896, 'big')


def encode(key):
    digits = digits_of(key)
    offset = bit = stream = 0
    for size in GROUPS:
        rank = 0
        for d in reversed(digits[offset:offset+size]):
            rank = Q*rank + d
        stream |= rank << bit
        offset += size
        bit += width(size)
    return bytes([TAG]) + stream.to_bytes(PAYLOAD, 'little')


# Decoder input is the item body after CompactSize parsing. Its caller uses
# the decoded key only on success. A failure may leave partial output bytes.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>
int expand_key(const uint8_t *src, size_t len, uint8_t *dst) {
    if (len != 871 || src[0] != 9 || (src[870] & 0xc0u)) return 0;
    size_t bit = 0, pos = 1;
    uint32_t pending = 0;
    unsigned have = 0;
    dst[0] = 9;
    for (unsigned packet = 0; packet < 31; ++packet) {
        unsigned count = packet == 30 ? 2 : 17;
        unsigned bits = packet == 30 ? 28 : 231;
        unsigned bytes = (bits + 7) / 8;
        uint8_t rank[29] = {0};
        for (unsigned j = 0; j < bits; ++j, ++bit) {
            unsigned v = (src[1 + bit / 8] >> (bit % 8)) & 1u;
            rank[j / 8] |= (uint8_t)(v << (j % 8));
        }
        for (unsigned d = 0; d < count; ++d) {
            uint32_t carry = 0;
            for (unsigned i = bytes; i > 0; --i) {
                uint32_t v = carry * 256u + rank[i - 1];
                rank[i - 1] = (uint8_t)(v / 12289u);
                carry = v % 12289u;
            }
            pending = (pending << 14) | carry;
            have += 14;
            while (have >= 8) {
                have -= 8;
                dst[pos++] = (uint8_t)(pending >> have);
            }
            pending &= (1u << have) - 1u;
        }
        for (unsigned i = 0; i < bytes; ++i) if (rank[i]) return 0;
    }
    return bit == 6958 && pos == 897 && have == 0;
}
'''


def native_decoder(tmp):
    src, so = tmp / 'expand.c', tmp / 'expand.so'
    src.write_text(C_SOURCE, encoding='ascii')
    cc = shutil.which('cc') or shutil.which('gcc')
    check(cc, 'C99 compiler missing')
    subprocess.run([cc, '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    expand = ctypes.CDLL(str(so)).expand_key
    expand.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_ubyte)]
    expand.restype = ctypes.c_int
    def decode(body):
        out = (ctypes.c_ubyte * 897)()
        if expand(body, len(body), out) != 1:
            return None
        return bytes(out)
    return decode


def controls(decode):
    rng = random.Random(103205)
    vectors = [[0]*N, [Q-1]*N, [0, Q-1]*(N//2), list(range(N))]
    vectors.extend([rng.randrange(Q) for _ in range(N)] for _ in range(64))
    for digits in vectors:
        key = standard(digits)
        check(decode(encode(key)) == key, 'public coefficient round trip')
    zero = encode(standard([0]*N))
    malformed = [zero[:-1], zero+b'\0', bytes([8])+zero[1:]]
    for pos in (BITS, BITS+1):
        malformed.append(bytes([TAG]) + (1 << pos).to_bytes(PAYLOAD, 'little'))
    offset = 0
    for size in GROUPS:
        # First excluded rank in each field, with all other fields zero.
        malformed.append(bytes([TAG]) + (Q**size << offset).to_bytes(PAYLOAD, 'little'))
        offset += width(size)
    for invalid in malformed:
        check(decode(invalid) is None, 'noncanonical item accepted')
    return {'synthetic_vectors': len(vectors), 'malformed_rejected': len(malformed)}


def signature_replay(decode):
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        cases = []
        for i in range(32):
            msg = b'Sitoshi/Falcon/disclosure/floor/' + i.to_bytes(4, 'big')
            with oqs.Signature(MECH) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(msg)
            body = encode(key)
            check(len(body) == 871 and decode(body) == key, 'real key mismatch')
            cases.append((msg, sig, key, body))
        with oqs.Signature(MECH) as verifier:
            def batch(expand):
                start = time.process_time_ns()
                for msg, sig, key, body in cases:
                    check(verifier.verify(msg, sig, decode(body) if expand else key), 'signature rejected')
                return (time.process_time_ns() - start) / len(cases)
            for msg, sig, key, body in cases:
                check(not verifier.verify(msg+b'!', sig, decode(body)), 'changed payment accepted')
            batch(False)
            batch(True)
            base, expanded = [], []
            for i in range(12):
                for use_decoder in ((False, True) if i % 2 == 0 else (True, False)):
                    (expanded if use_decoder else base).append(batch(use_decoder))
        return {'keys': len(cases), 'paired_passes': len(base), 'logical_cpu': cpu,
                'ready_key_verify_cpu_ns_median': statistics.median(base),
                'expand_and_verify_cpu_ns_median': statistics.median(expanded),
                'paired_extra_cpu_ns_median': statistics.median(e-b for e,b in zip(expanded, base)),
                'timing_scope': 'Host process CPU per payment, including Python bindings and decoded-key allocation.'}
    finally:
        os.sched_setaffinity(0, allowed)


def repository_checks(tmp):
    # Older release verifiers may edit the draft as part of their self-tests.
    # Run their entry points in an independent checkout of the research inputs.
    snapshot = tmp / 'replay'
    for name in ('implementation', 'benchmarks', 'specs'):
        shutil.copytree(ROOT / name, snapshot / name, ignore=shutil.ignore_patterns('__pycache__'))
    scripts = ('release_pq_frame_overhead_z3.py', 'release_ots_key_reference_scope_z3.py')
    records = []
    import sys
    for filename in scripts:
        path = snapshot / 'implementation/formal' / filename
        result = subprocess.run([sys.executable, str(path)], cwd=snapshot, capture_output=True, timeout=240)
        if result.returncode:
            raise RuntimeError(filename + ' failed: ' + (result.stdout + result.stderr)[-3000:].decode(errors='replace'))
        check(bool(result.stdout.strip()), filename + ' produced no replay output')
        records.append({'script': filename, 'source_sha256': digest(path.read_bytes()),
                        'exit_code': result.returncode, 'stdout_tail': result.stdout[-900:].decode(errors='replace')})
    receipt = ROOT / 'benchmarks/falcon_first_disclosure_radix.json'
    evidence = 'Turn 1032 council receipt; raw dataset absent from this checkout'
    if receipt.exists():
        check(digest(receipt.read_bytes()) == T1032, 'Turn 1032 raw dataset digest differs')
        evidence = 'raw dataset matched Turn 1032 SHA-256'
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(digest(pdf.read_bytes()) == V07, 'public v0.7 digest differs')
    return {'formal_replays': records, 'turn_1032_source': evidence, 'public_v07_sha256': V07}


def update_archive(tmp, timing):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    check(before.count(MARK.encode()) <= 1, 'duplicate archival marker')
    if MARK.encode() in before:
        return 'previously recorded'
    section = f'''

{MARK}
== Falcon first-disclosure encoding floor

Turn 1032 measured framed key items of 900 bytes for standard disclosure, 879 for radix triples and 877 for the streaming decoder on 128 independently generated Falcon-padded-512 keys. These costs apply when the input discloses the key. Transaction-scoped references have separate framing and pricing.

A fixed-length field representing every vector of 512 coefficients modulo 12289 needs at least 870 bytes. Thirty groups of 17 coefficients use 231 bits each. The remaining two coefficients use 28 bits. The resulting 6958 bits fit in 870 bytes with two zero padding bits. One explicit tag byte and the three-byte CompactSize prefix bring the key item to 874 bytes. This saves 26 witness bytes relative to standard first disclosure and three relative to the measured streaming format. The cardinality bound assumes the full syntactic alphabet. The group-size bound assumes a separately rounded binary rank for each group. Z3 excluded every partition with groups of at most 16 under that second model.

The C decoder uses 32-bit coefficient arithmetic and a 29-byte rank array. It checks the tag, length, padding and range of every rank. Across {timing['keys']} fresh liboqs keys it restored each standard 897-byte key exactly. On one logical host CPU, the median paired difference for expansion plus verification against verification with a ready standard key was {timing['paired_extra_cpu_ns_median']/1000:.3f} microseconds per payment over {timing['paired_passes']} paired passes. That comparison includes Python bindings and output allocation. Physical signer measurements, independent review and consensus pricing remain open. The research specification retains standard Falcon framing.

For SIT-BIP-0413, the Turn 1031 Core 28 receipt recorded four stranded children in each of the replacement, eviction and mined legacy-malleation fixtures. Its proposed transaction-ID stability rule excluded those fixtures and admitted all four child-pays-for-parent controls, whose children confirmed. The tested witness-only mutations preserved all four transaction IDs. The proposal remains under review.
'''
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='release_falcon_', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(before + section.encode('utf-8'))
        shutil.copymode(draft, candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'preview.pdf')], cwd=ROOT, check=True)
        check(draft.read_bytes() == before, 'archival source changed during validation')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    result = {'certificate': certificate()}
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        decode = native_decoder(tmp)
        result['controls'] = controls(decode)
        result['native'] = signature_replay(decode)
        result['repository'] = repository_checks(tmp)
        if args.archive:
            result['archive'] = update_archive(tmp, result['native'])
    print(json.dumps({'status': 'PASS', **result}, sort_keys=True))


if __name__ == '__main__':
    main()
