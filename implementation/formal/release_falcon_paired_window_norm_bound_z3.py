"""Check a paired Falcon coefficient decoder and its norm-dependent refill bound.

Run with Python on the Core pod. Use --record to update the archival Typst draft
only after the proof, stock interop, original proposal replay and archive checks.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
SUITE = 'Falcon-padded-512'
N = 512
BODY = 625
LIMIT = 34034726
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
U8 = ct.c_uint8
I16 = ct.c_int16


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove_bound():
    # Each coefficient uses one sign bit, seven low bits, q zeros and a one.
    # For fixed unary quotient q, the smallest possible magnitude is 128*q.
    a, b, ea, eb = z3.Ints('a b energy_a energy_b')
    solver = z3.SolverFor('QF_LIA')
    for q, energy in ((a, ea), (b, eb)):
        solver.add(z3.Or(*[z3.And(q == i, energy == (128*i)**2) for i in range(16)]))
    solver.add(18 + a + b > 32)
    minimum = (7*128)**2 + (8*128)**2
    solver.push()
    solver.add(ea + eb < minimum)
    require(solver.check() == z3.unsat, 'pair energy lower bound failed')
    solver.pop()
    solver.add(ea + eb == minimum)
    require(solver.check() == z3.sat, 'pair minimum lacks a witness')
    count, s2_energy, s1_energy = z3.Ints('refill_count s2_energy s1_energy')
    total = z3.SolverFor('QF_LIA')
    total.add(count >= 19, s1_energy >= 0, s2_energy >= count*minimum,
              s1_energy + s2_energy <= LIMIT)
    require(total.check() == z3.unsat, 'norm permits 19 disjoint refills')
    return {'minimum_pair_squared_norm': minimum, 'full_squared_norm_limit': LIMIT,
            'maximum_refills': LIMIT // minimum, 'minimum_one_window_pairs': 256 - LIMIT // minimum}


C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>

/* pos counts bits from the most significant bit of the first body byte.
   Five bounded byte loads suffice for 32 bits at any bit offset. */
static uint32_t window32(const uint8_t *p, unsigned pos) {
    unsigned first = pos >> 3;
    uint64_t w = 0;
    for (unsigned k = 0; k < 5; ++k) {
        w = (w << 8) | (first + k < 625 ? p[first + k] : 0u);
    }
    return (uint32_t)(w >> (8 - (pos & 7)));
}

static unsigned coefficient(uint32_t w, int16_t *out) {
    uint32_t unary = w << 8;
    if (unary == 0) return 0;
    unsigned q = (unsigned)__builtin_clz(unary);
    if (q > 15) return 0;
    int magnitude = (int)((w >> 24) & 127u) + (int)(128*q);
    if ((w >> 31) && magnitude == 0) return 0;
    *out = (int16_t)((w >> 31) ? -magnitude : magnitude);
    return 9 + q;
}

/* The second attempt sees only bits from the original window. A truncated
   unary code has no terminator in that window and requests a refill. */
int decode(const uint8_t *p, int paired, int16_t *out) {
    unsigned pos = 0;
    int fills = 0;
    for (unsigned i = 0; i < 512; i += 2) {
        uint32_t w = window32(p, pos);
        unsigned first = coefficient(w, out + i);
        if (!first || pos + first > 5000) return -1;
        pos += first;
        unsigned second = 0;
        if (paired) second = coefficient(w << first, out + i + 1);
        if (!second) {
            ++fills;
            second = coefficient(window32(p, pos), out + i + 1);
        }
        if (!second || pos + second > 5000) return -1;
        pos += second;
    }
    while (pos < 5000) {
        if ((p[pos >> 3] >> (7 - (pos & 7))) & 1u) return -1;
        ++pos;
    }
    return fills;
}

long long batch(const uint8_t *bodies, int n, int paired, int repetitions, int16_t *out) {
    long long fills = 0;
    for (int r = 0; r < repetitions; ++r) {
        for (int i = 0; i < n; ++i) {
            int value = decode(bodies + (size_t)i*625, paired, out + (size_t)i*512);
            if (value < 0) return -1;
            fills += value;
        }
    }
    return fills;
}
'''


def build(directory):
    source = directory / 'pairs.c'
    library = directory / 'pairs.so'
    source.write_text(C_SOURCE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O3', '-fno-lto', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    lib.decode.argtypes = [ct.POINTER(U8), ct.c_int, ct.POINTER(I16)]
    lib.decode.restype = ct.c_int
    lib.batch.argtypes = [ct.POINTER(U8), ct.c_int, ct.c_int, ct.c_int, ct.POINTER(I16)]
    lib.batch.restype = ct.c_longlong
    return lib


def encode_control(values):
    fields = []
    for v in values:
        magnitude = abs(v)
        fields.append(str(int(v < 0)) + format(magnitude & 127, '07b') + '0'*(magnitude >> 7) + '1')
    bits = ''.join(fields)
    require(len(values) == N and len(bits) <= 8*BODY, 'invalid control')
    return int(bits.ljust(8*BODY, '0'), 2).to_bytes(BODY, 'big')


def read_reference(body):
    bits = ''.join(format(v, '08b') for v in body)
    values = []
    widths = []
    pos = 0
    for _ in range(N):
        start = pos
        sign = bits[pos] == '1'
        low = int(bits[pos+1:pos+8], 2)
        pos += 8
        end = bits.index('1', pos)
        quotient = end - pos
        magnitude = 128*quotient + low
        require(magnitude <= 2047 and (magnitude or not sign), 'invalid signed coefficient')
        values.append(-magnitude if sign else magnitude)
        pos = end + 1
        widths.append(pos-start)
    require('1' not in bits[pos:], 'nonzero padding')
    return values, sum(x+y > 32 for x, y in zip(widths[::2], widths[1::2]))


def compare(lib, body, values, refills):
    data = (U8 * BODY).from_buffer_copy(body)
    result = (I16 * N)()
    for mode, expected in ((0, 256), (1, refills)):
        actual = lib.decode(data, mode, result)
        require(actual == expected and list(result) == values, 'native decoder disagreement')


def controls(lib):
    cases = 0
    for offset in range(8):
        prefix_q = (offset - 18) % 8
        for a in range(16):
            for b in range(16):
                values = [128*prefix_q, 0, -(128*a+1), 128*b+127] + [0]*508
                compare(lib, encode_control(values), values, int(a+b > 14))
                cases += 1
    values = [896, 1024]*18 + [0]*(N-36)
    require(sum(x*x for x in values) <= LIMIT, 's2 sharpness control exceeds norm')
    compare(lib, encode_control(values), values, 18)
    return cases


def stock_panel(lib):
    bodies = []
    refills = []
    for key_id in range(4):
        with oqs.Signature(SUITE) as signer:
            pk = signer.generate_keypair()
            for slot in range(16):
                message = hashlib.sha256(b'Sitoshi Falcon paired decoder v1' + bytes([key_id, slot])).digest()
                sig = signer.sign(message)
                require(signer.verify(message, sig, pk), 'stock verification failed')
                require(len(sig) == 666 and sig[0] == 0x39, 'unexpected padded signature framing')
                body = sig[41:]
                values, count = read_reference(body)
                require(sum(x*x for x in values) <= LIMIT and count <= 18, 'stock norm or refill discrepancy')
                compare(lib, body, values, count)
                bodies.append(body)
                refills.append(count)
    require(len(set(bodies)) == 64, 'duplicate signed bodies')
    return bodies, refills


def time_panel(lib, bodies, refills):
    n, repetitions = len(bodies), 16
    raw = b''.join(bodies)
    data = (U8 * len(raw)).from_buffer_copy(raw)
    out = (I16 * (N*n))()
    expected = [n*256, sum(refills)]
    for mode in (0, 1):
        require(lib.batch(data, n, mode, 1, out) == expected[mode], 'warmup mismatch')
    rows = []
    for r in range(8):
        row = {}
        for mode in ((0, 1) if r % 2 == 0 else (1, 0)):
            start = time.thread_time_ns()
            fills = lib.batch(data, n, mode, repetitions, out)
            elapsed = time.thread_time_ns() - start
            require(elapsed > 0 and fills == repetitions*expected[mode], 'timed checksum mismatch')
            row[['single', 'paired'][mode]] = elapsed
        rows.append(row)
    ratio = statistics.median(x['paired']/x['single'] for x in rows)
    return {'body_dataset_sha256': hashlib.sha256(raw).hexdigest(), 'decodes_per_visit': n*repetitions,
            'thread_cpu_ns_per_visit': rows, 'median_paired_over_single': ratio,
            'median_ns_per_signature_body': {k: statistics.median(row[k] for row in rows)/(n*repetitions) for k in rows[0]},
            'stock_refills_per_body': refills}


def replay_original():
    script = ROOT / 'specs/drafts/sit_bip_0002_r7_3_hint_codec_freeze.py'
    out = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True, capture_output=True, text=True, timeout=120)
    lines = [line for line in out.stdout.splitlines() if 'PASS:' in line and 'R73_HINT_CODEC_FROZEN_AT_R72' in line]
    require(len(lines) == 1 and all(s in lines[0] for s in ('frozen=2393 B', 'charged_delta=0 WU', '13/13')), 'R7.3 receipt mismatch')
    return lines[0]


def verify_archive():
    directory = ROOT / 'specs/releases'
    entries = {}
    for line in (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.strip().lstrip('*')).name
        require(name not in entries, 'duplicate manifest entry')
        require(hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest.lower(), 'archive mismatch: '+name)
        entries[name] = digest.lower()
    require(len(entries) == 13 and set(entries) == {p.name for p in directory.glob('*.pdf')}, 'archive inventory changed')
    require(entries.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'unexpected public v1.3 digest')
    return len(entries)


def record(receipt, scratch):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    text = original.decode('utf-8')
    begin = '// BEGIN release_falcon_paired_window_norm_bound_z3'
    end = '// END release_falcon_paired_window_norm_bound_z3'
    timing = receipt['timing']
    fills = timing['stock_refills_per_body']
    section = '\n'.join([begin, '== Reading two Falcon coefficients from one window', '',
        'A Falcon-padded-512 coefficient of magnitude $m$ occupies nine bits plus one bit for each complete group of 128 in $m$. Two consecutive coefficients need a second 32-bit window when their unary quotients sum to at least 15. The smallest squared norm of such a pair is 1,851,392, attained by magnitudes 896 and 1,024. The full squared-norm limit is 34,034,726. Z3 therefore bounds refills at 18 per 256 disjoint pairs. A constructed coefficient vector attains 18 under the second-polynomial bound alone. Whether a valid signed payment attains 18 remains open.', '',
        f'Both native decoders reproduced every coefficient in 64 distinct stock-verified signatures from four keys. The paired decoder used {min(fills)} to {max(fills)} refills per signature. Across eight paired rounds on one pinned core, the median ratio of paired to single-coefficient decoder time was {timing["median_paired_over_single"]:.4f}. Each timed visit decoded 1,024 signature bodies. The measurement covers coefficient decoding and padding validation. Full verification and physical cross-CPU timings remain open.', '',
        'SIT-BIP-0002 R7.3 independently reproduced its 2,393-byte ML-DSA relay ceiling and zero change in charged weight across 13 checks. The R6.5 cross-CPU veto remains open.', end])
    if begin in text or end in text:
        require(text.count(begin) == text.count(end) == 1 and text.index(begin) < text.index(end), 'ambiguous draft markers')
        left, rest = text.split(begin, 1)
        updated = left + section + rest.split(end, 1)[1]
    else:
        updated = text.rstrip('\n') + '\n\n' + section + '\n'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', suffix='.typ', dir=draft.parent, delete=False) as f:
            candidate = Path(f.name)
            f.write(updated)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(scratch/'draft-check.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'archival draft changed during verification')
        candidate.chmod(draft.stat().st_mode & 0o777)
        os.replace(candidate, draft)
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    proof = prove_bound()
    require(proof['maximum_refills'] == 18, 'unexpected proof result')
    with tempfile.TemporaryDirectory() as d:
        scratch = Path(d)
        lib = build(scratch)
        checked = controls(lib)
        bodies, refills = stock_panel(lib)
        timing = time_panel(lib, bodies, refills)
        result = {'proof': proof, 'quotient_offset_controls': checked, 'stock_verified': len(bodies),
                  'architecture': platform.machine(), 'pinned_cpu': cpu, 'timing': timing,
                  'original_replay': replay_original(), 'archive_hashes_verified': verify_archive(),
                  'v13_sha256': V13, 'scope': 'The bound applies to disjoint s2 pairs. The 18-refill control is a coefficient vector. Timings use fresh randomized signatures and cover only the decoder.'}
        if args.record:
            record(result, scratch)
        result.update(status='PASS', draft='updated' if args.record else 'verification only')
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
