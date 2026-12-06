"""Check the one-cache row schedule against Z3 and fresh ML-DSA-44 keys."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 8380417
N = 256
COEFF = ct.c_int32
PTR = ct.POINTER(COEFF)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove_schedule():
    # With one empty cache, cost is the initial load plus every column change.
    rows = [[z3.Int(f'col_{r}_{i}') for i in range(4)] for r in range(4)]
    solver = z3.Solver()
    solver.set(timeout=15000)
    for row in rows:
        solver.add(z3.Distinct(*row), *[z3.And(c >= 0, c < 4) for c in row])
    visits = sum(rows, [])
    cost = 1 + z3.Sum([z3.If(a == b, 0, 1) for a, b in zip(visits, visits[1:])])
    solver.push()
    solver.add(cost < 13)
    require(solver.check() == z3.unsat, 'Z3 did not exclude a schedule below 13')
    solver.pop()
    for r, row in enumerate(rows):
        for i, col in enumerate(row):
            solver.add(col == (3 - i if r % 2 else i))
    solver.add(cost == 13)
    require(solver.check() == z3.sat, 'Z3 did not confirm the alternating schedule')


C_SOURCE = r'''
#include <stdint.h>
#include <string.h>
enum { Q = 8380417, N = 256 };
static int32_t add(int32_t a, int32_t b) {
    int32_t sum = a + b;
    return sum >= Q ? sum - Q : sum;
}
static int32_t sub(int32_t a, int32_t b) {
    return a >= b ? a - b : a + Q - b;
}
static int32_t mul(int32_t a, int32_t b) {
    return (int32_t)(((int64_t)a * b) % Q);
}
static void forward(int32_t *x, const int32_t *z) {
    int k = 0;
    for (int len = 128; len; len /= 2) {
        for (int base = 0; base < N; base += 2 * len) {
            int32_t w = z[++k];
            for (int j = base; j < base + len; ++j) {
                int32_t a = x[j], b = mul(w, x[j + len]);
                x[j] = add(a, b);
                x[j + len] = sub(a, b);
            }
        }
    }
}
static void inverse(int32_t *x, const int32_t *z) {
    int k = 256;
    for (int len = 1; len < N; len *= 2) {
        for (int base = 0; base < N; base += 2 * len) {
            int32_t w = Q - z[--k];
            for (int j = base; j < base + len; ++j) {
                int32_t a = x[j], b = x[j + len];
                x[j] = add(a, b);
                x[j + len] = mul(w, sub(a, b));
            }
        }
    }
    for (int j = 0; j < N; ++j) x[j] = mul(x[j], Q - (Q - 1) / N);
}
int reconstruct(const int32_t *matrix, const int32_t *s1, const int32_t *s2,
                const int32_t *z, int alternate, int32_t *out) {
    int32_t cached[N], acc[N];
    int last = -1, transforms = 0;
    for (int row = 0; row < 4; ++row) {
        memset(acc, 0, sizeof(acc));
        for (int step = 0; step < 4; ++step) {
            int col = alternate && (row & 1) ? 3 - step : step;
            if (col != last) {
                memcpy(cached, s1 + col * N, sizeof(cached));
                forward(cached, z);
                ++transforms;
                last = col;
            }
            const int32_t *a = matrix + (4 * row + col) * N;
            for (int j = 0; j < N; ++j) acc[j] = add(acc[j], mul(a[j], cached[j]));
        }
        inverse(acc, z);
        for (int j = 0; j < N; ++j) out[row * N + j] = add(acc[j], s2[row * N + j]);
    }
    return transforms;
}
'''


def array(values):
    return (COEFF * len(values))(*values)


def matrix_from_rho(rho):
    matrix = []
    for row in range(4):
        for col in range(4):
            xof = hashlib.shake_128(rho + bytes([col, row]))
            length = 840
            while True:
                stream = xof.digest(length)
                poly = [int.from_bytes(stream[i:i + 3], 'little') & 0x7fffff for i in range(0, length, 3)]
                valid = [v for v in poly if v < Q]
                if len(valid) >= N:
                    matrix.extend(valid[:N])
                    break
                length *= 2
    return array(matrix)


def decode_eta(blob):
    bits = int.from_bytes(blob, 'little')
    digits = [(bits >> (3 * i)) & 7 for i in range(1024)]
    require(len(blob) == 384 and max(digits) <= 4, 'invalid ML-DSA-44 eta field')
    return array([(2 - digit) % Q for digit in digits])


def pack(values, width):
    require(all(0 <= v < 1 << width for v in values), 'coefficient outside field')
    bits = sum(v << (i * width) for i, v in enumerate(values))
    return bits.to_bytes(len(values) * width // 8, 'little')


def test_key(native, zetas, key_index):
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(pk) == 1312 and len(sk) == 2560 and pk[:32] == sk[:32], 'stock key layout')
        matrix = matrix_from_rho(sk[:32])
        s1, s2 = decode_eta(sk[128:512]), decode_eta(sk[512:896])
        out = [(COEFF * 1024)(), (COEFF * 1024)()]
        message = b'Sitoshi ML-DSA restore fixture\x00' + key_index.to_bytes(4, 'little')
        signature = signer.sign(message)
        for mode, expected in enumerate((16, 13)):
            require(native(matrix, s1, s2, zetas, mode, out[mode]) == expected, 'forward transform count')
            high = [(v + 4095) >> 13 for v in out[mode]]
            low = [4096 - (v - (h << 13)) for v, h in zip(out[mode], high)]
            public = sk[:32] + pack(high, 10)
            require(public == pk and pack(low, 13) == sk[896:], 'stock public key or secret rounding field mismatch')
            require(hashlib.shake_256(public).digest(64) == sk[64:128], 'stock public-key hash mismatch')
            require(signer.verify(message, signature, public) and not signer.verify(message + b'!', signature, public), 'payment binding check')
        require(out[0][:] == out[1][:], 'row arithmetic differs')
        pairs = []
        for trial in range(8):
            first = (trial + key_index) % 2
            elapsed = [0, 0]
            for mode in (first, 1 - first):
                start = time.thread_time_ns()
                for _ in range(16):
                    native(matrix, s1, s2, zetas, mode, out[mode])
                elapsed[mode] = time.thread_time_ns() - start
            pairs.append({'first': first, 'straight_ns': elapsed[0], 'alternating_ns': elapsed[1]})
        return pairs


ANNEX = '''

= Research results after the v0.9 release

== ML-DSA-44 wallet key restoration

A wallet that finishes one public-key row at a time can retain the last transformed secret polynomial for the next row. Reading the four columns in alternating directions reduced the forward-transform count from 16 to 13. Both schedules performed four inverse transforms. Across eight fresh liboqs keys, each schedule reproduced the enrolled public key and the packed secret rounding field byte for byte. Each reconstructed public key verified the signed test message and rejected a changed message.

Z3 excluded a schedule below 13 under three assumptions. The transform cache starts empty, holds one column, and each row visits all four columns before the next row starts. The native comparison used a 1,024-byte cache and a 1,024-byte accumulator. Its matrix and decoded inputs were already resident. Those two buffer sizes describe arithmetic workspace only. Turn 1682 measured a different layout that stores partial sums in the resident key destinations and uses four forward and four inverse transforms. Whole-device peak RAM remains open.

== SIT-BIP-0501 recovery proof size

Turn 1684 checked the last-hardened-hop HMAC against four fixtures. The largest R8 circuit used 214,729 AND gates and its three-party wire estimate was 5,927,711 bytes. Turn 1689 then serialized both addition variants on one fixture. The ripple proof used 543,996 fewer bytes than the carry-save proof. These results cover the specified HMAC computation. Payment authorization and disclosure safety remain under review.
'''


def record_draft():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    addition = ANNEX.encode('utf-8')
    if addition in before:
        return 'already recorded'
    require(b'== ML-DSA-44 wallet key restoration\n\nA wallet that finishes' not in before, 'existing passage needs editorial reconciliation')
    # Use a sibling input so the private compile resolves the same relative assets.
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as file:
        candidate = Path(file.name)
    try:
        candidate.write_bytes(before + addition)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, stdout=subprocess.PIPE, timeout=180)
        require(draft.read_bytes() == before, 'archival source changed during private compile')
        candidate.chmod(draft.stat().st_mode)
        candidate.replace(draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record-draft', action='store_true')
    args = parser.parse_args()
    prove_schedule()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    zetas = array([0] + [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(1, 256)])
    with tempfile.TemporaryDirectory() as tmp:
        source, library = Path(tmp) / 'rows.c', Path(tmp) / 'rows.so'
        source.write_text(C_SOURCE, encoding='utf-8')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
        native = ct.CDLL(str(library)).reconstruct
        native.argtypes = [PTR, PTR, PTR, PTR, ct.c_int, PTR]
        native.restype = ct.c_int
        panels = [test_key(native, zetas, k) for k in range(8)]
    ratios = [p['alternating_ns'] / p['straight_ns'] for panel in panels for p in panel]
    print(json.dumps(dict(arithmetic_gate='PASS', z3_below_13='unsat', z3_at_13='sat', exact_stock_keypairs=len(panels), forward_counts=[16, 13], inverse_per_restore=4, explicit_arithmetic_buffers_bytes=2048, cpu=cpu, calls_per_timing=16, median_paired_ratio=statistics.median(ratios), timings=panels, timing_scope='Native row arithmetic and ctypes dispatch, with pre-expanded inputs. Excludes packing, signing, allocation and matrix generation.')), flush=True)
    if args.record_draft:
        print(json.dumps({'archival_draft': record_draft(), 'public_release_requested': False}), flush=True)


if __name__ == '__main__':
    main()
