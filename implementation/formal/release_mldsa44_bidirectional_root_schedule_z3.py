"""Verify an eight-factor ML-DSA-44 root schedule and measure its software cost."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import z3

ROOT = Path(__file__).resolve().parents[2]
Q, N, ROOT512 = 8380417, 256, 1753
U32 = ctypes.c_uint32
MARK = '// release-editor: ML-DSA bidirectional root schedule'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def reverse8(x):
    return int(f'{x:08b}'[::-1], 2)


def root_tables():
    require(pow(ROOT512, 256, Q) == Q - 1, 'root order')
    full = [pow(ROOT512, reverse8(i), Q) for i in range(N)]
    factors = [pow(ROOT512, (3 * (128 >> t) - 256) % 512, Q) for t in range(8)]
    for i in range(255):
        t = (i ^ (i + 1)).bit_length() - 1
        require(full[i] * factors[t] % Q == full[i + 1], f'root update {i}')
    return full, factors


def schedule_proof():
    i = z3.BitVec('root_index', 8)

    def rev(x):
        return z3.BV2Int(z3.Concat(*[z3.Extract(j, j, x) for j in range(8)]))

    def prove(domain, forbidden):
        s = z3.Solver()
        s.set(timeout=10000)
        s.add(domain)
        require(s.check() == z3.sat, 'empty proof domain')
        s.add(forbidden)
        require(s.check() == z3.unsat, 'root schedule lemma failed')

    for t in range(8):
        mask = (1 << (t + 1)) - 1
        domain = (i & mask) == (1 << t) - 1
        prove(domain, rev(i + 1) - rev(i) != 3 * (128 >> t) - 256)
    for h in range(8):
        groups = 1 << h
        # i is the forward root index. The reflected index selects its inverse up to sign.
        domain = z3.And(z3.UGE(i, groups), z3.ULE(i, 2 * groups - 1))
        reflected = z3.BitVecVal(3 * groups - 1, 8) - i
        prove(domain, rev(i) + rev(reflected) != 256)
    return {'successor_classes_unsat': 8, 'inverse_stage_reflections_unsat': 8}


C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#define Q 8380417u
#define N 256u
static const uint32_t roots[] = { ROOT_VALUES };
static inline uint32_t mul(uint32_t a, uint32_t b) { return (uint64_t)a * b % Q; }
static inline uint32_t plus(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return s >= Q ? s - Q : s;
}
static inline uint32_t minus(uint32_t a, uint32_t b) { return a >= b ? a-b : a+Q-b; }
size_t table_bytes(void) { return sizeof(roots); }
#if COMPACT
/* Called only for i < 255. The number of trailing ones selects a root ratio. */
static inline uint32_t advance(uint32_t w, unsigned i) {
    return mul(w, roots[__builtin_ctz(~i)]);
}
#endif
static void transform(uint32_t *a, int inverse) {
#if COMPACT
    uint32_t w = roots[0]; /* root at forward index 1 */
    uint32_t stage_seed = 1753u; /* root at inverse starting index 128 */
#endif
    for (unsigned stage = 0; stage < 8; ++stage) {
        unsigned groups = inverse ? (128u >> stage) : (1u << stage);
        unsigned span = 128u / groups;
#if COMPACT
        if (inverse) w = stage_seed;
#endif
        for (unsigned g = 0; g < groups; ++g) {
            unsigned idx = groups + g;
#if COMPACT
            unsigned block = inverse ? groups - 1 - g : g;
            uint32_t z = inverse ? Q-w : w;
#else
            unsigned block = g;
            uint32_t z = inverse ? Q-roots[2*groups-1-g] : roots[idx];
#endif
            unsigned start = 2*span*block;
            for (unsigned j = start; j < start+span; ++j) {
                uint32_t x = a[j], y = a[j+span];
                if (inverse) {
                    a[j] = plus(x,y);
                    a[j+span] = mul(z,minus(x,y));
                } else {
                    uint32_t v = mul(z,y);
                    a[j] = plus(x,v);
                    a[j+span] = minus(x,v);
                }
            }
#if COMPACT
            if ((!inverse && idx < 255) || (inverse && g+1 < groups)) w = advance(w,idx);
#endif
        }
#if COMPACT
        if (inverse && stage < 7) stage_seed = mul(stage_seed,stage_seed);
#endif
    }
    if (inverse) for (unsigned j = 0; j < N; ++j) a[j] = mul(a[j],INV_N);
}
void batch(uint32_t *a, unsigned count, int inverse) {
    for (unsigned i=0; i<count; ++i) transform(a+N*i,inverse);
}
'''


def compile_kernel(directory, label, values):
    src = directory / (label + '.c')
    lib = directory / (label + '.so')
    src.write_text(C_SOURCE.replace('ROOT_VALUES', ','.join(map(str, values))).replace('INV_N', str(pow(N, -1, Q)) + 'u'))
    subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-DCOMPACT=' + str(int(label == 'compact')), str(src), '-o', str(lib)], check=True)
    sections = {}
    for line in subprocess.check_output(['size', '-A', str(lib)], text=True).splitlines():
        fields = line.split()
        if len(fields) >= 2 and fields[0] in {'.text', '.rodata'}:
            sections[fields[0]] = int(fields[1])
    require(set(sections) == {'.text', '.rodata'}, 'ELF section accounting')
    handle = ctypes.CDLL(str(lib))
    handle.table_bytes.restype = ctypes.c_size_t
    handle.batch.argtypes = [ctypes.POINTER(U32), ctypes.c_uint, ctypes.c_int]
    handle.batch.restype = None
    require(handle.table_bytes() == 4 * len(values), 'native table accounting')
    return handle, {'root_bytes': handle.table_bytes(), 'elf_section_bytes': sections, 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest()}


def basis_gate(kernels):
    points = [pow(ROOT512, 2 * reverse8(k) + 1, Q) for k in range(N)]
    require(len(set(points)) == N and all(pow(x, N, Q) == Q-1 for x in points), 'evaluation domain')
    inv_n = pow(N, -1, Q)
    for inverse in (False, True):
        expected = []
        for j in range(N):
            if inverse:
                expected.extend(inv_n * pow(points[j], -k, Q) % Q for k in range(N))
            else:
                expected.extend(pow(x, j, Q) for x in points)
        for name, kernel in kernels.items():
            basis = (U32 * (N*N))()
            for j in range(N):
                basis[j*N+j] = 1
            kernel.batch(basis, N, inverse)
            require(list(basis) == expected, f'{name} basis mismatch, inverse={inverse}')


def paired_times(kernels):
    rng = random.Random(2453)
    count = 64
    storage = U32 * (N * count)
    original = storage(*(rng.randrange(Q) for _ in range(N * count)))
    results = {}
    for direction, inverse in [('forward', False), ('inverse', True)]:
        rows = {name: [] for name in kernels}
        expected = None
        for pair in range(-1, 12):
            order = list(kernels) if pair % 2 == 0 else list(reversed(kernels))
            for name in order:
                buf = storage.from_buffer_copy(original)
                start = time.thread_time_ns()
                kernels[name].batch(buf, count, inverse)
                elapsed = time.thread_time_ns() - start
                output = bytes(buf)
                if expected is None:
                    expected = output
                require(output == expected, f'{direction} random corpus diverged')
                if pair >= 0:
                    rows[name].append(elapsed / count)
        delta = [b-a for a,b in zip(rows['full'], rows['compact'])]
        results[direction] = {'ns_per_transform': rows, 'paired_median_extra_ns': statistics.median(delta), 'compact_faster_pairs': sum(d < 0 for d in delta)}
    return results


def check_public_archive():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text()
    versions = [f'0.{i}' for i in range(1, 10)] + [f'1.{i}' for i in range(4)]
    digests = {}
    for v in versions:
        name = f'Sitoshi-PQ-BTC-v{v}.pdf'
        rows = [r for r in manifest.splitlines() if name in r]
        require(len(rows) == 1, 'manifest entry ' + name)
        digest = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(re.findall(r'\b[0-9a-fA-F]{64}\b', rows[0].lower()) == [digest], 'public digest ' + name)
        digests[v] = digest
    require(digests['1.3'] == '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8', 'v1.3 publication anchor')
    return digests


def replay_original():
    path = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z5_p1_attested_intake_k2.py'
    out = subprocess.check_output([sys.executable, str(path)], cwd=ROOT, text=True, timeout=150)
    rows = [line for line in out.splitlines() if line.startswith('PASS:') and 'Z5_K2_ATTESTED_INTAKE_R65' in line]
    require(len(rows) == 1 and all(key in rows[0] for key in ('0/500', 'z5_admits=0', '27/27')), 'Z5 replay receipt')
    return rows[0]


def update_draft(report):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARK.encode() in original:
        return 'first passing measurement already archived'
    sizes = report['kernels']
    f = report['timing']['forward']['paired_median_extra_ns']
    i = report['timing']['inverse']['paired_median_extra_ns']
    text = f'''\n\n{MARK}\n== ML-DSA-44 transform storage\n\nTurn 2453 used a 1,024-byte read-only table during seed restore. A separate native transform experiment replaced its own 1,024-byte reference table with eight 32-bit root ratios (32 bytes). Consecutive bit-reversed exponents select the ratio by the number of trailing one bits in the index. Visiting independent inverse butterfly groups in reverse order lets both directions use those same ratios. Z3 checked the eight successor classes and all eight inverse stages. Both native implementations matched direct polynomial evaluation and its inverse on all 256 basis vectors.\n\nOn one pinned RunPod core, the paired median compact-minus-reference time per transform was {f:+.1f} ns forward and {i:+.1f} ns inverse across 12 pairs. The compiled text sections measured {sizes['full']['elf_section_bytes']['.text']} and {sizes['compact']['elf_section_bytes']['.text']} bytes respectively. These canonical-residue C kernels measure the storage and timing of a transform in isolation. Integration into the stock-compatible seed restore, complete signer timing, physical device memory and leakage remain open.\n\nThe original SIT-BIP-0002 Z5 intake replay passed its 27 checks, including agreement across 500 modeled epochs. Qualifying native arm64, Apple Silicon and riscv64 receipts remain the release blocker recorded at Turn 2453.\n'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Keep the trial source alongside the real draft so relative includes resolve identically.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as file:
            candidate = Path(file.name)
        try:
            candidate.write_bytes(original + text.encode())
            shutil.copymode(draft, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
            require(draft.read_bytes() == original, 'archival draft changed during verification')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--archive', action='store_true')
    archive = args.parse_args().archive
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    proof = schedule_proof()
    full, compact = root_tables()
    kernels, sizes = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        for name, values in [('full', full), ('compact', compact)]:
            kernels[name], sizes[name] = compile_kernel(Path(tmp), name, values)
        basis_gate(kernels)
        timings = paired_times(kernels)
    report = {'proof': proof, 'kernels': sizes, 'basis_vectors_per_direction_per_kernel': N, 'timing': timings, 'pinned_cpu': cpu, 'machine': os.uname().machine, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'z3': z3.get_version_string(), 'original_replay': replay_original(), 'public_digests': check_public_archive(), 'scope': 'Canonical-residue software transforms. Timing includes one native batch dispatch per 64 transforms. The inverse kernels visit groups in different orders. Key generation and physical signer measurements are outside this trial.'}
    report['draft'] = update_draft(report) if archive else 'verification only'
    print(json.dumps(dict(report, status='PASS'), indent=2))


if __name__ == '__main__':
    main()
