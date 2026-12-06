"""Replay the payment certificate and test the additive R6.21 CPU model on mixed native workloads."""
import argparse
import ctypes as ct
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory, NamedTemporaryFile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
BLOCK = 4_000_000
ML = 3256
FALCON = 6961
ANCHOR = 1024
KEYS = 32
NAMES = ('ML-DSA-44', 'Falcon-padded-512')
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
PRIOR = Path('implementation/formal/release_r621_payment_batch_targets_z3.py')

# Both orders go through the same public liboqs verify function. Only the order array changes.
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <time.h>
typedef struct {
    const OQS_SIG *algorithm;
    const uint8_t *message, *signature, *public_key;
    size_t signature_size;
} Fixture;
int64_t measure(const Fixture *fixtures, size_t count, const uint16_t *order, size_t n) {
    struct timespec begin, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &begin)) return -1;
    for (size_t i = 0; i < n; ++i) {
        if (order[i] >= count) return -2;
        const Fixture *f = &fixtures[order[i]];
        if (OQS_SIG_verify(f->algorithm, f->message, 32, f->signature,
                           f->signature_size, f->public_key) != OQS_SUCCESS) return -3;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -4;
    return (int64_t)(end.tv_sec - begin.tv_sec) * 1000000000 + end.tv_nsec - begin.tv_nsec;
}
'''

class Fixture(ct.Structure):
    _fields_ = [('algorithm', ct.c_void_p), ('message', ct.c_char_p),
                ('signature', ct.c_char_p), ('public_key', ct.c_char_p), ('size', ct.c_size_t)]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(tmp):
    # The historical checker can compile or update its draft. Run it on private copies.
    shadow = tmp / 'replay'
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, shadow / name, ignore=shutil.ignore_patterns('__pycache__'))
    result = subprocess.run([sys.executable, str(shadow / PRIOR)], cwd=shadow,
                            capture_output=True, text=True, timeout=180)
    if result.returncode or not re.search(r'"exact_batch_cases"\s*:\s*768\b', result.stdout) or not re.search(r'"status"\s*:\s*"PASS"', result.stdout):
        raise RuntimeError('Payment certificate replay failed\n' + result.stdout[-2500:] + result.stderr[-2500:])


def native_library(tmp):
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) == 6:
            path = Path(parts[5]); name = path.name
            if path.is_file() and (name == 'liboqs.so' or name.startswith('liboqs.so.')):
                paths.add(path.resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs from the Python fixture builder, got {paths}')
    library = paths.pop()
    includes = [library.parent.parent / 'include', library.parent.parent.parent / 'include',
                Path('/usr/local/include'), Path('/usr/include'), Path.home() / '_oqs/include']
    flags = [f'-I{p}' for p in includes if (p / 'oqs/oqs.h').is_file()]
    if not flags and shutil.which('pkg-config'):
        import shlex
        flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', 'liboqs'], text=True))
    source = tmp / 'verify.c'; target = tmp / 'verify.so'
    source.write_text(NATIVE)
    subprocess.run(['cc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC',
                    *flags, str(source), str(library), '-o', str(target)], check=True)
    lib = ct.CDLL(str(library)); lib.OQS_SIG_new.argtypes = [ct.c_char_p]; lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]; lib.OQS_SIG_free.restype = None
    runner = ct.CDLL(str(target)).measure
    runner.argtypes = [ct.POINTER(Fixture), ct.c_size_t, ct.POINTER(ct.c_uint16), ct.c_size_t]
    runner.restype = ct.c_int64
    return library, lib, runner


def make_order(m, f, interleaved):
    total = m + f
    ids = []; used = [0, 0]
    for i in range(total):
        is_falcon = ((i + 1) * f // total != i * f // total) if interleaved else i >= m
        k = int(is_falcon)
        ids.append(k * KEYS + used[k] % KEYS); used[k] += 1
    assert used == [m, f]
    return (ct.c_uint16 * total)(*ids)


def benchmark(tmp):
    if not set(NAMES).issubset(oqs.get_enabled_sig_mechanisms()):
        raise RuntimeError(f'Requires exact liboqs mechanisms {NAMES}')
    library, lib, run = native_library(tmp)
    fixtures = (Fixture * (2 * KEYS))(); keep = []; handles = []; fixture_hash = hashlib.sha256()
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    try:
        for k, name in enumerate(NAMES):
            handle = lib.OQS_SIG_new(name.encode()); handles.append(handle)
            if not handle:
                raise RuntimeError(f'No native verifier for {name}')
            for j in range(KEYS):
                msg = hashlib.sha256(f'Sitoshi/R621/mixed/{name}/{j}'.encode()).digest()
                with oqs.Signature(name) as signer:
                    pk = signer.generate_keypair(); sig = signer.sign(msg)
                idx = k * KEYS + j; bad = bytes([msg[0] ^ 1]) + msg[1:]
                keep.append((msg, sig, pk, bad)); fixture_hash.update(hashlib.sha256(msg + pk + sig).digest())
                fixtures[idx] = Fixture(handle, bad, sig, pk, len(sig))
                single = (ct.c_uint16 * 1)(idx)
                if run(fixtures, len(fixtures), single, 1) != -3:
                    raise RuntimeError('Changed-payment control failed')
                fixtures[idx] = Fixture(handle, msg, sig, pk, len(sig))
                if run(fixtures, len(fixtures), single, 1) <= 0:
                    raise RuntimeError('Funded fixture did not verify')
        def timed(order):
            elapsed = run(fixtures, len(fixtures), order, len(order))
            if elapsed <= 0:
                raise RuntimeError(f'Native verify or clock failed: {elapsed}')
            return elapsed
        anchor = make_order(ANCHOR, 0, False); pure_f = make_order(0, 512, False)
        cases = {}; counts = {}
        for share in (25, 50, 75):
            f = BLOCK * share // (100 * FALCON); m = (BLOCK - f * FALCON) // ML
            assert m * ML + f * FALCON <= BLOCK < (m + 1) * ML + f * FALCON
            grouped = make_order(m, f, False); interleaved = make_order(m, f, True)
            assert sorted(grouped) == sorted(interleaved)
            for name, order in [('grouped', grouped), ('interleaved', interleaved)]:
                label = f'{share}_{name}'; cases[label] = order; counts[label] = [m, f]
        cases['pure_falcon_512'] = pure_f
        labels = list(cases); rows = {label: [] for label in labels}
        for order in [anchor, *cases.values()]:
            timed(order)
        for panel in range(9):
            order = labels[panel % len(labels):] + labels[:panel % len(labels)]
            for label in (order if panel % 2 == 0 else reversed(order)):
                before = timed(anchor); sample = timed(cases[label]); after = timed(anchor)
                rows[label].append([before, sample, after])
        ratios = {k: median([Fraction(2 * sample, a + b) for a, sample, b in panel]) for k, panel in rows.items()}
        return {'cpu': cpu, 'machine': platform.machine(), 'liboqs_sha256': digest(library),
                'fixture_sha256': fixture_hash.hexdigest(), 'counts_ml_falcon': counts,
                'thread_cpu_ns_before_work_after': rows}, ratios
    finally:
        for handle in handles:
            if handle:
                lib.OQS_SIG_free(handle)


def additive_certificate(f_charge, f_cost):
    # Work is measured in ML checks. f_cost is a paired median of rational timing ratios.
    def candidate(f):
        m = (BLOCK - f * f_charge) // ML
        return m + f * f_cost, m, f
    work, m_witness, f_witness = max(candidate(f) for f in range(BLOCK // f_charge + 1))
    m, f = z3.Ints('ml_checks falcon_checks'); solver = z3.Solver()
    solver.add(m >= 0, f >= 0, ML * m + f_charge * f <= BLOCK)
    units = m * f_cost.denominator + f * f_cost.numerator
    bound = int(work * f_cost.denominator)
    solver.push(); solver.add(units > bound); upper = solver.check(); solver.pop()
    solver.add(m == m_witness, f == f_witness, units == bound)
    if upper != z3.unsat or solver.check() != z3.sat:
        raise RuntimeError('Z3 and enumeration disagree on the additive bound')
    return {'falcon_wu': f_charge, 'max_ratio': str(work / ANCHOR),
            'maximizer_ml_falcon': [m_witness, f_witness], 'within_1_2': 5 * work <= 6 * ANCHOR}


def archive(section, tmp):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'; original = path.read_bytes()
    old = original.decode('utf-8'); start = '// BEGIN release-r621-mixed-native'; end = '// END release-r621-mixed-native'
    if old.count(start) != old.count(end) or old.count(start) > 1:
        raise RuntimeError('Ambiguous draft markers')
    addition = start + '\n' + section.rstrip() + '\n' + end
    if start in old:
        left, tail = old.split(start); _, right = tail.split(end); new = left + addition + right
    else:
        new = old.rstrip() + '\n\n' + addition + '\n'
    with NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name); stream.write(new.encode('utf-8'))
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(tmp / 'draft-check.pdf')], check=True)
        if path.read_bytes() != original:
            raise RuntimeError('Draft changed during compilation. Rerun against the current draft.')
        shutil.copymode(path, staged); os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--archive', action='store_true'); args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    if digest(pdf) != PUBLIC:
        raise RuntimeError('Public v0.7 differs from its recorded SHA-256')
    with TemporaryDirectory() as directory:
        tmp = Path(directory); replay(tmp); data, ratios = benchmark(tmp)
        f_cost = ratios.pop('pure_falcon_512') * Fraction(ANCHOR, 512)
        bounds = [additive_certificate(charge, f_cost) for charge in (1446, FALCON, 7690)]
        record = {'status': 'PASS', 'prior_payment_cases': 768, 'public_v07_sha256': PUBLIC,
                  'z3': z3.get_version_string(), 'pure_falcon_cost_in_ml_checks': str(f_cost),
                  'conditional_additive_bounds': bounds, 'measured_ratios': {k: str(v) for k, v in ratios.items()},
                  'observed_above_1_2': [k for k, v in ratios.items() if 5 * v > 6], **data}
        text = ['== Mixed ML-DSA and Falcon verification under R6.21',
                'Turn 1337 reported a 6,961 WU host estimate for padded Falcon. Turn 1335 reported 7,690 WU for its native rotating-key median. R621-F1 remains open. The following replay uses 32 independently generated keys per algorithm and a fresh 1,024-check ML-DSA-44 timing on each side of every workload.',
                'The workload fills a 4,000,000 WU check allowance at 3,256 WU per ML-DSA check and 6,961 WU per padded Falcon check. Transaction serialization, first-use key disclosure and script execution are outside this measurement. Each entry gives the median of nine ratios of native thread CPU time to the adjacent baseline mean.']
        for share in (25, 50, 75):
            g, i = f'{share}_grouped', f'{share}_interleaved'; m, f = data['counts_ml_falcon'][g]
            text.append(f'- {m} ML-DSA checks and {f} Falcon checks used {float(ratios[g]):.4f} times the baseline in grouped order and {float(ratios[i]):.4f} times in interleaved order.')
        text.extend(['Under the additive model, one Falcon check costs ' + f'{float(f_cost):.5f} ML-DSA checks on this run. Enumeration and Z3 agreed on the maximum modeled work at each Falcon charge.',
                     *[f"- At {b['falcon_wu']:,} WU, the model maximum is {float(Fraction(b['max_ratio'])):.5f} times the baseline." for b in bounds],
                     'The solver bound assumes constant per-check costs. The six measured workloads test that assumption on one host. Hardware coverage and a consensus choice of CPU baseline remain open.',
                     'The Turn 1339 payment certificate reproduced all 768 cases. Separately, Turn 1340 reported 48 stranded one-time children across 24 R8.1 fixture parents. Its candidate wallet rule excluded all 24 parents in that test. SIT-BIP-0413 remains under review.'])
        if args.archive:
            archive('\n\n'.join(text), tmp)
        print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
