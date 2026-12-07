"""Measure the within-host noise floor for a proposed cross-reporter agreement test."""
import argparse
import ctypes as ct
from fractions import Fraction
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import tempfile

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/pq_same_host_peer_repeatability.json'
BASE = 'ML-DSA-44'
TARGETS = ('Falcon-padded-512', 'MAYO-1', 'MAYO-2', 'SQIsign-p324-3')
SUITES = (BASE,) + TARGETS
BANK = 4
ROUNDS = 12
ORDERS = tuple(itertools.permutations(('A0', 'A1', 'B')))
TARGET_NS = 5_000_000

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stddef.h>
#include <time.h>

static int timestamp(uint64_t *ns) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) return 0;
    *ns = (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
    return 1;
}

uint64_t measure(const char *name, const uint8_t *pk, size_t pk_stride,
                 const uint8_t *msg, const uint8_t *sig, size_t sig_stride,
                 const size_t *lengths, size_t count, size_t cycles, int cpu) {
    OQS_SIG *alg = OQS_SIG_new(name);
    uint64_t start = 0, stop = 0, elapsed = 0;
    if (!alg) return 0;
    if (alg->length_public_key != pk_stride || count == 0 || cycles == 0) goto done;
    for (size_t i = 0; i < count; ++i) {
        if (!lengths[i] || lengths[i] > sig_stride || lengths[i] > alg->length_signature) goto done;
    }
    if (sched_getcpu() != cpu || !timestamp(&start)) goto done;
    for (size_t r = 0; r < cycles; ++r) {
        for (size_t i = 0; i < count; ++i) {
            if (OQS_SIG_verify(alg, msg + 32*i, 32, sig + sig_stride*i,
                               lengths[i], pk + pk_stride*i) != OQS_SUCCESS) goto done;
        }
    }
    if (timestamp(&stop) && stop > start && sched_getcpu() == cpu) elapsed = stop - start;
done:
    OQS_SIG_free(alg);
    return elapsed;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def core_record(cpu):
    top = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
    return {'cpu': cpu, 'package': int((top / 'physical_package_id').read_text()),
            'core': int((top / 'core_id').read_text()),
            'siblings': (top / 'thread_siblings_list').read_text().strip()}


def choose_cores(allowed):
    records = [core_record(cpu) for cpu in sorted(allowed)]
    a = records[0]
    candidates = [b for b in records if (a['package'], a['core']) != (b['package'], b['core'])
                  and a['siblings'] != b['siblings']]
    require(candidates, 'Two distinct physical cores in the allowed CPU set are required')
    b = min(candidates, key=lambda row: (row['package'] != a['package'], row['cpu']))
    return {'A': a, 'B': b}


def make_fixtures():
    banks = {}
    for suite in SUITES:
        bank = []
        for index in range(BANK):
            msg = hashlib.sha256(f'Sitoshi/PQ-peer-control/v1/{suite}/{index}'.encode()).digest()
            with oqs.Signature(suite) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            bank.append({'pk': pk.hex(), 'msg': msg.hex(), 'sig': sig.hex()})
        banks[suite] = bank
    return banks


def check_fixtures(banks):
    require(set(banks) == set(SUITES), 'fixture suite mismatch')
    for suite, bank in banks.items():
        require(len(bank) == BANK and len({r['pk'] for r in bank}) == BANK, 'fixture key count')
        with oqs.Signature(suite) as verifier:
            for index, row in enumerate(bank):
                pk, msg, sig = (bytes.fromhex(row[k]) for k in ('pk', 'msg', 'sig'))
                expected = hashlib.sha256(f'Sitoshi/PQ-peer-control/v1/{suite}/{index}'.encode()).digest()
                require(msg == expected and verifier.verify(msg, sig, pk), f'{suite} fixture {index}')
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                require(not verifier.verify(changed, sig, pk), f'{suite} accepted changed digest')


def build(directory):
    src, lib = Path(directory) / 'panel.c', Path(directory) / 'panel.so'
    src.write_text(NATIVE)
    try:
        flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    cmd = ['cc', '-O2', '-std=c11', '-shared', '-fPIC', str(src), '-o', str(lib), *flags, '-pthread']
    subprocess.run(cmd, check=True)
    dll = ct.CDLL(str(lib))
    cstr, size = ct.c_char_p, ct.c_size_t
    dll.measure.argtypes = [cstr, cstr, size, cstr, cstr, size, ct.POINTER(size), size, size, ct.c_int]
    dll.measure.restype = ct.c_uint64
    dll.OQS_version.argtypes = []
    dll.OQS_version.restype = cstr
    return dll


def native_bank(suite, rows):
    keys, msgs, sigs = ([bytes.fromhex(row[k]) for row in rows] for k in ('pk', 'msg', 'sig'))
    require(len({len(pk) for pk in keys}) == 1 and all(len(m) == 32 for m in msgs), 'invalid strides')
    stride = max(map(len, sigs))
    return (suite.encode(), b''.join(keys), len(keys[0]), b''.join(msgs),
            b''.join(sig.ljust(stride, b'\0') for sig in sigs), stride,
            (ct.c_size_t * BANK)(*map(len, sigs)), BANK)


def duration(dll, bank, cycles, cpu):
    ns = dll.measure(*bank, cycles, cpu)
    require(ns > 0, f'native signature check, CPU pin, or clock failed on CPU {cpu}')
    return ns


def calibrate(dll, bank, cpu):
    cycles = 1
    while True:
        ns = duration(dll, bank, cycles, cpu)
        if ns >= TARGET_NS or cycles >= 8192:
            return cycles
        cycles = min(8192, cycles * max(2, min(8, (TARGET_NS + ns - 1) // ns)))


def target_order(round_no, visit_index):
    shift = (round_no + visit_index) % len(TARGETS)
    rotated = TARGETS[shift:] + TARGETS[:shift]
    return rotated[::-1] if (round_no // len(TARGETS)) % 2 else rotated


def collect(dll, banks, cores):
    packed = {s: native_bank(s, bank) for s, bank in banks.items()}
    first = cores['A']['cpu']
    os.sched_setaffinity(0, {first})
    cycles = {s: calibrate(dll, args, first) for s, args in packed.items()}
    raw = []
    for r in range(ROUNDS):
        for j, visit in enumerate(ORDERS[r % len(ORDERS)]):
            cpu = cores[visit[0]]['cpu']
            os.sched_setaffinity(0, {cpu})
            for suite in target_order(r, j):
                for name in (BASE, suite):
                    duration(dll, packed[name], 1, cpu)
                before = duration(dll, packed[BASE], cycles[BASE], cpu)
                work = duration(dll, packed[suite], cycles[suite], cpu)
                after = duration(dll, packed[BASE], cycles[BASE], cpu)
                raw.append({'round': r, 'visit': visit, 'cpu': cpu, 'suite': suite,
                            'baseline_before_ns': before, 'target_ns': work, 'baseline_after_ns': after})
    return cycles, raw


def agrees(x, y):
    return 20 * max(x, y) <= 21 * min(x, y)


def summarize(report):
    require(agrees(100, 105) and agrees(105, 100) and not agrees(100, 106), 'agreement boundary')
    cores, cycles = report['cores'], report['cycles']
    a, b = cores['A'], cores['B']
    require(a['cpu'] != b['cpu'] and a['siblings'] != b['siblings'] and
            (a['package'], a['core']) != (b['package'], b['core']), 'topology mismatch')
    require(set(cycles) == set(SUITES) and all(type(n) is int and 1 <= n <= 8192 for n in cycles.values()), 'cycles')
    expected = [(r, v, s) for r in range(ROUNDS) for j, v in enumerate(ORDERS[r % len(ORDERS)])
                for s in target_order(r, j)]
    raw = report['raw']
    require([(row['round'], row['visit'], row['suite']) for row in raw] == expected, 'incomplete or reordered panel')
    values = {}
    for row in raw:
        r, v, s = row['round'], row['visit'], row['suite']
        require(row['cpu'] == cores[v[0]]['cpu'], 'unexpected CPU')
        pre, work, post = (row[k] for k in ('baseline_before_ns', 'target_ns', 'baseline_after_ns'))
        require(all(type(t) is int and t > 0 for t in (pre, work, post)), 'invalid timing')
        absolute = Fraction(work, cycles[s] * BANK)
        baseline = Fraction(pre + post, 2 * cycles[BASE] * BANK)
        values[r, v, s] = (absolute, absolute / baseline)
    out = {}
    for s in TARGETS:
        out[s] = {}
        for k, metric in enumerate(('ns_per_verify', 'relative_to_ml_dsa_44')):
            groups = {v: [values[r, v, s][k] for r in range(ROUNDS)] for v in ('A0', 'A1', 'B')}
            result = {'median_by_visit': {v: float(statistics.median(xs)) for v, xs in groups.items()}}
            for v, label in [('A1', 'same_core'), ('B', 'other_core')]:
                pairs = list(zip(groups['A0'], groups[v]))
                result[label] = {'rounds_within_5pct': sum(agrees(x, y) for x, y in pairs),
                                 'rounds': len(pairs),
                                 'medians_within_5pct': agrees(statistics.median(groups['A0']), statistics.median(groups[v])),
                                 'median_paired_spread': float(statistics.median(max(x, y) / min(x, y) for x, y in pairs))}
            out[s][metric] = result
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        report = json.loads(DATA.read_text())
        require(report['schema'] == 1, 'unknown schema')
        check_fixtures(report['fixtures'])
        require(summarize(report) == report['summary'], 'archived summary differs from raw panels')
    else:
        allowed = os.sched_getaffinity(0)
        cores = choose_cores(allowed)
        banks = make_fixtures()
        check_fixtures(banks)
        with tempfile.TemporaryDirectory() as tmp:
            dll = build(tmp)
            try:
                cycles, raw = collect(dll, banks, cores)
            finally:
                os.sched_setaffinity(0, allowed)
            version = dll.OQS_version().decode()
        report = {'schema': 1, 'machine': platform.machine(), 'kernel': platform.release(), 'liboqs': version,
                  'cores': cores, 'fixtures': banks, 'cycles': cycles, 'raw': raw,
                  'scope': 'Warm detached verification of fixed 32-byte payment digests on one host. Each cycle verifies all four fixtures. The bracketed ML-DSA ratio is a diagnostic. K2 first-use/reference pricing, V2 peer draws and independent hardware provenance require separate receipts.'}
        report['summary'] = summarize(report)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
            tmp_path = Path(f.name)
        try:
            tmp_path.write_text(json.dumps(report, indent=2) + '\n')
            archived = json.loads(tmp_path.read_text())
            require(summarize(archived) == archived['summary'], 'serialization mismatch')
            os.replace(tmp_path, DATA)
        finally:
            tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(DATA.relative_to(ROOT)),
                      'cores': report['cores'], 'panels': len(report['raw']), 'summary': report['summary']}))


if __name__ == '__main__':
    main()
