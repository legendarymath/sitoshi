"""Independent stock-liboqs timing receipt for the SIT-BIP-0002 D4 review.

Use --save-bank FILE on the first run and --load-bank FILE for exact replay.
The bank contains public keys, synthetic payment digests and signatures only.
Run on Linux. No Bitcoin block, FE-1 verifier or physical wallet is simulated.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import secrets
import statistics
import subprocess
import tempfile
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

import oqs

SCHEMES = {'Falcon-padded-512': (897, 666), 'ML-DSA-44': (1312, 2420)}
LAYOUTS = ('eight_by_eight', 'sixty_four_keys', 'five_hundred_twelve_keys')
ROUNDS = 12
BLOCK = 4_000_000
LIMIT = Fraction(6, 5) * 2306
ARCHIVED_FACTOR = Fraction(101563, 100000)

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <time.h>
typedef int (*verify_fn)(const void *, const unsigned char *, size_t,
                         const unsigned char *, size_t, const unsigned char *);
int visit(verify_fn verify, const void *scheme, const unsigned char *rows,
          size_t keysz, size_t sigsz, size_t slots, size_t checks, uint64_t *ns) {
    const size_t stride = keysz + 32 + sigsz;
    struct timespec start, stop;
    if (!slots || !checks || checks % slots) return -1;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -2;
    size_t slot = 0;
    for (size_t i = 0; i < checks; ++i) {
        const unsigned char *pk = rows + stride * slot;
        const unsigned char *msg = pk + keysz;
        if (verify(scheme, msg, 32, msg + 32, sigsz, pk) != 0) return -3;
        if (++slot == slots) slot = 0;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &stop)) return -4;
    int64_t elapsed = (int64_t)(stop.tv_sec - start.tv_sec) * 1000000000LL
                    + (stop.tv_nsec - start.tv_nsec);
    if (elapsed <= 0) return -5;
    *ns = (uint64_t)elapsed;
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one mapped liboqs, found {paths}')
    return paths.pop()


def create_bank():
    nonce = secrets.token_bytes(32)
    bank = {}
    for name in SCHEMES:
        rows = []
        for index in range(512):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                for payment in range(8 if index < 8 else 1):
                    msg = hashlib.sha256(b'Sitoshi/D4/Surveyor/payment/v1' + nonce + index.to_bytes(4, 'big') + bytes([payment])).digest()
                    rows.append([pk.hex(), msg.hex(), signer.sign(msg).hex()])
        bank[name] = rows
    return bank


def pack_bank(bank):
    require(set(bank) == set(SCHEMES), 'Suite mismatch')
    packed = {}
    messages = {}
    for name, (pk_bytes, sig_bytes) in SCHEMES.items():
        rows = [tuple(bytes.fromhex(x) for x in row) for row in bank[name]]
        require(len(rows) == 568, 'Wrong fixture count')
        first = rows[:64:8] + rows[64:]
        require(len({pk for pk, _, _ in first}) == 512, 'Repeated independent key')
        require(all(rows[i][0] == first[i // 8][0] for i in range(64)), 'Wrong 8-key grouping')
        messages[name] = [msg for _, msg, _ in rows]
        require(len(set(messages[name])) == len(rows), 'Duplicate payment digest')
        require(len({sig for _, _, sig in rows}) == len(rows), 'Duplicate signature')
        with oqs.Signature(name) as verifier:
            for pk, msg, sig in rows:
                require((len(pk), len(msg), len(sig)) == (pk_bytes, 32, sig_bytes), 'Unexpected wire lengths')
                require(verifier.verify(msg, sig, pk), 'Stock positive control failed')
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                require(not verifier.verify(changed, sig, pk), 'Stock changed-payment control failed')
        layouts = {'bank8': first[:8], 'eight_by_eight': rows[:64], 'sixty_four_keys': first[:64], 'five_hundred_twelve_keys': first}
        packed[name] = {layout: (b''.join(b''.join(row) for row in subset), len(subset)) for layout, subset in layouts.items()}
    require(messages['Falcon-padded-512'] == messages['ML-DSA-44'], 'Suites used different payment digests')
    return packed


def charge(relative):
    max_checks = LIMIT // (ARCHIVED_FACTOR * relative)
    value = BLOCK // (max_checks + 1) + 1
    require((BLOCK // value) * ARCHIVED_FACTOR * relative <= LIMIT, 'Charge fails bound')
    if value > 1:
        require((BLOCK // (value - 1)) * ARCHIVED_FACTOR * relative > LIMIT, 'Charge is not minimal')
    return value


def ceil_ratio(value, scale):
    return Fraction(-((-value.numerator * scale) // value.denominator), scale)


def measure(visit, verify, handles, packed, core, core_index):
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'Affinity failed')
    results = {}
    names = list(SCHEMES)
    for layout_index, layout in enumerate(LAYOUTS):
        n = packed[names[0]][layout][1]
        def timed(name, variant):
            data, count = packed[name][variant]
            elapsed = ct.c_uint64()
            pk_bytes, sig_bytes = SCHEMES[name]
            rc = visit(verify, handles[name], data, pk_bytes, sig_bytes, count, n, ct.byref(elapsed))
            require(rc == 0, f'Native verification visit failed: {name}/{variant}/{rc}')
            return elapsed.value
        for name in names:
            timed(name, 'bank8')
            timed(name, layout)
        samples = {name: [] for name in names}
        for r in range(ROUNDS):
            phase = r + core_index + layout_index
            suite_order = names if phase % 2 == 0 else names[::-1]
            for s, name in enumerate(suite_order):
                order = ('bank8', layout) if (phase // 2 + s) % 2 == 0 else (layout, 'bank8')
                times = {variant: timed(name, variant) for variant in order}
                samples[name].append([times['bank8'], times[layout]])
        factors = {name: [Fraction(distinct, repeated) for repeated, distinct in visits] for name, visits in samples.items()}
        f, m = (factors[name] for name in names)
        relative = statistics.median(f) / statistics.median(m)
        paired = statistics.median([x / y for x, y in zip(f, m)])
        upward = ceil_ratio(relative, 1_000_000)
        results[layout] = {'checks_per_visit': n, 'raw_cpu_ns_bank8_then_distinct': samples,
                           'distinct_median_us_per_verify': {name: statistics.median([v[1] for v in visits]) / (1000 * n) for name, visits in samples.items()},
                           'relative_ratio_of_medians': float(relative), 'median_roundwise_relative': float(paired),
                           'relative_rounded_up': str(upward), 'minimal_candidate_wu': charge(upward)}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--load-bank', type=Path)
    group.add_argument('--save-bank', type=Path)
    args = parser.parse_args()
    require(charge(Fraction(1)) == 1468 and charge(Fraction(10935, 10000)) == 1606, 'Archived price controls failed')
    allowed = sorted(os.sched_getaffinity(0))
    require(len(allowed) >= 3, 'Need three allowed logical CPUs')
    cores = [allowed[0], allowed[len(allowed) // 2], allowed[-1]]
    bank = json.loads(args.load_bank.read_text()) if args.load_bank else create_bank()
    packed = pack_bank(bank)
    encoded = json.dumps(bank, sort_keys=True, separators=(',', ':')).encode()
    if args.save_bank:
        with args.save_bank.open('xb') as dest:
            dest.write(encoded)
    path = loaded_library()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
        source = Path(temp) / 'visit.c'
        binary = Path(temp) / 'visit.so'
        source.write_text(NATIVE)
        subprocess.run(['cc', '-O2', '-std=c11', '-D_POSIX_C_SOURCE=200809L', '-shared', '-fPIC', str(source), '-o', str(binary)], check=True)
        native = ct.CDLL(str(binary))
        visit = native.visit
        visit.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_size_t, ct.c_size_t, ct.POINTER(ct.c_uint64)]
        visit.restype = ct.c_int
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        handles = {}
        for name in SCHEMES:
            handle = lib.OQS_SIG_new(name.encode())
            require(handle, f'Native suite unavailable: {name}')
            stack.callback(lib.OQS_SIG_free, handle)
            handles[name] = handle
        stack.callback(os.sched_setaffinity, 0, set(allowed))
        panel = {core: measure(visit, verify, handles, packed, core, i) for i, core in enumerate(cores)}
    matched = max(row[key]['minimal_candidate_wu'] for row in panel.values() for key in LAYOUTS[:2])
    wider = max(row[LAYOUTS[2]]['minimal_candidate_wu'] for row in panel.values())
    candidate = max(1608, matched)
    cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    print(json.dumps({'status': 'MEASUREMENT_COMPLETE', 'host_arch': platform.machine(), 'cpu_model': cpu_model,
                      'pinned_logical_cpus': cores, 'library': str(path), 'library_sha256': digest(path.read_bytes()),
                      'public_bank_sha256': digest(encoded), 'helper_source_sha256': digest(NATIVE.encode()),
                      'wire_bytes_pk_sig': SCHEMES, 'rounds': ROUNDS, 'panel': panel,
                      'matched_layout_max_wu': matched, 'additional_512_key_max_wu': wider,
                      'matched_candidate_with_d4_floor_wu': candidate,
                      'fe1_conditional_carry_wu': (1641 * candidate + 1470) // 1471,
                      'archived_rt_d21_64_wu': 1610, 'archived_rt_d21_block_wu': 1595,
                      'scope': 'Stock signature verification and matched repeated controls on one host. FE-1 carry is arithmetic. The 512-key row is a separate working-set measurement. The council must reconcile receipt eligibility before publishing a charge.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
