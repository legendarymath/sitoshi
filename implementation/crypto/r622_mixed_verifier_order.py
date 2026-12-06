"""Time R6.22 verification orders against paired SLH controls on one Linux core."""
import ctypes as ct
import ctypes.util
import hashlib
import importlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
from collections import Counter
from contextlib import ExitStack

import oqs


# Turn 1341 modeled reference-input weights, in WU. These are pricing inputs.
SCHEMES = (
    ('ML-DSA-44', 2658, ('ML-DSA-44',)),
    ('Falcon-padded-512', 904, ('Falcon-padded-512',)),
    ('MAYO-2', 475, ('MAYO-2',)),
    ('SLH-DSA-SHA2-128s', 8094, ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')),
)
KEYS = 8
SLH = 3
CONTROL_CHECKS = 496
ORDER_SEED = 1349


class Fixture(ct.Structure):
    _fields_ = [('ctx', ct.c_void_p), ('msg', ct.c_char_p), ('msg_len', ct.c_size_t),
                ('sig', ct.c_char_p), ('sig_len', ct.c_size_t), ('pk', ct.c_char_p)]


NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*Verify)(const OQS_SIG *, const uint8_t *, size_t,
                      const uint8_t *, size_t, const uint8_t *);
typedef struct {
    const OQS_SIG *ctx;
    const uint8_t *msg;
    size_t msg_len;
    const uint8_t *sig;
    size_t sig_len;
    const uint8_t *pk;
} Fixture;

const char *provider(Verify verify) {
    Dl_info info;
    return dladdr((void *)verify, &info) ? info.dli_fname : NULL;
}

size_t fixture_size(void) { return sizeof(Fixture); }

int measure(Verify verify, const Fixture *fixtures, size_t fixture_count,
            const uint8_t *order, size_t count, int64_t *elapsed) {
    struct timespec start, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -1;
    for (size_t i = 0; i < count; ++i) {
        if (order[i] >= fixture_count) return -2;
        const Fixture *f = &fixtures[order[i]];
        if (verify(f->ctx, f->msg, f->msg_len, f->sig, f->sig_len, f->pk))
            return (int)i + 1;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -1;
    *elapsed = ((int64_t)end.tv_sec - start.tv_sec) * 1000000000LL
               + end.tv_nsec - start.tv_nsec;
    return 0;
}
'''


def open_verifier():
    # Prefer the handle already used by liboqs-python. The explicit path is the
    # installed RunPod DSO identified at Turn 1347. No /proc mapping is needed.
    binding = importlib.import_module('oqs.oqs')
    handles = [v for v in vars(binding).values() if isinstance(v, ct.CDLL)]
    accessor = getattr(binding, 'native', None)
    if callable(accessor) and not isinstance(accessor, ct.CDLL):
        try:
            handles.insert(0, accessor())
        except (TypeError, OSError, AttributeError):
            pass
    for handle in handles:
        if isinstance(handle, ct.CDLL) and hasattr(handle, 'OQS_SIG_verify'):
            # Fresh ctypes function descriptors preserve the binding's argtypes.
            return ct.CDLL(None, handle=handle._handle), 'binding handle'
    names = ('/usr/local/lib/liboqs.so.0.18.0-dev', '/usr/local/lib/liboqs.so',
             ctypes_name(), 'liboqs.so')
    errors = []
    for name in filter(None, names):
        try:
            lib = ct.CDLL(name)
            getattr(lib, 'OQS_SIG_verify')
            return lib, name
        except (OSError, AttributeError) as exc:
            errors.append(str(exc))
    raise RuntimeError(f'Could not load native OQS verifier: {errors}')


def ctypes_name():
    return ct.util.find_library('oqs')


def configure(lib, native):
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_SIG_verify.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t,
                                   ct.c_char_p, ct.c_size_t, ct.c_char_p]
    lib.OQS_SIG_verify.restype = ct.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    native.provider.argtypes = [ct.c_void_p]
    native.provider.restype = ct.c_char_p
    native.fixture_size.argtypes = []
    native.fixture_size.restype = ct.c_size_t
    if native.fixture_size() != ct.sizeof(Fixture):
        raise RuntimeError('Python and C fixture layouts differ')
    native.measure.argtypes = [ct.c_void_p, ct.POINTER(Fixture), ct.c_size_t,
                               ct.POINTER(ct.c_uint8), ct.c_size_t, ct.POINTER(ct.c_int64)]
    native.measure.restype = ct.c_int


def make_fixtures(lib, cleanup):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    fixtures = (Fixture * (len(SCHEMES) * KEYS))()
    manifest = {}
    for alg, (label, weight, aliases) in enumerate(SCHEMES):
        name = next((s for s in aliases if s in enabled), None)
        if name is None:
            raise RuntimeError(f'Missing {label}; accepted identifiers {aliases}')
        ctx = lib.OQS_SIG_new(name.encode())
        if not ctx:
            raise RuntimeError(f'Native verifier did not enable {name}')
        cleanup.callback(lib.OQS_SIG_free, ctx)
        keys = set()
        digest = hashlib.sha256()
        lengths = []
        for slot in range(KEYS):
            msg = hashlib.sha256(f'Sitoshi/R622/order/{label}/{slot}'.encode()).digest()
            with oqs.Signature(name) as signer:
                pk = bytes(signer.generate_keypair())
                sig = bytes(signer.sign(msg))
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            if lib.OQS_SIG_verify(ctx, msg, len(msg), sig, len(sig), pk) != 0:
                raise RuntimeError(f'Valid signature rejected: {name}/{slot}')
            if lib.OQS_SIG_verify(ctx, changed, len(changed), sig, len(sig), pk) == 0:
                raise RuntimeError(f'Changed digest accepted: {name}/{slot}')
            if pk in keys:
                raise RuntimeError(f'Duplicate funding key: {name}/{slot}')
            keys.add(pk)
            fixtures[alg * KEYS + slot] = Fixture(ctx, msg, len(msg), sig, len(sig), pk)
            for field in (pk, msg, sig):
                digest.update(len(field).to_bytes(4, 'big'))
                digest.update(field)
            lengths.append([len(pk), len(sig)])
        manifest[label] = dict(identifier=name, modeled_reference_wu=weight,
                               key_and_signature_lengths_B=lengths,
                               fixture_sha256=digest.hexdigest())
    return fixtures, manifest


def to_buffer(ids):
    return (ct.c_uint8 * len(ids))(*ids)


def schedules():
    per_scheme = 4_000_000 // sum(weight for _, weight, _ in SCHEMES)
    grouped = [a for a in range(len(SCHEMES)) for _ in range(per_scheme)]
    rotating = list(range(len(SCHEMES))) * per_scheme
    shuffled = grouped.copy()
    random.Random(ORDER_SEED).shuffle(shuffled)
    orders = {}
    reference = None
    for name, labels in [('grouped', grouped), ('round_robin', rotating), ('shuffled', shuffled)]:
        seen = Counter()
        ids = []
        for a in labels:
            ids.append(a * KEYS + seen[a] % KEYS)
            seen[a] += 1
        by_scheme = [[i for i in ids if i // KEYS == a] for a in range(len(SCHEMES))]
        if reference is None:
            reference = by_scheme
        if by_scheme != reference or any(len(row) != per_scheme for row in by_scheme):
            raise RuntimeError(f'Fixture sequence mismatch in {name}')
        orders[name] = to_buffer(ids)
    return orders, per_scheme


def run():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
        src, so = Path(tmp) / 'timing.c', Path(tmp) / 'timing.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(src), '-o', str(so), '-ldl', '-lrt'], check=True)
        native = ct.CDLL(str(so))
        lib, lookup = open_verifier()
        configure(lib, native)
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        provider = native.provider(verify)
        path = Path(os.fsdecode(provider)).resolve() if provider else None
        lib_hash = hashlib.sha256(path.read_bytes()).hexdigest() if path and path.is_file() else None
        fixtures, manifest = make_fixtures(lib, cleanup)
        orders, count = schedules()
        control = to_buffer([SLH * KEYS + i % KEYS for i in range(CONTROL_CHECKS)])

        def timed(order):
            elapsed = ct.c_int64()
            rc = native.measure(verify, fixtures, len(fixtures), order, len(order), ct.byref(elapsed))
            if rc or elapsed.value <= 0:
                raise RuntimeError(f'Native verification loop failed: rc={rc}, cpu_ns={elapsed.value}')
            return elapsed.value

        for order in orders.values():
            timed(order)
        timed(control)
        panels = list(itertools.permutations(orders))
        random.Random(ORDER_SEED + 1).shuffle(panels)
        samples = []
        paired = []
        for panel, sequence in enumerate(panels):
            durations = {}
            for name in sequence:
                before = timed(control)
                mixed = timed(orders[name])
                after = timed(control)
                durations[name] = mixed
                samples.append(dict(panel=panel, order=name, mixed_ns=mixed,
                                    slh_before_ns=before, slh_after_ns=after,
                                    ratio_to_midpoint=2 * mixed / (before + after),
                                    above_1p2_both=5 * mixed > 6 * max(before, after),
                                    above_1p2_either=5 * mixed > 6 * min(before, after)))
            paired.append({name: ns / durations['grouped'] for name, ns in durations.items()})
        print(json.dumps(dict(status='PASS', arch=platform.machine(), cpu=core,
              liboqs_version=lib.OQS_version().decode(), verifier_lookup=lookup,
              verifier_path=str(path) if path else None, verifier_sha256=lib_hash,
              fixtures=manifest, checks_per_scheme=count, slh_control_checks=CONTROL_CHECKS,
              modeled_reference_subtotal_wu=count * sum(s[1] for s in SCHEMES),
              order_sha256={k: hashlib.sha256(bytes(v)).hexdigest() for k, v in orders.items()},
              raw_thread_cpu_ns=samples, within_panel_ratios_to_grouped=paired,
              median_paired_ratio_to_grouped={k: statistics.median(p[k] for p in paired) for k in orders},
              bracket_exceedances={k: sum(r['above_1p2_both'] for r in samples if r['order'] == k) for k in orders},
              scope='Warm valid-signature loop with repeated fixtures. Subtotal uses Turn 1341 reference prices. Transaction framing, first disclosures, script evaluation and full-node IBD are outside this timing. PASS records successful measurement; budget crossings are reported separately.'), sort_keys=True))


if __name__ == '__main__':
    run()
