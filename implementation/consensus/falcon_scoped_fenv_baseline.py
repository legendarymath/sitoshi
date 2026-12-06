"""Measure the thread CPU cost of a scoped floating-point environment for Falcon."""
import argparse
import ctypes as ct
import hashlib
import importlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


ALGORITHM = 'Falcon-padded-512'
MODES = ('nearest', 'downward', 'upward', 'toward_zero')
BATCH = 32
PAIRS = 8
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <stdint.h>
#include <stddef.h>
#include <time.h>

/* The opaque context and the function address come from the same liboqs handle. */
struct OQS_SIG;
typedef int (*verify_fn)(const struct OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

static int thread_ns(uint64_t *out) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) != 0) return -1;
    *out = (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
    return 0;
}

static int guarded_verify(verify_fn verify, const struct OQS_SIG *ctx,
                          const uint8_t *pk, const uint8_t *msg, size_t mlen,
                          const uint8_t *sig, size_t slen, int *accepted) {
    fenv_t caller;
    if (fegetenv(&caller) != 0) return -1;
    int rc = fesetenv(FE_DFL_ENV);
    if (rc == 0) *accepted = verify(ctx, msg, mlen, sig, slen, pk) == 0;
    if (fesetenv(&caller) != 0) return -1;
    return rc;
}

int measure(verify_fn verify, const struct OQS_SIG *ctx, const uint8_t *pk,
            const uint8_t *msg, size_t mlen, const uint8_t *sig, size_t slen,
            int mode, int pending, int guarded, int calls,
            uint64_t *elapsed, int *accepted, int *preserved) {
    static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    fenv_t host;
    uint64_t start, end;
    int rc = -1;
    if (mode < 0 || mode >= 4 || calls < 1 || fegetenv(&host) != 0) return -1;
    if (fesetenv(FE_DFL_ENV) != 0 || fesetround(modes[mode]) != 0) goto finish;
    if (feclearexcept(FE_ALL_EXCEPT) != 0) goto finish;
    if (pending && feraiseexcept(FE_DIVBYZERO) != 0) goto finish;
    const int flags = fetestexcept(FE_ALL_EXCEPT);
    if (fegetround() != modes[mode] || flags != (pending ? FE_DIVBYZERO : 0)) goto finish;
    *accepted = 0;
    if (thread_ns(&start) != 0) goto finish;
    for (int i = 0; i < calls; ++i) {
        int valid;
        if (guarded) {
            if (guarded_verify(verify, ctx, pk, msg, mlen, sig, slen, &valid) != 0) goto finish;
        } else {
            valid = verify(ctx, msg, mlen, sig, slen, pk) == 0;
        }
        *accepted += valid;
    }
    if (thread_ns(&end) != 0 || end <= start) goto finish;
    *elapsed = end - start;
    *preserved = fegetround() == modes[mode] && fetestexcept(FE_ALL_EXCEPT) == flags;
    rc = 0;
finish:
    if (fesetenv(&host) != 0) return -2;
    return rc;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding_library():
    binding = importlib.import_module('oqs.oqs')
    handles = [obj for obj in vars(binding).values() if isinstance(obj, ct.CDLL)]
    getter = getattr(binding, 'native', None)
    if callable(getter):
        handles.append(getter())
    by_address = {}
    for handle in handles:
        if isinstance(handle, ct.CDLL) and hasattr(handle, 'OQS_SIG_verify'):
            address = ct.cast(handle.OQS_SIG_verify, ct.c_void_p).value
            by_address[address] = handle
    require(len(by_address) == 1, f'Expected one loaded OQS_SIG_verify function, found {len(by_address)}')
    # Use a private ctypes view so these signatures do not modify the Python binding.
    lib = ct.CDLL(None, handle=next(iter(by_address.values()))._handle)
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return lib


def make_fixtures():
    fixtures = []
    for index in range(4):
        message = hashlib.sha256(f'Sitoshi Falcon verification fixture {index}'.encode()).digest()
        with oqs.Signature(ALGORITHM) as signer:
            public_key = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(message))
        require((len(public_key), len(signature)) == (897, 666), 'Unexpected Falcon encoding')
        with oqs.Signature(ALGORITHM) as verifier:
            require(verifier.verify(message, signature, public_key), 'Fixture verification failed')
        fixtures.append((public_key, message, signature))
    require(len({row[0] for row in fixtures}) == len(fixtures), 'Repeated fixture key')
    return fixtures


def build_timer(directory):
    source = directory / 'timer.c'
    shared = directory / 'timer.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c11', '-O2', '-fno-fast-math', '-frounding-math', '-fPIC', '-shared']
    subprocess.run(['cc', *flags, str(source), '-o', str(shared), '-lm'], check=True)
    shim = ct.CDLL(str(shared))
    shim.measure.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p,
                             ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int,
                             ct.c_int, ct.c_int, ct.POINTER(ct.c_uint64),
                             ct.POINTER(ct.c_int), ct.POINTER(ct.c_int)]
    shim.measure.restype = ct.c_int
    return shim, flags


def sample(shim, verify, context, fixture, mode, pending, guarded, count):
    public_key, message, signature = fixture
    elapsed, accepted, preserved = ct.c_uint64(), ct.c_int(), ct.c_int()
    rc = shim.measure(verify, context, public_key, message, len(message), signature,
                      len(signature), mode, pending, guarded, count, ct.byref(elapsed),
                      ct.byref(accepted), ct.byref(preserved))
    require(rc == 0 and elapsed.value > 0, f'Native clock or fenv failure, rc={rc}')
    if guarded:
        require(preserved.value == 1, 'Guard changed caller rounding mode or exception flags')
    return {'thread_cpu_ns': elapsed.value, 'accepted': accepted.value,
            'caller_mode_and_flags_preserved': bool(preserved.value)}


def run_panel(shim, verify, context, fixtures, mode):
    controls = []
    for index, (public_key, message, signature) in enumerate(fixtures):
        changed = bytes([message[0] ^ 1]) + message[1:]
        for pending in (False, True):
            for guarded in (False, True):
                args = (mode, pending, guarded, 1)
                good = sample(shim, verify, context, fixtures[index], *args)
                bad = sample(shim, verify, context, (public_key, changed, signature), *args)
                require(bad['accepted'] == 0, 'Changed payment accepted')
                if guarded or mode == 0:
                    require(good['accepted'] == 1, 'Valid payment rejected by reference or guard')
                controls.append({'fixture': index, 'pending_divzero': pending, 'guarded': guarded,
                                 'valid_accepted': good['accepted'], 'changed_accepted': bad['accepted'],
                                 'valid_env_preserved': good['caller_mode_and_flags_preserved'],
                                 'changed_env_preserved': bad['caller_mode_and_flags_preserved']})
    pairs = []
    deltas = []
    for repeat in range(PAIRS):
        index = repeat % len(fixtures)
        pending = repeat >= len(fixtures)
        guard_first = bool((index + int(pending) + mode) % 2)
        pair = {'fixture': index, 'pending_divzero': pending, 'guard_first': guard_first}
        for guarded in (guard_first, not guard_first):
            result = sample(shim, verify, context, fixtures[index], mode, pending, guarded, BATCH)
            if guarded or mode == 0:
                require(result['accepted'] == BATCH, 'Timed batch rejected a valid payment')
            pair['guarded' if guarded else 'stock'] = result
        if pair['stock']['accepted'] == BATCH:
            deltas.append((pair['guarded']['thread_cpu_ns'] - pair['stock']['thread_cpu_ns']) / BATCH)
        pairs.append(pair)
    return {'caller_mode': MODES[mode], 'controls': controls, 'pairs': pairs,
            'pairs_accepting_all_in_both_arms': len(deltas),
            'paired_median_guard_minus_stock_ns_per_verify':
                statistics.median(deltas) if len(deltas) == PAIRS else None}


def experiment():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'CPU affinity did not take effect')
    fixtures = make_fixtures()
    lib = binding_library()
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    context = lib.OQS_SIG_new(ALGORITHM.encode())
    require(context, 'liboqs could not create a Falcon verification context')
    try:
        with tempfile.TemporaryDirectory() as tmp:
            shim, flags = build_timer(Path(tmp))
            panels = [run_panel(shim, verify, context, fixtures, mode) for mode in range(len(MODES))]
    finally:
        lib.OQS_SIG_free(context)
    return {'status': 'PASS', 'algorithm': ALGORITHM, 'liboqs': lib.OQS_version().decode(),
            'architecture': platform.machine(), 'kernel': platform.release(), 'logical_cpu': core,
            'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'shim_compiler_flags': flags, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'clock': 'CLOCK_THREAD_CPUTIME_ID', 'calls_per_timed_batch': BATCH,
            'scope': 'Hot repeated stock verification on one host. Each timed pair uses one key, message and signature. The guard installs FE_DFL_ENV for each call. No FE-1 insertion, wallet recovery or block timing is included.',
            'fixtures': [{'public_key_hex': pk.hex(), 'message_hex': msg.hex(), 'signature_hex': sig.hex()}
                         for pk, msg, sig in fixtures], 'panels': panels}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    path = parser.parse_args().output
    result = experiment()
    payload = json.dumps(result, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as stream:
        staged = Path(stream.name)
        try:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == result, 'Dataset round-trip failed')
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': str(path), 'liboqs': result['liboqs'],
                      'paired_median_guard_minus_stock_ns_per_verify': {
                          p['caller_mode']: p['paired_median_guard_minus_stock_ns_per_verify']
                          for p in result['panels']}}))


if __name__ == '__main__':
    main()
