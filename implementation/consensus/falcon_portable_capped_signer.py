"""Compare portable and dispatched Falcon signing on identical keys and digests.

Run on Linux from the council checkout. The parent passes disposable keys to fresh
workers on stdin. Only public fingerprints, measurements and build metadata are saved.
"""
import ctypes as C
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import signal
import statistics
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon_portable_capped_signer.json'
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
BACKENDS = {'falcon_dispatch': FALCON, 'falcon_clean': FALCON, 'mldsa_dispatch': ML}
EXPECTED = {FALCON: (897, 1281, 666), ML: (1312, 2560, 2420)}
CAPS = (48, 64, 256)
KEYS = 4
ROUNDS = 6
PREFIX = 'PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_'
VOID = C.c_void_p
SIZE = C.c_size_t
U64 = C.c_uint64


NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stddef.h>
#include <time.h>
#include <unistd.h>

typedef int (*clean_sign)(uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
struct call {
    const OQS_SIG *scheme;
    clean_sign clean;
    const uint8_t *sk, *msg;
    uint8_t *sig;
    size_t cap, siglen, stack, guard;
    uint64_t ns;
    int result;
};

void shape(const OQS_SIG *scheme, size_t *out) {
    out[0] = scheme->length_public_key;
    out[1] = scheme->length_secret_key;
    out[2] = scheme->length_signature;
}

static void *sign_on_thread(void *arg) {
    struct call *c = arg;
    pthread_attr_t attr;
    void *base = NULL;
    char marker;
    struct timespec a, b;
    if (pthread_getattr_np(pthread_self(), &attr)) return NULL;
    int err = pthread_attr_getstack(&attr, &base, &c->stack);
    if (!err) err = pthread_attr_getguardsize(&attr, &c->guard);
    pthread_attr_destroy(&attr);
    uintptr_t pos = (uintptr_t)&marker, start = (uintptr_t)base;
    if (err || pos < start || pos - start >= c->stack || c->stack > c->cap || !c->guard) return NULL;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a)) return NULL;
    int sign_rc = c->clean ? c->clean(c->sig, &c->siglen, c->msg, 32, c->sk)
                           : OQS_SIG_sign(c->scheme, c->sig, &c->siglen, c->msg, 32, c->sk);
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b) || sign_rc) return NULL;
    int64_t delta = (int64_t)(b.tv_sec - a.tv_sec) * 1000000000LL + b.tv_nsec - a.tv_nsec;
    if (delta <= 0) return NULL;
    c->ns = (uint64_t)delta;
    c->result = 0;
    return NULL;
}

int capped_sign(const OQS_SIG *scheme, clean_sign clean, const uint8_t *sk,
                const uint8_t *msg, size_t cap, uint8_t *sig, uint64_t *out) {
    pthread_t thread;
    pthread_attr_t attr;
    struct call c = {.scheme=scheme, .clean=clean, .sk=sk, .msg=msg, .sig=sig, .cap=cap, .result=-1};
    int rc = pthread_attr_init(&attr);
    if (rc) return rc;
    rc = pthread_attr_setstacksize(&attr, cap);
    if (!rc) rc = pthread_attr_setguardsize(&attr, (size_t)sysconf(_SC_PAGESIZE));
    if (!rc) rc = pthread_create(&thread, &attr, sign_on_thread, &c);
    pthread_attr_destroy(&attr);
    if (rc) return rc;
    rc = pthread_join(thread, NULL);
    if (rc || c.result) return rc ? rc : c.result;
    out[0] = c.siglen; out[1] = c.ns; out[2] = c.stack; out[3] = c.guard;
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = list(args)
    return fn


def open_library():
    candidates = [ctypes.util.find_library('oqs'), '/usr/local/lib/liboqs.so.0.18.0-dev', 'liboqs.so']
    for name in filter(None, candidates):
        try:
            lib = C.CDLL(name)
            break
        except OSError:
            continue
    else:
        raise RuntimeError('Could not load the installed liboqs')
    class Info(C.Structure):
        _fields_ = [('path', C.c_char_p), ('base', VOID), ('symbol', C.c_char_p), ('address', VOID)]
    dl = C.CDLL(ctypes.util.find_library('dl') or None)
    info = Info()
    lookup = bind(dl, 'dladdr', C.c_int, VOID, C.POINTER(Info))
    require(lookup(C.cast(lib.OQS_SIG_sign, VOID), C.byref(info)) and info.path, 'dladdr failed')
    return lib, Path(os.fsdecode(info.path)).resolve(strict=True), info.base


def clean_offsets(lib, path, base):
    names = [PREFIX + 'signature', PREFIX + 'verify']
    try:
        return {name: C.cast(getattr(lib, name), VOID).value - base for name in names}
    except AttributeError:
        pass
    # liboqs can keep the bundled PQClean functions local. Resolve only exact ELF
    # function definitions and check the load bias against the public signing API.
    table = subprocess.check_output(['readelf', '--wide', '--syms', str(path)], text=True)
    wanted = set(names + ['OQS_SIG_sign'])
    offsets = {s: set() for s in wanted}
    for line in table.splitlines():
        row = line.split()
        if len(row) >= 8 and row[3] == 'FUNC' and row[6] != 'UND':
            symbol = row[7].split('@')[0]
            if symbol in offsets:
                offsets[symbol].add(int(row[1], 16))
    require(all(len(vals) == 1 for vals in offsets.values()),
            'Need an unstripped liboqs or exported padded Falcon CLEAN functions from this exact build')
    resolved = {name: next(iter(values)) for name, values in offsets.items()}
    require(base + resolved['OQS_SIG_sign'] == C.cast(lib.OQS_SIG_sign, VOID).value, 'ELF address mismatch')
    return {name: resolved[name] for name in names}


def api(lib, helper):
    bind(lib, 'OQS_init', None)()
    bind(lib, 'OQS_SIG_new', VOID, C.c_char_p)
    bind(lib, 'OQS_SIG_free', None, VOID)
    bind(lib, 'OQS_SIG_keypair', C.c_int, VOID, VOID, VOID)
    bind(lib, 'OQS_SIG_verify', C.c_int, VOID, VOID, SIZE, VOID, SIZE, VOID)
    bind(helper, 'shape', None, VOID, C.POINTER(SIZE))
    bind(helper, 'capped_sign', C.c_int, VOID, VOID, VOID, VOID, SIZE, VOID, C.POINTER(U64))


def scheme(lib, helper, name):
    obj = lib.OQS_SIG_new(name.encode())
    require(obj, f'Unavailable mechanism {name}')
    sizes = (SIZE * 3)()
    helper.shape(obj, sizes)
    require(tuple(sizes) == EXPECTED[name], f'Unexpected header/runtime lengths for {name}: {tuple(sizes)}')
    return obj


def make_keys(lib, helper, name):
    obj = scheme(lib, helper, name)
    pk_size, sk_size, _ = EXPECTED[name]
    try:
        fixtures = []
        for _ in range(KEYS):
            pk, sk = C.create_string_buffer(pk_size), C.create_string_buffer(sk_size)
            require(lib.OQS_SIG_keypair(obj, pk, sk) == 0, 'Key generation failed')
            fixtures.append((pk.raw.hex(), sk.raw.hex()))
        require(len({pk for pk, _ in fixtures}) == KEYS, 'Duplicate public key')
        return fixtures
    finally:
        lib.OQS_SIG_free(obj)


def worker(helper_path, backend, cap):
    import resource
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    payload = json.load(sys.stdin)
    lib, path, base = open_library()
    require(str(path) == payload['library'] and hashlib.sha256(path.read_bytes()).hexdigest() == payload['sha256'], 'Worker library changed')
    helper = C.CDLL(helper_path)
    api(lib, helper)
    name = BACKENDS[backend]
    obj = scheme(lib, helper, name)
    # Rebase only within this process. Workers have independent address layouts.
    clean_sign = base + payload['offsets'][PREFIX + 'signature'] if backend == 'falcon_clean' else None
    clean_verify = None
    if name == FALCON:
        verifier_type = C.CFUNCTYPE(C.c_int, VOID, SIZE, VOID, SIZE, VOID)
        clean_verify = verifier_type(base + payload['offsets'][PREFIX + 'verify'])
    rows = []
    try:
        for key_index, (pk_hex, sk_hex) in enumerate(payload['keys']):
            pk, sk = bytes.fromhex(pk_hex), bytes.fromhex(sk_hex)
            for repeat in range(-1, ROUNDS):
                msg = hashlib.sha256(f'sitoshi/capped-sign/v1/{key_index}/{repeat}'.encode()).digest()
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                sig = C.create_string_buffer(EXPECTED[name][2])
                result = (U64 * 4)()
                rc = helper.capped_sign(obj, clean_sign, sk, msg, cap * 1024, sig, result)
                require(rc == 0, f'{backend} signing or pthread setup failed ({rc})')
                length, ns, stack, guard = result
                require(length == len(sig) and 0 < stack <= cap * 1024 and guard >= os.sysconf('SC_PAGE_SIZE'), 'Signature or stack dimension mismatch')
                require(lib.OQS_SIG_verify(obj, msg, 32, sig, length, pk) == 0, 'Default verifier rejected signature')
                require(lib.OQS_SIG_verify(obj, changed, 32, sig, length, pk) != 0, 'Default verifier accepted changed digest')
                if clean_verify is not None:
                    require(clean_verify(sig, length, msg, 32, pk) == 0, 'Portable verifier rejected signature')
                    require(clean_verify(sig, length, changed, 32, pk) != 0, 'Portable verifier accepted changed digest')
                if repeat >= 0:
                    rows.append({'key_sha256': hashlib.sha256(pk).hexdigest(), 'digest': msg.hex(), 'signature_B': length,
                                 'thread_cpu_ns': ns, 'reported_stack_B': stack, 'reported_guard_B': guard})
    finally:
        lib.OQS_SIG_free(obj)
    print(json.dumps(rows))


def run():
    allowed = os.sched_getaffinity(0)
    core = min(allowed)
    os.sched_setaffinity(0, {core})
    lib, path, base = open_library()
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    offsets = clean_offsets(lib, path, base)
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        source, binary = tmp / 'cap.c', tmp / 'cap.so'
        source.write_text(NATIVE, encoding='utf-8')
        compiler = shlex.split(os.environ.get('CC') or 'cc')
        subprocess.run([*compiler, '-O2', '-std=c11', '-fPIC', '-shared', '-pthread', '-I' + str(path.parent.parent / 'include'),
                        str(source), str(path), '-Wl,-rpath,' + str(path.parent), '-o', str(binary)], check=True)
        helper = C.CDLL(str(binary))
        require(C.cast(helper.OQS_SIG_sign, VOID).value == C.cast(lib.OQS_SIG_sign, VOID).value, 'Helper linked another liboqs')
        api(lib, helper)
        fixtures = {name: make_keys(lib, helper, name) for name in EXPECTED}
        cells = [(backend, cap) for backend in BACKENDS for cap in CAPS]
        random.Random(1359).shuffle(cells)
        results = []
        for backend, cap in cells:
            keys = fixtures[BACKENDS[backend]]
            payload = json.dumps({'keys': keys, 'library': str(path), 'sha256': digest, 'offsets': offsets})
            cmd = [sys.executable, str(Path(__file__).resolve()), '--worker', str(binary), backend, str(cap)]
            def attempt():
                return subprocess.run(cmd, input=payload, text=True, capture_output=True, timeout=90)
            proc = attempt()
            cell = {'backend': backend, 'requested_stack_KiB': cap}
            if proc.returncode in (-signal.SIGSEGV, -signal.SIGBUS) and cap < max(CAPS):
                retry = attempt()
                require(retry.returncode == proc.returncode, f'Inconsistent worker fault at {backend}/{cap}')
                cell.update(outcome='worker_fault', signal=-proc.returncode, attempts=2)
            else:
                require(proc.returncode == 0, f'{backend}/{cap} exited {proc.returncode}: {proc.stderr[-1200:]}')
                rows = json.loads(proc.stdout)
                expected_pairs = {(hashlib.sha256(bytes.fromhex(pk)).hexdigest(), hashlib.sha256(f'sitoshi/capped-sign/v1/{i}/{j}'.encode()).hexdigest())
                                  for i, (pk, _) in enumerate(keys) for j in range(ROUNDS)}
                require(len(rows) == len(expected_pairs) and {(r['key_sha256'], r['digest']) for r in rows} == expected_pairs, 'Incomplete timed panel')
                cell.update(outcome='verified', median_sign_thread_cpu_ns=statistics.median(r['thread_cpu_ns'] for r in rows), samples=rows)
            results.append(cell)
    report = {'schema_version': 1, 'experiment': 'falcon_portable_capped_signer', 'status': 'PASS',
              'machine': platform.machine(), 'kernel': platform.release(), 'pinned_cpu': core, 'library': str(path),
              'liboqs_version': bind(lib, 'OQS_version', C.c_char_p)().decode(), 'library_sha256': digest,
              'portable_symbols': sorted(offsets), 'rounds_per_key': ROUNDS, 'keys_per_scheme': KEYS,
              'warmup_signatures_per_key_per_cell': 1, 'cells_in_execution_order': results,
              'scope': 'Each signature gets a fresh guarded pthread. CPU timing covers the native signing call on a synthetic digest. Caller buffers and heap are outside the thread stack. A repeated worker signal identifies a fault at that setting; its cause is unresolved. Portable refers to the named PQClean backend. Instruction-level arithmetic, firmware RAM and leakage require separate evidence.'}
    encoded = json.dumps(report, indent=2, allow_nan=False) + '\n'
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, encoding='utf-8', delete=False) as stream:
        stage = Path(stream.name)
        try:
            stream.write(encoded)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            stage.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(stage.read_text(encoding='utf-8')) == report, 'Dataset round trip failed')
        os.replace(stage, DATA)
    finally:
        stage.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'library_sha256': digest,
                      'cells': [{k: v for k, v in cell.items() if k != 'samples'} for cell in results]}))


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--worker':
        worker(sys.argv[2], sys.argv[3], int(sys.argv[4]))
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit('Run without arguments to generate the verified benchmark dataset')
