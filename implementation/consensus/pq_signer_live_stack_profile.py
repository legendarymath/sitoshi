"""Run on Linux/glibc with liboqs-python and cc. Emit only fully verified panels."""
import argparse
import ctypes as C
import hashlib
import importlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile


PROBE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*sign_fn)(const OQS_SIG *, unsigned char *, size_t *, const unsigned char *, size_t, const unsigned char *);
struct operation {
    sign_fn sign;
    const OQS_SIG *scheme;
    unsigned char *signature;
    size_t written;
    const unsigned char *message;
    size_t message_len;
    const unsigned char *secret;
};
static int do_sign(struct operation *op) {
    return op->sign(op->scheme, op->signature, &op->written, op->message, op->message_len, op->secret);
}
const char *symbol_file(void *address) {
    Dl_info info;
    return dladdr(address, &info) ? info.dli_fname : NULL;
}
struct sample {
    struct operation *op;
    unsigned char *bottom;
    size_t size, used;
    unsigned char marker;
    int control, rc;
};
__attribute__((noinline)) static void known_frame(void) {
    volatile unsigned char data[65536];
    for (size_t i = 0; i < sizeof(data); ++i) data[i] = 0x39;
}
static void *on_stack(void *arg) {
    struct sample *s = arg;
    volatile unsigned char local = 0;
    uintptr_t sp = (uintptr_t)&local, lo = (uintptr_t)s->bottom;
    if (sp < lo || sp - lo >= s->size) { s->rc = EFAULT; return NULL; }
    if (s->control == 1) known_frame();
    if (s->control == 2) s->rc = do_sign(s->op);
    /* Read while the custom stack is live. pthread teardown may discard pages. */
    const volatile unsigned char *p = s->bottom;
    size_t untouched = 0;
    while (untouched < s->size && p[untouched] == s->marker) ++untouched;
    s->used = s->size - untouched;
    return NULL;
}
int stack_sample(struct operation *op, int control, unsigned char marker, size_t *used) {
    const size_t size = 8u << 20;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || size % (size_t)page) return EINVAL;
    size_t total = size + 2 * (size_t)page;
    unsigned char *mapping = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return errno;
    unsigned char *bottom = mapping + page;
    int rc = mprotect(bottom, size, PROT_READ | PROT_WRITE) ? errno : 0;
    if (!rc) {
        memset(bottom, marker, size);
        struct sample s = {op, bottom, size, 0, marker, control, 0};
        pthread_attr_t attr;
        rc = pthread_attr_init(&attr);
        if (!rc) {
            rc = pthread_attr_setstack(&attr, bottom, size);
            pthread_t thread;
            if (!rc) rc = pthread_create(&thread, &attr, on_stack, &s);
            pthread_attr_destroy(&attr);
            if (!rc) {
                if (pthread_join(thread, NULL)) abort();
                rc = s.rc;
                *used = s.used;
            }
        }
    }
    munmap(mapping, total);
    return rc;
}
int timed_sign(struct operation *op, uint64_t *elapsed) {
    struct timespec a, b;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a)) return errno;
    int rc = do_sign(op);
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b)) return errno;
    int64_t ns = (int64_t)(b.tv_sec-a.tv_sec)*1000000000 + b.tv_nsec-a.tv_nsec;
    if (ns <= 0) return ERANGE;
    *elapsed = (uint64_t)ns;
    return rc;
}
int heap_sample(struct operation *op, size_t *peak) {
    void (*begin)(void) = (void (*)(void))dlsym(RTLD_DEFAULT, "sitoshi_heap_begin");
    int (*end)(size_t *) = (int (*)(size_t *))dlsym(RTLD_DEFAULT, "sitoshi_heap_end");
    if (!begin || !end) return ENOENT;
    begin();
    int rc = 0;
    if (op) rc = do_sign(op);
    else {
        void *a = malloc(2048), *b = calloc(1, 4096);
        if (!a || !b) rc = ENOMEM;
        free(b); free(a);
    }
    int meter_rc = end(peak);
    return rc ? rc : meter_rc;
}
'''

HEAP = r'''
#include <errno.h>
#include <stddef.h>
#include <string.h>
extern void *__libc_malloc(size_t), *__libc_calloc(size_t,size_t), *__libc_realloc(void *,size_t);
extern void __libc_free(void *);
struct entry { void *ptr; size_t bytes; };
static _Thread_local struct entry entries[1024];
static _Thread_local size_t count, live, peak;
static _Thread_local int active, overflow;
void sitoshi_heap_begin(void) { count = live = peak = 0; overflow = 0; active = 1; }
int sitoshi_heap_end(size_t *result) { active = 0; *result = peak; return overflow ? EOVERFLOW : 0; }
static void add(void *ptr, size_t n) {
    if (!ptr || !active) return;
    if (count == sizeof(entries)/sizeof(entries[0])) { overflow = 1; return; }
    entries[count++] = (struct entry){ptr,n};
    live += n;
    if (live > peak) peak = live;
}
static void forget(void *ptr) {
    if (!active || !ptr) return;
    for (size_t i=0; i<count; ++i) if (entries[i].ptr == ptr) {
        live -= entries[i].bytes;
        entries[i] = entries[--count];
        return;
    }
}
void *malloc(size_t n) { void *p=__libc_malloc(n); if (active) add(p,n); return p; }
void *calloc(size_t n,size_t s) { void *p=__libc_calloc(n,s); if (active && p) add(p,n*s); return p; }
void free(void *p) { if (active) forget(p); __libc_free(p); }
void *realloc(void *p,size_t n) {
    void *q=__libc_realloc(p,n);
    if (active && (q || !n)) { forget(p); add(q,n); }
    return q;
}
'''

LABELS = {
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'MAYO-2': ('MAYO-2',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'),
}
MARKERS = (0xa5, 0x5a)
STACK_SIZE = 8 << 20
RESULT = 'SITOSHI_SIGNER_RESULT '


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Operation(C.Structure):
    _fields_ = [('sign', C.c_void_p), ('scheme', C.c_void_p), ('signature', C.c_void_p),
                ('written', C.c_size_t), ('message', C.c_void_p), ('message_len', C.c_size_t),
                ('secret', C.c_void_p)]


def prototype(fn, result, *args):
    fn.restype, fn.argtypes = result, list(args)
    return fn


def library(probe):
    binding = importlib.import_module('oqs.oqs')
    handles = [v for v in vars(binding).values() if isinstance(v, C.CDLL)]
    native = getattr(binding, 'native', None)
    if callable(native) and not isinstance(native, C.CDLL):
        try:
            handles.insert(0, native())
        except TypeError:
            pass
    try:
        handles.append(C.CDLL('/usr/local/lib/liboqs.so.0.18.0-dev', mode=os.RTLD_NOW | os.RTLD_NOLOAD))
    except OSError:
        pass
    paths = {}
    origin = prototype(probe.symbol_file, C.c_char_p, C.c_void_p)
    for handle in handles:
        if isinstance(handle, C.CDLL) and hasattr(handle, 'OQS_SIG_sign'):
            raw = origin(C.cast(handle.OQS_SIG_sign, C.c_void_p))
            if raw:
                paths[Path(os.fsdecode(raw)).resolve(strict=True)] = handle
    require(len(paths) == 1, f'Expected one signing implementation, resolved {list(paths)}')
    path, handle = next(iter(paths.items()))
    return handle, {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def checked(rc, action):
    require(rc == 0, f'{action} failed with native status {rc}')


def framed_item(n):
    prefix = 1 if n < 253 else 3 if n <= 65535 else 5 if n <= 0xffffffff else 9
    return n + prefix


def weight(pk, sig):
    # Substitute observed lengths in the Turn 58 controls, holding other fields fixed.
    delta = framed_item(sig) - framed_item(2420)
    return {'reference_WU': 2658 + delta,
            'disclosure_WU': 3973 + delta + framed_item(pk) - framed_item(1312)}


def get_probe(path):
    probe = C.CDLL(str(path))
    op = C.POINTER(Operation)
    size_out = C.POINTER(C.c_size_t)
    prototype(probe.stack_sample, C.c_int, op, C.c_int, C.c_ubyte, size_out)
    prototype(probe.heap_sample, C.c_int, op, size_out)
    prototype(probe.timed_sign, C.c_int, op, C.POINTER(C.c_uint64))
    return probe


def calibrate(probe, panel):
    if panel == 'heap':
        peak = C.c_size_t()
        checked(probe.heap_sample(None, C.byref(peak)), 'heap control')
        require(peak.value == 6144, f'Heap control observed {peak.value} B')
        return {'known_live_B': peak.value}
    rows = []
    for marker in MARKERS:
        idle, frame = C.c_size_t(), C.c_size_t()
        checked(probe.stack_sample(None, 0, marker, C.byref(idle)), 'idle stack')
        checked(probe.stack_sample(None, 1, marker, C.byref(frame)), 'known stack')
        delta = frame.value - idle.value
        require(0 < idle.value < frame.value < STACK_SIZE and 60*1024 <= delta <= 68*1024,
                f'Live stack calibration failed for {marker:#x}: idle={idle.value}, frame={frame.value}')
        rows.append({'marker': marker, 'idle_B': idle.value, 'frame_B': frame.value, 'increment_B': delta})
    return rows


def measure_key(oqs, probe, lib, fixture, panel):
    name = fixture['mechanism']
    public = bytes.fromhex(fixture['public'])
    secret = C.create_string_buffer(bytes.fromhex(fixture['secret']))
    identity = hashlib.sha256(public).hexdigest()
    operations = ['heap']*2 if panel == 'heap' else ['stack']*2 + ['cpu']*7
    create = prototype(lib.OQS_SIG_new, C.c_void_p, C.c_char_p)
    release = prototype(lib.OQS_SIG_free, None, C.c_void_p)
    scheme = create(name.encode())
    require(scheme, f'Failed to instantiate {name}')
    rows = []
    try:
        with oqs.Signature(name) as verifier:
            capacity = verifier.details['length_signature']
            for i, mode in enumerate(operations):
                domain = f'Sitoshi/signer-bench/v1/{panel}/{i}/'.encode()
                digest = hashlib.sha256(domain + public).digest()
                msg = C.create_string_buffer(digest)
                sig = C.create_string_buffer(capacity)
                op = Operation(C.cast(lib.OQS_SIG_sign, C.c_void_p), scheme, C.addressof(sig), 0,
                               C.addressof(msg), len(digest), C.addressof(secret))
                val = C.c_size_t()
                if mode == 'stack':
                    checked(probe.stack_sample(C.byref(op), 2, MARKERS[i], C.byref(val)), 'sign on live stack')
                    require(0 < val.value < STACK_SIZE, f'Saturated signing watermark: {val.value}')
                    measurement = {'stack_watermark_B': val.value, 'marker': MARKERS[i]}
                elif mode == 'heap':
                    checked(probe.heap_sample(C.byref(op), C.byref(val)), 'heap sample')
                    measurement = {'observed_heap_peak_B': val.value}
                else:
                    ns = C.c_uint64()
                    checked(probe.timed_sign(C.byref(op), C.byref(ns)), 'CPU sample')
                    measurement = {'sign_thread_cpu_ns': ns.value}
                require(0 < op.written <= capacity, f'Invalid signature length for {name}')
                wire = sig.raw[:op.written]
                require(verifier.verify(digest, wire, public), f'Funding key rejected {name} signature')
                changed = bytes([digest[0] ^ 1]) + digest[1:]
                require(not verifier.verify(changed, wire, public), f'Changed digest accepted by {name}')
                rows.append(dict(measurement, digest_hex=digest.hex(), signature_B=len(wire), **weight(len(public), len(wire))))
    finally:
        release(scheme)
    return {'key_sha256': identity, 'algorithm': fixture['algorithm'], 'mechanism': name,
            'public_key_B': len(public), 'rows': rows}


def worker(panel, path):
    import oqs
    payload = json.load(sys.stdin)
    os.sched_setaffinity(0, {payload['cpu']})
    probe = get_probe(path)
    calibration = calibrate(probe, panel)
    lib, info = library(probe)
    keys = [measure_key(oqs, probe, lib, fixture, panel) for fixture in payload['keys']]
    print(RESULT + json.dumps({'library': info, 'calibration': calibration, 'keys': keys}, separators=(',', ':')))


def compile_helper(directory, name, source):
    src, out = directory / (name + '.c'), directory / (name + '.so')
    src.write_text(source, encoding='utf-8')
    cmd = ['cc', '-std=gnu11', '-O2', '-shared', '-fPIC', '-fno-builtin', '-pthread']
    if name == 'heap':
        # The glibc interposer must access its counters without allocating dynamic TLS.
        cmd += ['-ftls-model=initial-exec']
    subprocess.run(cmd + [str(src), '-ldl', '-o', str(out)], check=True)
    return out


def make_keys():
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    fixtures = []
    for label, aliases in LABELS.items():
        name = next((a for a in aliases if a in enabled), None)
        require(name, f'Missing {label}. Checked {aliases}')
        for _ in range(4):
            with oqs.Signature(name) as signer:
                public = signer.generate_keypair()
                fixtures.append({'algorithm': label, 'mechanism': name, 'public': public.hex(),
                                 'secret': signer.export_secret_key().hex()})
    require(len({f['public'] for f in fixtures}) == len(fixtures), 'Repeated public key')
    return fixtures


def run_panel(panel, probe, heap, payload):
    env = os.environ.copy()
    if panel == 'heap':
        env['LD_PRELOAD'] = str(heap) + (' ' + env['LD_PRELOAD'] if env.get('LD_PRELOAD') else '')
    proc = subprocess.run([sys.executable, __file__, '--worker', panel, str(probe)], env=env,
                          input=json.dumps(payload), text=True, stdout=subprocess.PIPE, check=True)
    records = [s[len(RESULT):] for s in proc.stdout.splitlines() if s.startswith(RESULT)]
    require(len(records) == 1, f'{panel} returned {len(records)} result records')
    return json.loads(records[0])


def summarize(keys):
    summaries = {}
    for label in LABELS:
        selected = [key for key in keys if key['algorithm'] == label]
        require(len(selected) == 4, f'Incomplete key panel for {label}')
        rows = [r for key in selected for r in key['rows']]
        samples = {field: [r[field] for r in rows if field in r] for field in
                   ('stack_watermark_B', 'observed_heap_peak_B', 'sign_thread_cpu_ns')}
        require([len(v) for v in samples.values()] == [8, 8, 28], f'Incomplete samples for {label}')
        summaries[label] = {'stack_max_observed_B': max(samples['stack_watermark_B']),
                            'heap_max_observed_B': max(samples['observed_heap_peak_B']),
                            'median_sign_cpu_ns': statistics.median(samples['sign_thread_cpu_ns']),
                            'signature_B': sorted({r['signature_B'] for r in rows}),
                            'reference_WU': sorted({r['reference_WU'] for r in rows}),
                            'disclosure_WU': sorted({r['disclosure_WU'] for r in rows})}
    ml = summaries['ML-DSA-44']
    require(ml['signature_B'] == [2420] and ml['reference_WU'] == [2658] and ml['disclosure_WU'] == [3973],
            f'ML-DSA framing control failed: {ml}')
    return summaries


def run(output):
    core = min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        probe = compile_helper(directory, 'probe', PROBE)
        heap = compile_helper(directory, 'heap', HEAP)
        # Fail a broken measurement control before generating the signing keys.
        for panel in ('ordinary', 'heap'):
            run_panel(panel, probe, heap, {'cpu': core, 'keys': []})
        fixtures = make_keys()
        payload = {'cpu': core, 'keys': fixtures}
        ordinary = run_panel('ordinary', probe, heap, payload)
        counted = run_panel('heap', probe, heap, payload)
    require(ordinary['library'] == counted['library'], 'Signing binaries differed')
    keys = ordinary['keys']
    require(len(keys) == len(counted['keys']) == len(fixtures), 'Panel lengths differed')
    for left, right, original in zip(keys, counted['keys'], fixtures):
        identity = hashlib.sha256(bytes.fromhex(original['public'])).hexdigest()
        require(left['key_sha256'] == right['key_sha256'] == identity, 'Panel key mismatch')
        require(left['mechanism'] == right['mechanism'] == original['mechanism'], 'Panel mechanism mismatch')
        left['rows'].extend(right['rows'])
        require(len({r['digest_hex'] for r in left['rows']}) == 11, 'Repeated or missing signing digest')
    summary = summarize(keys)
    report = {'status': 'PASS', 'cpu_affinity': [core], 'machine': platform.machine(), 'kernel': platform.release(),
              'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'library': ordinary['library'], 'stack_controls': ordinary['calibration'], 'heap_control': counted['calibration'],
              'stack_capacity_B': STACK_SIZE, 'summary': summary, 'keys': keys,
              'mayo_475_WU_reproduced_by_length_substitution': summary['MAYO-2']['reference_WU'] == [475],
              'weight_method': 'Turn 58 reference/disclosure controls with CompactSize-framed signature and disclosed key length substitutions. Other fields held fixed. Full candidate transactions were not serialized.',
              'scope': 'Linux host observations. Stack includes pthread and probe frames and counts touched extent. Heap covers requested bytes seen through signing-thread malloc/calloc/realloc/free during the call. Separate samples exclude caller buffers and cannot be added into a simultaneous device RAM peak. CPU timing wraps only native signing on synthetic 32-byte digests. No firmware, leakage or worst-case bound.'}
    if output:
        path = Path(output)
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, encoding='utf-8', delete=False) as f:
            temporary = Path(f.name)
        try:
            temporary.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
            require(json.loads(temporary.read_text(encoding='utf-8')) == report, 'Dataset round-trip failed')
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)
    print(json.dumps({k: v for k, v in report.items() if k != 'keys'}, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--worker', nargs=2, metavar=('PANEL', 'PROBE'))
    parser.add_argument('--output')
    args = parser.parse_args()
    if args.worker:
        worker(*args.worker)
    else:
        run(args.output)
