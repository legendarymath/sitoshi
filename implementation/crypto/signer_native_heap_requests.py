"""Measure live requested bytes at four glibc allocation entry points during OQS_SIG_sign."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile


NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef int (*sign_fn)(const void *, unsigned char *, size_t *, const unsigned char *, size_t, const unsigned char *);

#ifdef CALIBRATION
/* A separately linked DSO exercises the same interposition boundary as a provider. */
int calibration(const void *ctx, unsigned char *sig, size_t *len, const unsigned char *msg, size_t n, const unsigned char *key) {
    void *a = malloc(32);
    void *b = calloc(3, 16);
    if (!a || !b) { free(a); free(b); return -1; }
    void *larger = realloc(a, 96);
    if (!larger) { free(a); free(b); return -1; }
    volatile size_t impossible = SIZE_MAX;
    void *unexpected = realloc(larger, impossible);
    if (unexpected) { free(unexpected); free(b); return -1; }
    free(b);
    free(larger);
    return 0;
}
#else
/* glibc-specific. Direct forwarding avoids allocating inside symbol resolution. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

struct observation {
    size_t peak, live, successful, failed, unmatched_releases, table_full;
};
struct slot { uintptr_t addr; size_t bytes; };
enum { CAPACITY = 512 };
static _Thread_local struct slot slots[CAPACITY];
static _Thread_local struct observation obs;
static _Thread_local int active;

static void acquired(void *p, size_t bytes) {
    if (!p) { ++obs.failed; return; }
    ++obs.successful;
    for (size_t i = 0; i < CAPACITY; ++i) {
        if (!slots[i].addr) {
            slots[i] = (struct slot){(uintptr_t)p, bytes};
            obs.live += bytes;
            if (obs.live > obs.peak) obs.peak = obs.live;
            return;
        }
    }
    ++obs.table_full;
}
static void released(uintptr_t addr) {
    if (!addr) return;
    for (size_t i = 0; i < CAPACITY; ++i) {
        if (slots[i].addr == addr) {
            obs.live -= slots[i].bytes;
            slots[i] = (struct slot){0, 0};
            return;
        }
    }
    ++obs.unmatched_releases;
}
void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    if (active) acquired(p, n);
    return p;
}
void *calloc(size_t n, size_t width) {
    void *p = __libc_calloc(n, width);
    if (active) acquired(p, p ? n * width : 0);
    return p;
}
void free(void *p) {
    if (active) released((uintptr_t)p);
    __libc_free(p);
}
void *realloc(void *p, size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *replacement = __libc_realloc(p, n);
    if (active) {
        if (replacement) { released(old); acquired(replacement, n); }
        else if (old && n == 0) released(old); /* glibc frees this allocation */
        else ++obs.failed; /* the old allocation is still live */
    }
    return replacement;
}
int profile_sign(sign_fn call, const void *ctx, unsigned char *sig, size_t *len,
                 const unsigned char *msg, size_t n, const unsigned char *key, struct observation *out) {
    memset(slots, 0, sizeof(slots));
    obs = (struct observation){0};
    active = 1;
    int rc = call(ctx, sig, len, msg, n, key);
    active = 0;
    *out = obs;
    return rc;
}
#endif
'''


class Observation(ct.Structure):
    _fields_ = [(name, ct.c_size_t) for name in (
        'peak', 'live', 'successful', 'failed', 'unmatched_releases', 'table_full')]

    def values(self):
        return {name: getattr(self, name) for name, _ in self._fields_}


def mapped_liboqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def run_child(control_path):
    import oqs

    ptr = ct.c_void_p
    size = ct.c_size_t
    profile = ct.CDLL(None).profile_sign
    profile.argtypes = [ptr, ptr, ptr, ct.POINTER(size), ptr, size, ptr, ct.POINTER(Observation)]
    profile.restype = ct.c_int
    control = ct.CDLL(str(control_path))
    obs = Observation()
    rc = profile(ct.cast(control.calibration, ptr), None, None, None, None, 0, None, ct.byref(obs))
    expected = dict(peak=144, live=0, successful=3, failed=1, unmatched_releases=0, table_full=0)
    if rc or obs.values() != expected:
        raise RuntimeError(f'Cross-DSO heap calibration failed: {obs.values()}')

    enabled = oqs.get_enabled_sig_mechanisms()
    path = mapped_liboqs()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ptr
    lib.OQS_SIG_free.argtypes = [ptr]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    sign = ct.cast(lib.OQS_SIG_sign, ptr)
    rows = {}
    aliases = [('mldsa44',), ('falconpadded512',),
               ('slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure')]
    for names in aliases:
        matches = [name for name in enabled if ''.join(c for c in name.lower() if c.isalnum()) in names]
        if len(matches) != 1:
            raise RuntimeError(f'Expected one enabled mechanism matching {names}, found {matches}')
        name = matches[0]
        with oqs.Signature(name) as provider:
            public = provider.generate_keypair()
            secret = ct.create_string_buffer(provider.export_secret_key())
            signature = ct.create_string_buffer(provider.details['length_signature'])
            ctx = lib.OQS_SIG_new(name.encode())
            if not ctx:
                raise RuntimeError(f'Could not construct {name}')
            rows[name] = []
            try:
                for i in range(4):
                    message = f'Sitoshi native heap profile/{name}/{i}'.encode()
                    data = ct.create_string_buffer(message)
                    used = size()
                    sample = Observation()
                    rc = profile(sign, ctx, signature, ct.byref(used), data, len(message), secret, ct.byref(sample))
                    if rc or sample.table_full or not 0 < used.value <= len(signature):
                        raise RuntimeError(f'Incomplete {name} sample {i}: {sample.values()}, rc={rc}')
                    wire = signature.raw[:used.value]
                    if not provider.verify(message, wire, public) or provider.verify(message + b'!', wire, public):
                        raise RuntimeError(f'Signature verification control failed for {name} sample {i}')
                    rows[name].append(dict(call=i + 1, signature_bytes=used.value, **sample.values()))
            finally:
                lib.OQS_SIG_free(ctx)
                ct.memset(secret, 0, ct.sizeof(secret))
    print(json.dumps({
        'schema': 'sitoshi/native-sign-heap-requests/1', 'result': 'PASS',
        'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
        'liboqs_version': lib.OQS_version().decode(), 'arch': platform.machine(),
        'glibc': os.confstr('CS_GNU_LIBC_VERSION'), 'calibration': expected, 'samples': rows,
        'units': 'peak and live are requested payload bytes; successful and failed count requests',
        'scope': 'Per call on the signing thread after key generation. Covers interposed malloc, calloc, realloc and free. Each successful realloc replaces its old request at return. Pre-existing allocations, allocator overhead, private/aligned allocators, mapping calls, other threads, caller buffers and stack are outside the measurement. Zero means no observed live payload through these hooks. Physical-board heap and leakage remain unmeasured.'
    }, sort_keys=True))


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--child':
        run_child(Path(sys.argv[2]))
        return
    with tempfile.TemporaryDirectory(prefix='sitoshi-sign-heap-') as tmp:
        root = Path(tmp)
        src = root / 'probe.c'
        src.write_text(NATIVE)
        base = ['cc', '-std=c11', '-O2', '-fPIC', '-shared', '-fno-builtin', '-Wl,-z,now']
        probe, control = root / 'probe.so', root / 'calibration.so'
        subprocess.run([*base, str(src), '-o', str(probe)], check=True)
        subprocess.run([*base, '-DCALIBRATION', str(src), '-o', str(control)], check=True)
        env = dict(os.environ, LD_PRELOAD=str(probe))
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--child', str(control)], env=env, check=True)


if __name__ == '__main__':
    main()
