"""Measure the complete clean Falcon-padded-512 signature verifier with two decoders.

Run from any directory. Use --replay to verify the published public corpus and
recalculate the timing summaries. Replay does not regenerate elapsed times.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon_padded_integrated_decoder_ab.json'
SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src')
SCHEME = 'Falcon-padded-512'
MODES = ('stock', 'lookahead')
LAYOUTS = ('distinct_once', 'four_at_a_time', 'cycle_64')
VISITS = (64, 1024, 1024)
ROUNDS = 8


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


# GNU ld redirects the call from the stock verification object to __wrap_.
# __real_ resolves to the original decoder in the same static archive.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern size_t __real_BACKEND_comp_decode(int16_t *, unsigned, const void *, size_t);
extern int BACKEND_crypto_sign_verify(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
static unsigned selected, calls;

static size_t fixed_decode(int16_t *out, unsigned logn, const void *input, size_t len) {
    if (logn != 9 || len > SIZE_MAX / 8) return 0;
    const uint8_t *src = input;
    size_t bits = 0;
    for (unsigned i = 0; i < 512; ++i) {
        size_t byte = bits >> 3;
        if (byte >= len) return 0;
        uint32_t word = 0;
        if (len - byte >= 4) {
            word = ((uint32_t)src[byte] << 24) | ((uint32_t)src[byte+1] << 16)
                 | ((uint32_t)src[byte+2] << 8) | src[byte+3];
        } else {
            for (size_t j = 0; j < len - byte; ++j)
                word |= (uint32_t)src[byte+j] << (24 - 8*j);
        }
        word <<= (bits & 7);
        unsigned first = word >> 24;
        uint32_t unary = word << 8;
        if (!(unary & UINT32_C(0xffff0000))) return 0;
        unsigned high = (unsigned)__builtin_clz((unsigned)unary);
        unsigned width = 9 + high;
        if (width > 8*len - bits) return 0;
        bits += width;
        int magnitude = (int)((first & 127) + (high << 7));
        if (magnitude == 0 && (first & 128)) return 0;
        out[i] = (int16_t)((first & 128) ? -magnitude : magnitude);
    }
    unsigned rem = bits & 7;
    if (rem && (src[bits >> 3] & ((1u << (8-rem))-1))) return 0;
    return (bits >> 3) + (rem != 0);
}

size_t __wrap_BACKEND_comp_decode(int16_t *out, unsigned logn, const void *p, size_t n) {
    ++calls;
    return selected ? fixed_decode(out, logn, p, n) : __real_BACKEND_comp_decode(out, logn, p, n);
}

int compare_payload(const uint8_t *p, size_t n) {
    int16_t stock[512], alt[512];
    size_t a = __real_BACKEND_comp_decode(stock, 9, p, n);
    size_t b = fixed_decode(alt, 9, p, n);
    if (a != b || (a && memcmp(stock, alt, sizeof stock))) return -1;
    return (int)a;
}

int verify_one(unsigned mode, const uint8_t *pk, const uint8_t *msg, const uint8_t *sig) {
    selected = mode;
    calls = 0;
    int rc = BACKEND_crypto_sign_verify(sig, 666, msg, 32, pk);
    if (calls != 1) return -1;
    return rc == 0;
}

int verify_visit(unsigned mode, unsigned layout, const uint8_t *pk, const uint8_t *msg, const uint8_t *sig) {
    selected = mode;
    calls = 0;
    unsigned count = layout == 0 ? 64 : 1024;
    for (unsigned i = 0; i < count; ++i) {
        unsigned k = layout == 1 ? (i / 64)*4 + (i % 4) : i % 64;
        if (BACKEND_crypto_sign_verify(sig + 666*k, 666, msg + 32*k, 32, pk)) return -1;
    }
    return (int)calls;
}
'''


def output(args):
    return subprocess.check_output(args, text=True).strip()


def build(tmp):
    src = Path(os.environ.get('SITOSHI_LIBOQS_SOURCE', SOURCE)).resolve()
    require((src / 'CMakeLists.txt').is_file(), f'Missing liboqs CMake source at {src}')
    tree = tmp / 'build'
    args = ['cmake', '-S', str(src), '-B', str(tree), '-DCMAKE_BUILD_TYPE=Release',
            '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512',
            '-DOQS_USE_OPENSSL=OFF', '-DBUILD_SHARED_LIBS=OFF', '-DCMAKE_POSITION_INDEPENDENT_CODE=ON',
            '-DCMAKE_INTERPROCEDURAL_OPTIMIZATION=OFF', '-DOQS_DIST_BUILD=ON']
    subprocess.run(args, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(['cmake', '--build', str(tree), '--target', 'oqs', '--parallel', '4'],
                   check=True, stdout=subprocess.DEVNULL)
    archives = list(tree.rglob('liboqs.a'))
    require(len(archives) == 1, f'Expected one freshly built liboqs.a, found {archives}')
    archive = archives[0]
    symbols = {line.split()[-1] for line in output(['nm', '-g', '--defined-only', str(archive)]).splitlines() if line.strip()}
    suffix = '_crypto_sign_verify'
    prefixes = [s[:-len(suffix)] for s in symbols if s.endswith(suffix)
                and 'FALCONPADDED512_CLEAN' in s.upper()]
    require(len(prefixes) == 1, f'Expected the clean padded-512 verify symbol, found {prefixes}')
    prefix = prefixes[0]
    decoder = prefix + '_comp_decode'
    require(decoder in symbols, f'Missing stock decoder {decoder}')
    c_file, library = tmp / 'driver.c', tmp / 'driver.so'
    c_file.write_text(C_SOURCE.replace('BACKEND', prefix))
    cc = shutil.which('cc') or 'gcc'
    subprocess.run([cc, '-std=c11', '-O3', '-fPIC', '-shared', str(c_file),
                    '-Wl,--wrap=' + decoder, '-Wl,--exclude-libs,ALL', '-Wl,-Bsymbolic',
                    '-Wl,-z,defs', str(archive), '-pthread', '-ldl', '-lm',
                    '-o', str(library)], check=True)
    native = ct.CDLL(str(library))
    ptr = ct.c_char_p
    native.compare_payload.argtypes = [ptr, ct.c_size_t]
    native.verify_one.argtypes = [ct.c_uint, ptr, ptr, ptr]
    native.verify_visit.argtypes = [ct.c_uint, ct.c_uint, ptr, ptr, ptr]
    for fn in (native.compare_payload, native.verify_one, native.verify_visit):
        fn.restype = ct.c_int
    info = {'backend': prefix, 'archive_sha256': sha(archive.read_bytes()),
            'driver_source_sha256': sha(c_file.read_bytes()), 'compiler': output([cc, '--version']).splitlines()[0],
            'cmake': output(['cmake', '--version']).splitlines()[0], 'cmake_options': args[5:]}
    return native, info


def digest(key_index, slot):
    return hashlib.sha256(b'Sitoshi complete Falcon verifier A/B v1\0' + bytes([key_index, slot])).digest()


def generate(key_index):
    import oqs
    with oqs.Signature(SCHEME) as signer:
        pk = signer.generate_keypair()
        signatures = [signer.sign(digest(key_index, i)).hex() for i in range(64)]
    return {'public_key': pk.hex(), 'signatures': signatures}


def check_bank(native, key_index, record):
    import oqs
    pk = bytes.fromhex(record['public_key'])
    sigs = [bytes.fromhex(s) for s in record['signatures']]
    msgs = [digest(key_index, i) for i in range(64)]
    require(len(pk) == 897 and len(sigs) == len(set(sigs)) == len(set(msgs)) == 64, 'fixture bank dimensions')
    with oqs.Signature(SCHEME) as stock:
        for msg, sig in zip(msgs, sigs):
            require(len(sig) == 666 and sig[0] == 0x39, 'padded signature framing')
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            require(stock.verify(msg, sig, pk) and not stock.verify(changed, sig, pk), 'installed liboqs control')
            payload = sig[41:]
            used = native.compare_payload(payload, len(payload))
            require(0 < used <= len(payload) and not any(payload[used:]), 'coefficient or padding disagreement')
            require(native.compare_payload(payload, used) == used, 'exact payload boundary')
            require(native.compare_payload(payload, used-1) == 0, 'short payload boundary')
            for mode in range(2):
                require(native.verify_one(mode, pk, msg, sig) == 1, 'integrated positive or routing failure')
                require(native.verify_one(mode, pk, changed, sig) == 0, 'changed digest or routing failure')
    return pk, b''.join(msgs), b''.join(sigs)


def timed(native, bank):
    rows = []
    for layout, count in enumerate(VISITS):
        for mode in range(2):
            require(native.verify_visit(mode, layout, *bank) == count, 'warmup verification or routing')
    for r in range(ROUNDS):
        for offset in range(len(LAYOUTS)):
            layout = (r + offset) % len(LAYOUTS)
            first = (r + layout) % 2
            for mode in (first, 1-first):
                start = time.thread_time_ns()
                calls = native.verify_visit(mode, layout, *bank)
                ns = time.thread_time_ns() - start
                require(calls == VISITS[layout] and ns > 0, 'timed verification or routing')
                rows.append([r, LAYOUTS[layout], MODES[mode], calls, ns])
    return rows


def summarize(rows):
    expected = []
    for r in range(ROUNDS):
        for offset in range(len(LAYOUTS)):
            layout = (r + offset) % len(LAYOUTS)
            first = (r + layout) % 2
            for mode in (first, 1-first):
                expected.append([r, LAYOUTS[layout], MODES[mode], VISITS[layout]])
    require([row[:4] for row in rows] == expected, 'timing schedule or decoder call counts')
    require(all(len(row) == 5 and type(row[4]) is int and row[4] > 0 for row in rows), 'elapsed CPU times')
    elapsed = {(r, layout, mode): ns/count for r, layout, mode, count, ns in rows}
    result = {}
    for layout in LAYOUTS:
        stock, alt = ([elapsed[r, layout, mode] for r in range(ROUNDS)] for mode in MODES)
        ratios = [a/b for a, b in zip(alt, stock)]
        result[layout] = {'stock_median_ns_per_verify': statistics.median(stock),
                          'lookahead_median_ns_per_verify': statistics.median(alt),
                          'paired_lookahead_over_stock': ratios,
                          'median_paired_ratio': statistics.median(ratios),
                          'lookahead_faster_rounds': sum(x < 1 for x in ratios)}
    return result


def replay(native, data):
    require(data['schema'] == 'falcon-integrated-decoder-ab/1', 'dataset schema')
    records = data['banks']
    require(len(records) == 2 and len({b['public_key'] for b in records}) == 2, 'independent key banks')
    for i, bank in enumerate(records):
        check_bank(native, i, bank)
        require(summarize(bank['rows']) == bank['summary'], 'timing summary mismatch')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        native, info = build(Path(tmp))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
        if args.replay:
            data = json.loads(DATA.read_bytes())
            require(info['driver_source_sha256'] == data['build']['driver_source_sha256'], 'driver source mismatch')
            replay(native, data)
        else:
            cpuinfo = Path('/proc/cpuinfo').read_text().splitlines()
            data = {'schema': 'falcon-integrated-decoder-ab/1', 'build': info, 'cpu': cpu,
                    'machine': platform.machine(), 'cpu_model': next((v.split(':', 1)[1].strip() for v in cpuinfo if v.startswith('model name')), None),
                    'clock': 'CLOCK_THREAD_CPUTIME_ID via Python thread_time_ns around one native visit',
                    'row_fields': ['round', 'layout', 'decoder', 'verified_decoder_calls', 'thread_cpu_ns'],
                    'scope': 'Clean backend, complete signature verification on synthetic 32-byte digests. Excludes transaction hashing and key resolution. Repetition layouts are diagnostic.', 'banks': []}
            for i in range(2):
                record = generate(i)
                bank = check_bank(native, i, record)
                record['rows'] = timed(native, bank)
                record['summary'] = summarize(record['rows'])
                data['banks'].append(record)
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=DATA.parent, suffix='.tmp', delete=False) as f:
                staging = Path(f.name)
            try:
                staging.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n')
                replay(native, json.loads(staging.read_bytes()))
                os.replace(staging, DATA)
            finally:
                staging.unlink(missing_ok=True)
        print(json.dumps({'status': 'PASS', 'replay_only': args.replay, 'dataset': str(DATA.relative_to(ROOT)),
                          'sha256': sha(DATA.read_bytes()), 'backend': info['backend'],
                          'per_key': [b['summary'] for b in data['banks']]}))


if __name__ == '__main__':
    main()
