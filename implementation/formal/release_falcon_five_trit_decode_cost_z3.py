"""Verify and price an independently grouped Falcon-padded-512 disclosure codec.

Run from the repository root with the pod's Python environment. The wire body has
768 low-plane bytes, 102 group headers, and one tail header. The outer format tag
is charged one byte. No consensus or relay implementation is installed.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 128
ROUNDS = 21
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
MARK = '// release-falcon-five-trit-cost-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def coeffs(key):
    require(len(key) == 897 and key[0] == 9, 'Falcon key header or length')
    value = int.from_bytes(key[1:], 'big')
    result = [(value >> (14 * (511 - i))) & 16383 for i in range(512)]
    require(max(result) <= 12288, 'noncanonical Falcon coefficient')
    return result


def canonical(values):
    acc = 0
    for x in values:
        acc = (acc << 14) | x
    return b'\x09' + acc.to_bytes(896, 'big')


def encode(values):
    require(len(values) == 512 and all(0 <= x <= 12288 for x in values), 'encoder domain')
    low = [x & 4095 for x in values]
    high = [x >> 12 for x in values]
    headers = bytearray()
    for i in range(0, 510, 5):
        row = high[i:i + 5]
        if 3 in row:
            first = row.index(3)
            headers.append(243 + first)
            rest = row[:first] + row[first + 1:]
            low[i + first] = sum(v << (2 * j) for j, v in enumerate(rest))
        else:
            headers.append(sum(v * 3 ** j for j, v in enumerate(row)))
    headers.append(high[510] | (high[511] << 2))
    plane = bytearray()
    for a, b in zip(low[::2], low[1::2]):
        plane.extend((a & 255, b & 255, (a >> 8) | ((b >> 8) << 4)))
    return bytes(plane + headers)


NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <oqs/oqs.h>

static uint16_t upper[243][5];
void prepare(void) {
    for (unsigned h = 0; h < 243; ++h) {
        unsigned v = h;
        for (unsigned j = 0; j < 5; ++j, v /= 3)
            upper[h][j] = (uint16_t)((v % 3) << 12);
    }
}

/* Caller supplies one fixed-length, 871-byte body per record. */
static int decode(const uint8_t *src, uint8_t *dst) {
    uint16_t x[512];
    for (unsigned i = 0; i < 256; ++i) {
        const uint8_t *p = src + 3*i;
        x[2*i] = p[0] | ((p[2] & 15u) << 8);
        x[2*i+1] = p[1] | ((p[2] >> 4) << 8);
    }
    for (unsigned g = 0; g < 102; ++g) {
        unsigned header = src[768+g];
        uint16_t *row = x + 5*g;
        if (header < 243) {
            for (unsigned j = 0; j < 5; ++j) row[j] |= upper[header][j];
        } else {
            unsigned first = header - 243;
            if (first >= 5) return 0;
            unsigned packed = row[first];
            if (packed >= 256) return 0;
            row[first] = 12288;
            for (unsigned j = 0; j < 5; ++j) {
                if (j == first) continue;
                unsigned high = packed & 3u;
                packed >>= 2;
                if (high == 3 && (j < first || row[j] != 0)) return 0;
                row[j] |= (uint16_t)(high << 12);
            }
        }
    }
    unsigned tail = src[870];
    if (tail >= 16) return 0;
    for (unsigned j = 0; j < 2; ++j) {
        x[510+j] |= (uint16_t)(((tail >> (2*j)) & 3u) << 12);
        if (x[510+j] > 12288) return 0;
    }
    *dst++ = 9;
    for (unsigned i = 0; i < 512; i += 4, dst += 7) {
        unsigned a = x[i], b = x[i+1], c = x[i+2], d = x[i+3];
        dst[0] = a >> 6; dst[1] = (a << 2) | (b >> 12); dst[2] = b >> 4;
        dst[3] = (b << 4) | (c >> 10); dst[4] = c >> 2;
        dst[5] = (c << 6) | (d >> 8); dst[6] = d;
    }
    return 1;
}
int decode_many(const uint8_t *src, uint8_t *dst, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (!decode(src + 871*i, dst + 897*i)) return 0;
    return 1;
}
int verify_many(const OQS_SIG *alg, const uint8_t *keys, const uint8_t *sigs,
                const uint8_t *messages, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        if (OQS_SIG_verify(alg, messages + 32*i, 32,
                           sigs + alg->length_signature*i, alg->length_signature,
                           keys + alg->length_public_key*i) != OQS_SUCCESS) return 0;
    }
    return 1;
}
'''


def build(tmp):
    src = tmp / 'decode.c'
    so = tmp / 'decode.so'
    src.write_text(NATIVE)
    flags = None
    if shutil.which('pkg-config'):
        pc = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pc.returncode == 0:
            flags = shlex.split(pc.stdout)
    if flags is None:
        flags = ['-I/usr/local/include', '-L/usr/local/lib', '-L/usr/local/lib64', '-loqs']
    cc = shlex.split(os.environ.get('CC', 'cc'))
    command = cc + ['-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(so)] + flags
    subprocess.run(command, check=True)
    lib = ct.CDLL(str(so))
    lib.prepare.argtypes = []
    lib.prepare.restype = None
    lib.prepare()
    lib.decode_many.argtypes = [ct.c_char_p, ct.c_void_p, ct.c_size_t]
    lib.decode_many.restype = ct.c_int
    lib.verify_many.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_size_t]
    lib.verify_many.restype = ct.c_int
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib, subprocess.check_output(cc + ['--version'], text=True).splitlines()[0]


def proofs():
    results = {}
    def exclude(label, premises, bad):
        s = z3.Solver()
        s.set(timeout=15000)
        s.add(*premises, bad)
        ans = s.check()
        require(ans == z3.unsat, f'{label} returned {ans}')
        results[label] = str(ans)
    for radix, count in ((3, 5), (4, 4), (4, 2)):
        ds = [z3.Int(f'd_{radix}_{count}_{j}') for j in range(count)]
        domain = [z3.And(d >= 0, d < radix) for d in ds]
        packed = sum(d * radix ** j for j, d in enumerate(ds))
        exclude(f'digit_inverse_{radix}_{count}', domain, z3.Or(*[(packed / (radix ** j)) % radix != d for j, d in enumerate(ds)]))
        wire = z3.Int('wire')
        rebuilt = sum(((wire / (radix ** j)) % radix) * radix ** j for j in range(count))
        exclude(f'wire_inverse_{radix}_{count}', [wire >= 0, wire < radix ** count], rebuilt != wire)
    x = z3.Int('coefficient')
    exclude('exception_implies_zero_low', [x >= 0, x <= 12288, x / 4096 == 3], x % 4096 != 0)
    a, b = z3.BitVecs('low_a low_b', 12)
    mid = z3.Concat(z3.Extract(11, 8, b), z3.Extract(11, 8, a))
    exclude('shared_nibble_inverse', [], z3.Or(z3.Concat(z3.Extract(3, 0, mid), z3.Extract(7, 0, a)) != a, z3.Concat(z3.Extract(7, 4, mid), z3.Extract(7, 0, b)) != b))
    return results


def native_controls(lib):
    out = ct.create_string_buffer(897)
    base = [0] * 512
    for heads in itertools.product(range(4), repeat=5):
        # The group starts at an odd coefficient, crossing low-plane byte pairs.
        base[5:10] = [4096*h + (0 if h == 3 else 4095 - j) for j, h in enumerate(heads)]
        base[-2:] = [12288, 12287]
        body = encode(base)
        require(len(body) == 871 and lib.decode_many(body, out, 1) and out.raw == canonical(base), 'structured upper-plane reconstruction')
    zero = encode([0] * 512)
    def reject(changes):
        body = bytearray(zero)
        for i, v in changes:
            body[i] = v
        require(not lib.decode_many(bytes(body), out, 1), 'accepted bad wire ' + repr(changes))
    for tag in range(248, 256):
        reject([(768, tag)])
    reject([(768, 243), (2, 1)])  # 256 in the exception slot
    reject([(768, 244), (1, 3)])  # earlier exception precedes declared first
    reject([(768, 243), (0, 3), (1, 1)])  # later exception carries a nonzero low
    reject([(870, 16)])
    reject([(870, 3), (765, 1)])
    reject([(870, 12), (766, 1)])


def make_vectors(name, pk_len, sig_len, messages):
    keys, sigs = [], []
    for i in range(N):
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(messages[32*i:32*i+32])
        require(len(key) == pk_len and len(sig) == sig_len, 'liboqs field size for ' + name)
        keys.append(key)
        sigs.append(sig)
    require(len(set(keys)) == N, 'repeated public key')
    return keys, b''.join(sigs)


def measurements(lib):
    messages = b''.join(hashlib.sha256(f'five-trit-disclosure/{i}'.encode()).digest() for i in range(N))
    keys, fs = make_vectors(FALCON, 897, 666, messages)
    mk, ms = make_vectors(ML, 1312, 2420, messages)
    falcon_keys, ml_keys = b''.join(keys), b''.join(mk)
    bodies = b''.join(encode(coeffs(k)) for k in keys)
    out = ct.create_string_buffer(897*N)
    def decode():
        return lib.decode_many(bodies, out, N)
    require(decode() and out.raw == falcon_keys, 'signed corpus reconstruction')
    restored = out.raw
    f = lib.OQS_SIG_new(FALCON.encode())
    m = lib.OQS_SIG_new(ML.encode())
    try:
        require(f and m, 'missing native liboqs algorithm')
        def falcon():
            return lib.verify_many(f, restored, fs, messages, N)
        def ml():
            return lib.verify_many(m, ml_keys, ms, messages, N)
        jobs = {'decode': decode, 'falcon': falcon, 'ml': ml}
        require(all(fn() for fn in jobs.values()), 'warm-up verification')
        rotated = messages[32:] + messages[:32]
        for i in range(N):
            require(not lib.verify_many(f, restored[897*i:897*(i+1)], fs[666*i:666*(i+1)], rotated[32*i:32*(i+1)], 1), 'changed digest accepted')
        samples = []
        names = list(jobs)
        for r in range(ROUNDS):
            row = {}
            for j in range(3):
                name = names[(r+j) % 3]
                start = time.thread_time_ns()
                ok = jobs[name]()
                elapsed = time.thread_time_ns() - start
                require(ok and elapsed > 0, 'timed call ' + name)
                row[name] = elapsed
            samples.append(row)
    finally:
        lib.OQS_SIG_free(f)
        lib.OQS_SIG_free(m)
    require(out.raw == falcon_keys, 'final timed output mismatch')
    def charge(anchor, price):
        return max((price * s['decode'] + s[anchor] - 1) // s[anchor] for s in samples)
    charges = {'Falcon': charge('falcon', 1471), 'ML-DSA-44': charge('ml', 3907)}
    return {'paired_batch_thread_ns': samples, 'median_decode_ns_per_key': statistics.median(s['decode'] for s in samples)/N, 'anchor_charges_WU': charges, 'net_at_cheaper_calibration_WU': 25 - min(charges.values()), 'key_and_message_corpus_sha256': digest(falcon_keys + ml_keys + messages), 'exception_groups_in_signed_keys': sum(243 <= h < 248 for i in range(N) for h in bodies[871*i+768:871*i+870])}


def archive(result):
    spec = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = spec.read_bytes()
    if MARK.encode() in original.splitlines():
        return 'first verified measurement already archived'
    ch = result['anchor_charges_WU']
    paragraph = (f'\n\n{MARK}\n== Falcon disclosure with independent five-coefficient groups\n'
        'A group of five ordinary coefficients stores its five upper trits in one byte. '
        'For coefficient 12,288, the header names its first occurrence. Its otherwise zero low field stores the other four upper digits. '
        'The 871-byte body and one format tag save 25 bytes against the 897-byte Falcon public key. '
        f'The native decoder reproduced all {N} independently generated public keys byte for byte. liboqs verified each original signature against the reconstructed key. '
        f'Across {ROUNDS} paired rounds on one pinned core, median decoding into the canonical key took {result["median_decode_ns_per_key"]:.1f} ns per key. '
        f'The worst paired ratios priced this work at {ch["Falcon"]} WU against Falcon and {ch["ML-DSA-44"]} WU against ML-DSA-44. '
        f'The net witness saving under the cheaper calibration was {result["net_at_cheaper_calibration_WU"]} WU. '
        'This is a warm-batch measurement on the signed corpus. The structured controls separately covered all 1,024 upper-digit patterns. '
        'The H2 relay disposition remains in force pending independent review.\n')
    with tempfile.TemporaryDirectory(dir=spec.parent) as d:
        # Keep the Typst source beside the original to preserve relative imports.
        with tempfile.NamedTemporaryFile(dir=spec.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original + paragraph.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(d)/'draft.pdf')], cwd=ROOT, check=True)
            require(spec.read_bytes() == original, 'archival draft changed during verification')
            require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public release changed')
            shutil.copymode(spec, candidate)
            os.replace(candidate, spec)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v1.3 checksum')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    result = {'z3': z3.get_version_string(), 'proofs': proofs(), 'cpu': cpu, 'machine': platform.machine(), 'liboqs': oqs.oqs_version(), 'public_v13_sha256': PUBLIC_SHA}
    with tempfile.TemporaryDirectory() as d:
        lib, compiler = build(Path(d))
        native_controls(lib)
        result.update(measurements(lib))
    result.update(compiler=compiler, native_source_sha256=digest(NATIVE.encode()), signed_keys=N, structured_groups=1024, canonical_B=897, body_B=871, tagged_B=872, rounds=ROUNDS, scope='Experimental SIT-BIP-0002 disclosure encoding for Falcon. Fixed-size warm batches on one host. Decoder writes all 897 canonical bytes. Timing excludes transport, commitments and signature verification from the decode arm. Charge estimates use H2 anchors. F9 timing veto remains with Red-Team.')
    result['draft'] = archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
