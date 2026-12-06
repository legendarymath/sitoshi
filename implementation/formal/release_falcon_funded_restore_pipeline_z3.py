'''Replay the decoded Falcon-512 funded-key preflight and the frozen SR-1 ledger.

Run with Python 3 on the Core pod. Pass --archive to append the first verified
measurement to the archival Typst source after a successful draft compilation.
'''
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
N = 512
Q = 12289
P = 40961
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
ALGORITHM = 'Falcon-padded-512'
Vector = ct.c_int * N
MARKER = '// release_falcon_funded_restore_pipeline_z3 measurement v1'


NATIVE = r'''
#include <stdint.h>
#include <string.h>

enum { N = 512, Q = 12289, P = 40961 };
typedef struct {
    int p, inverse_n;
    int twist[N], untwist[N], omega[N], invomega[N];
} plan;
static plan key_plan, cert_plan;

static int residue(int64_t x, int p) {
    int r = (int)(x % p);
    return r < 0 ? r + p : r;
}
static int mul(int a, int b, int p) { return (int)((int64_t)a * b % p); }
static int power(int a, int e, int p) {
    int result = 1;
    while (e) {
        if (e & 1) result = mul(result, a, p);
        a = mul(a, a, p);
        e >>= 1;
    }
    return result;
}
static void powers(int *out, int base, int p) {
    out[0] = 1;
    for (int i = 1; i < N; ++i) out[i] = mul(out[i-1], base, p);
}
static int make_plan(plan *t, int p) {
    for (int a = 2; a < p; ++a) {
        int psi = power(a, (p-1)/(2*N), p);
        if (power(psi, N, p) != p-1) continue;
        int inverse = power(psi, p-2, p);
        t->p = p;
        t->inverse_n = power(N, p-2, p);
        powers(t->twist, psi, p);
        powers(t->untwist, inverse, p);
        powers(t->omega, mul(psi, psi, p), p);
        powers(t->invomega, mul(inverse, inverse, p), p);
        return 1;
    }
    return 0;
}
static void transform(int *v, const plan *t, int inverse) {
    int p = t->p;
    const int *roots = inverse ? t->invomega : t->omega;
    if (!inverse) {
        for (int i = 0; i < N; ++i) v[i] = mul(residue(v[i], p), t->twist[i], p);
    }
    for (int i = 1, j = 0; i < N; ++i) {
        int bit = N >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { int tmp = v[i]; v[i] = v[j]; v[j] = tmp; }
    }
    for (int width = 2; width <= N; width *= 2) {
        for (int base = 0; base < N; base += width) {
            for (int k = 0; k < width/2; ++k) {
                int lo = base + k, hi = lo + width/2;
                int a = v[lo], b = mul(v[hi], roots[k*(N/width)], p);
                v[lo] = a+b >= p ? a+b-p : a+b;
                v[hi] = a-b < 0 ? a-b+p : a-b;
            }
        }
    }
    if (inverse) {
        for (int i = 0; i < N; ++i) v[i] = mul(mul(v[i], t->inverse_n, p), t->untwist[i], p);
    }
}
static void forward(int *out, const int *in, const plan *t) {
    memcpy(out, in, N*sizeof(*out));
    transform(out, t, 0);
}
/* Coefficient k of a*b modulo X^512+1, before coefficient reduction. */
static int64_t coefficient(const int *a, const int *b, int k) {
    int64_t c = 0;
    for (int i = 0; i <= k; ++i) c += (int64_t)a[i]*b[k-i];
    for (int i = k+1; i < N; ++i) c -= (int64_t)a[i]*b[N+k-i];
    return c;
}
static int check_plan(const plan *t) {
    int a[N], b[N], x[N], y[N];
    for (int i = 0; i < N; ++i) { a[i] = (17*i+3)%63-31; b[i] = (i*i+11)%255-127; }
    forward(x, a, t);
    forward(y, b, t);
    for (int i = 0; i < N; ++i) x[i] = mul(x[i], y[i], t->p);
    transform(x, t, 1);
    for (int i = 0; i < N; ++i) if (x[i] != residue(coefficient(a,b,i),t->p)) return 0;
    return 1;
}
int initialize(void) {
    return make_plan(&key_plan,Q) && make_plan(&cert_plan,P) && check_plan(&key_plan) && check_plan(&cert_plan);
}
/* Inputs have passed canonical Falcon decoding. Status 1 means singular f,
   2 means a funded-key mismatch, 3 a G bound failure, 4 a determinant failure. */
int preflight(int fast, const int *h, const int *f, const int *g, const int *big_f) {
    int a[N], b[N], c[N], d[N], big_g[N];
    forward(a, f, &key_plan);
    for (int i = 0; i < N; ++i) if (a[i] == 0) return 1;
    if (fast) {
        forward(b,h,&key_plan);
        forward(c,g,&key_plan);
        for (int i = 0; i < N; ++i) if (mul(a[i],b[i],Q) != c[i]) return 2;
        forward(c,big_f,&key_plan);
        for (int i = 0; i < N; ++i) big_g[i] = mul(b[i],c[i],Q);
        transform(big_g,&key_plan,1);
    } else {
        for (int i = 0; i < N; ++i) {
            if (residue(coefficient(f,h,i),Q) != residue(g[i],Q)) return 2;
            big_g[i] = residue(coefficient(h,big_f,i),Q);
        }
    }
    for (int i = 0; i < N; ++i) {
        if (big_g[i] > Q/2) big_g[i] -= Q;
        if (big_g[i] < -127 || big_g[i] > 127) return 3;
    }
    if (fast) {
        forward(a,f,&cert_plan); forward(b,big_g,&cert_plan);
        forward(c,g,&cert_plan); forward(d,big_f,&cert_plan);
        for (int i = 0; i < N; ++i) {
            if (residue(mul(a[i],b[i],P)-mul(c[i],d[i],P),P) != Q) return 4;
        }
    } else {
        for (int i = 0; i < N; ++i) {
            if (coefficient(f,big_g,i)-coefficient(g,big_f,i) != (i == 0 ? Q : 0)) return 4;
        }
    }
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unpack(raw, bits, signed):
    require(len(raw) * 8 == N * bits, 'incorrect coefficient stream length')
    packed = int.from_bytes(raw, 'big')
    mask = (1 << bits) - 1
    values = [(packed >> (bits * (N - 1 - i))) & mask for i in range(N)]
    if signed:
        half = 1 << (bits - 1)
        require(half not in values, 'forbidden signed Falcon code point')
        values = [v - 2 * half if v >= half else v for v in values]
    else:
        require(all(v < Q for v in values), 'noncanonical funded public key')
    return Vector(*values)


def new_fixture(index):
    message = b'Sitoshi public restore benchmark/' + bytes([index])
    with oqs.Signature(ALGORITHM) as signer:
        public = bytes(signer.generate_keypair())
        secret = bytes(signer.export_secret_key())
        signature = signer.sign(message)
        require(signer.verify(message, signature, public), 'funded signature failed')
        require(not signer.verify(message + b'!', signature, public), 'payment binding failed')
    require(len(public) == 897 and public[0] == 9, 'unexpected funded public key format')
    require(len(secret) == 1281 and secret[0] == 0x59, 'unexpected signing archive format')
    args = (unpack(public[1:], 14, False), unpack(secret[1:385], 6, True),
            unpack(secret[385:769], 6, True), unpack(secret[769:], 8, True))
    return hashlib.sha256(public).hexdigest(), args


def certificate():
    error = z3.Int('coefficient_error')
    bound = 2 * N * 31 * 127 + Q
    results = {}
    # In Z_q[X]/(X^512+1), g=f*h and G=h*F imply f*G-g*F=0.
    # The second transform checks f*G-g*F=q as a ring equality modulo P.
    for name, moduli in [('funded_only', (Q,)), ('transform_only', (P,)), ('joint', (Q, P))]:
        solver = z3.Solver()
        solver.add(error >= -bound, error <= bound, error != 0)
        solver.add(*[error % modulus == 0 for modulus in moduli])
        results[name] = str(solver.check())
    require(results == {'funded_only': 'sat', 'transform_only': 'sat', 'joint': 'unsat'}, 'coefficient certificate failed')
    return {'coefficient_error_bound': bound, 'queries': results, 'z3_version': z3.get_version_string()}


def load_native(work):
    source = work / 'funded_restore.c'
    library = work / 'funded_restore.so'
    source.write_text(NATIVE, encoding='utf-8')
    compiler = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(compiler, 'a C99 compiler is required')
    flags = ['-std=c99', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
    subprocess.run([compiler, *flags, str(source), '-o', str(library)], check=True)
    native = ct.CDLL(str(library))
    native.initialize.argtypes = []
    native.initialize.restype = ct.c_int
    native.preflight.argtypes = [ct.c_int] + [ct.POINTER(ct.c_int)] * 4
    native.preflight.restype = ct.c_int
    require(native.initialize() == 1, 'dense negacyclic multiplication replay failed')
    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return native, {'compiler': version, 'flags': flags}


def paired_replay(native):
    fixtures = [new_fixture(i) for i in range(4)]
    require(len({digest for digest, _ in fixtures}) == 4, 'repeated funded key')
    panels = []
    for index, (digest, args) in enumerate(fixtures):
        h, f, g, big_f = args
        foreign_h = fixtures[(index + 1) % len(fixtures)][1][0]
        controls = [(args, 0), ((foreign_h, f, g, big_f), 2),
                    ((h, Vector(), g, big_f), 1), ((h, f, g, Vector()), 4)]
        for inputs, expected in controls:
            for mode in (0, 1):
                require(native.preflight(mode, *inputs) == expected, f'fixture {index}, mode {mode}, expected stage {expected}')
        samples = [[], []]
        for sample in range(21):
            first = (index + sample) % 2
            for mode in (first, 1 - first):
                start = time.thread_time_ns()
                status = native.preflight(mode, *args)
                elapsed = time.thread_time_ns() - start
                require(status == 0, 'timed funded-key check failed')
                samples[mode].append(elapsed)
        panels.append({'funded_public_key_sha256': digest, 'direct_ns': samples[0], 'ntt_ns': samples[1],
                       'direct_median_ns': statistics.median(samples[0]), 'ntt_median_ns': statistics.median(samples[1]),
                       'paired_ntt_minus_direct_median_ns': statistics.median(b-a for a,b in zip(*samples))})
    return panels


def sr1_replay():
    script = ROOT / 'specs/drafts/sit_bip_0501_r7_15_max_ledger_standard_cap_freeze.py'
    output = subprocess.check_output([sys.executable, str(script)], cwd=ROOT, text=True)
    match = re.search(r'"r715_normative"\s*:\s*', output)
    require(match, 'missing R7.15 normative JSON')
    row, _ = json.JSONDecoder().raw_decode(output[match.end():])
    expected = {'shared': 259258, 'per_statement': 9024, 'n_min': 12, 'n_max_standard': 15, 'weight_at_n_min': 370609}
    require(all(row.get(k) == v for k,v in expected.items()), 'SR-1 normative ledger drift')
    match = re.search(r'"z3"\s*:\s*(?=\{\s*"above_n_std_standard")', output)
    if not match:
        match = re.search(r'"z3"\s*:\s*(?=\{[^{}]*"below_n_min_fits")', output, re.S)
    require(match, 'missing R7.15 Z3 results')
    proofs, _ = json.JSONDecoder().raw_decode(output[match.end():])
    for key, result in [('window_30kib', 'sat'), ('below_n_min_fits', 'unsat'), ('above_n_std_standard', 'unsat'), ('conforming_range_all_standard', 'unsat')]:
        require(proofs.get(key) == result, f'SR-1 solver drift at {key}')
    return {**expected, 'z3': proofs}


def archive(result, work):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = target.read_bytes()
    if MARKER.encode() in before:
        return 'first verified timing retained'
    panels = result['panels']
    def medians(key):
        return ', '.join(format(panel[key] / 1000, '.3f') for panel in panels)
    appendix = f'''

{MARKER}
== Falcon funded-key restoration and the SR-1 batch ledger

On the Core host, four fresh Falcon-padded-512 archives reproduced keys that signed a fixture payment under the independently retained public key. Each decoded-key check tested invertibility of f, matched the funded public polynomial, reconstructed the bounded G polynomial and checked the exact NTRU equation. In fixture order, the median CPU times were {medians('ntt_median_ns')} µs with transforms and {medians('direct_median_ns')} µs with direct multiplication. Each median covers 21 interleaved calls per implementation. Both paths used the same transform for the invertibility check. Timing starts after key decoding and includes the native call boundary. Device recovery, memory use and leakage still require firmware measurements.

Both implementations rejected a different funded key, a singular f and an archive with F set to zero for each fixture. After key binding, the two moduli 12,289 and 40,961 certify the determinant within a coefficient error bound of 4,043,777. Z3 found a nonzero error under each single modulus and excluded one under both.

The frozen SIT-BIP-0501 R7.15 replay returned 259,258 shared bytes plus 9,024 bytes per recovery. Its modeled window spans 12 through 15 recoveries. At 12, the modeled transaction weighs 370,609 WU. Turn 1328 separately serialized 93,049 bytes for 121 pooled masked query rows at that batch size. Substituting those rows and budgeting two 40-byte out-of-domain values per extra column leaves 413 bytes across the batch. A complete masked wallet proof and independent Red-Team clearance remain open.

For SIT-BIP-0413, Turn 1327's R8.1 replay excluded all tested wallet-exclusive parents vulnerable to the two append mutations and the tested keyless or co-held conflicts. The comparison covered 27,939 modeled chains. For SIT-BIP-0002, Turn 1330 checked ten host-calibrated floor rows. ML-DSA-44 charged 3,256 WU, MAYO-2 charged 3,886 WU and Falcon-padded-512 charged 6,585 WU under that calibration. Frozen R6.20 remains the adopted rule.
'''
    with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as temp:
        pending = Path(temp.name)
    try:
        pending.write_bytes(before + appendix.encode('utf-8'))
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(pending), str(work / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(target.read_bytes() == before, 'archival draft changed during compilation')
        pending.chmod(stat.S_IMODE(target.stat().st_mode))
        os.replace(pending, target)
    finally:
        pending.unlink(missing_ok=True)
    return 'updated after draft compilation'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    options = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == V07, 'public v0.7 checksum mismatch')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        native, build = load_native(work)
        result = {'build': build, 'machine': platform.machine(), 'cpu': cpu, 'algorithm': ALGORITHM,
                  'certificate': certificate(), 'panels': paired_replay(native), 'original_sr1': sr1_replay(),
                  'public_v07_sha256': V07, 'scope': 'Decoded host polynomial preflight, one thread, CPU nanoseconds including ctypes call. Fresh fixture keys per run.'}
        result['archive'] = archive(result, work) if options.archive else 'verification only'
        result['status'] = 'PASS'
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
