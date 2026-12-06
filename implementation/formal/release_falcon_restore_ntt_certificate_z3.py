"""Certify a small-prime determinant check for Falcon-padded-512 archive restoration.

Inputs are local test keys. Only aggregate timings and public verification results leave
this process. The fast path requires both funded-key congruences and coefficient bounds.
"""
import argparse
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
N, Q, P = 512, 12289, 40961
LIMIT = 2 * N * 31 * 127 + Q
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TABLE_HASH = '64bb4702415a32d12e16efdd3736f6c19690146d6da5baff949032615e4e2309'
Small = ct.c_int16 * N
Spectrum = ct.c_uint16 * N


def require(condition, message):
    if not condition:
        raise ValueError(message)


NATIVE = r'''
#include <stdint.h>
enum { N = 512, P = 40961, Q = 12289 };
static uint32_t mul(uint32_t a, uint32_t b) { return a*b % P; }
static uint32_t power(uint32_t a, unsigned n) {
    uint32_t r = 1;
    while (n) { if (n & 1) r = mul(r,a); a = mul(a,a); n >>= 1; }
    return r;
}
/* Twist by psi^i before a forward transform at omega=psi^2. */
void spectrum(const int16_t *x, uint16_t *v, unsigned psi) {
    uint32_t twist = 1;
    unsigned j = 0;
    for (unsigned i=0; i<N; ++i) {
        v[j] = mul((P + (int)x[i]) % P, twist);
        twist = mul(twist,psi);
        unsigned bit = N >> 1;
        while (bit && (j & bit)) { j ^= bit; bit >>= 1; }
        j ^= bit;
    }
    for (unsigned width=2; width<=N; width*=2) {
        uint32_t step = power(psi,2*N/width);
        for (unsigned start=0; start<N; start+=width) {
            uint32_t w=1;
            for (unsigned i=start; i<start+width/2; ++i) {
                uint32_t a=v[i], b=mul(w,v[i+width/2]);
                v[i]=(a+b)%P; v[i+width/2]=(a+P-b)%P;
                w=mul(w,step);
            }
        }
    }
}
int transformed(const int16_t *f,const int16_t *g,const int16_t *F,const int16_t *G,unsigned psi) {
    uint16_t left[N], right[N], tmp[N];
    spectrum(f,left,psi); spectrum(G,tmp,psi);
    for (unsigned i=0;i<N;++i) left[i]=mul(left[i],tmp[i]);
    spectrum(g,right,psi); spectrum(F,tmp,psi);
    unsigned mismatch=0;
    for (unsigned i=0;i<N;++i) mismatch |= left[i] != (Q+mul(right[i],tmp[i]))%P;
    return mismatch==0;
}
int direct(const int16_t *f,const int16_t *g,const int16_t *F,const int16_t *G,unsigned unused) {
    (void)unused;
    unsigned mismatch=0;
    for (int i=0;i<N;++i) {
        int32_t acc=0;
        for (int j=0;j<N;++j) {
            int k=i-j, sign=1;
            if (k<0) { k+=N; sign=-1; }
            acc+=sign*(f[j]*G[k]-g[j]*F[k]);
        }
        mismatch |= acc != (i==0 ? Q : 0);
    }
    return mismatch==0;
}
'''


def prove_bounds():
    # For D=fG-gF-q in Z[X]/(X^512+1), the funded-key checks give
    # fG = f(hF) = (hf)F = gF modulo q. The spectral check gives D=0 mod P.
    require(math.gcd(P, Q) == 1 and all(P % i for i in range(2, math.isqrt(P) + 1)), 'field parameters')
    d, a, b = z3.Ints('det_error multiple_q multiple_p')
    results = {}
    for name, hypotheses, expected in [
        ('two_congruences', [d == Q*a, d == P*b], z3.unsat),
        ('only_funded_key_modulus', [d == Q*a], z3.sat),
        ('only_transform_modulus', [d == P*b], z3.sat),
    ]:
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(d >= -LIMIT, d <= LIMIT, d != 0, *hypotheses)
        result = solver.check()
        require(result == expected, name + ' returned ' + str(result))
        results[name] = str(result)
    require((P-1)**2 <= 2**32-1 and LIMIT < 2**31, 'native accumulator range')
    return results


def load_native(tmp):
    src, lib = tmp / 'cert.c', tmp / 'cert.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
    module = ct.CDLL(str(lib))
    small_ptr = ct.POINTER(ct.c_int16)
    for op in (module.direct, module.transformed):
        op.argtypes = [small_ptr]*4 + [ct.c_uint]
        op.restype = ct.c_int
    module.spectrum.argtypes = [small_ptr, ct.POINTER(ct.c_uint16), ct.c_uint]
    module.spectrum.restype = None
    return module


def check_basis(module):
    psi = next(r for r in (pow(i, (P-1)//(2*N), P) for i in range(2, P)) if pow(r, N, P) == P-1)
    roots = [pow(psi, 2*j+1, P) for j in range(N)]
    require(len(set(roots)) == N and all(pow(r, N, P) == P-1 for r in roots), 'negacyclic roots')
    expected = [1]*N
    row, output = Small(), Spectrum()
    for i in range(N):
        row[i] = 1
        module.spectrum(row, output, psi)
        require(list(output) == expected, 'basis column ' + str(i))
        expected = [x*y % P for x,y in zip(expected, roots)]
        row[i] = 0
    return psi


def unpack(raw, bits, signed):
    require(len(raw)*8 == N*bits, 'packed dimension')
    word = int.from_bytes(raw, 'big')
    mask = (1 << bits)-1
    values = [(word >> ((N-1-i)*bits)) & mask for i in range(N)]
    if signed:
        values = [v-(1 << bits) if v >= 1 << (bits-1) else v for v in values]
        require(min(values) > -(1 << (bits-1)), 'noncanonical signed coefficient')
    return values


def ring_product(a, b):
    accum = [0]*(2*N)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            accum[i+j] += x*y
    return [(accum[i]-accum[i+N]) % Q for i in range(N)]


def decode_bound_key(public, secret):
    require(len(public) == 897 and public[0] == 9, 'public framing')
    require(len(secret) == 1281 and secret[0] == 0x59, 'private framing')
    h = unpack(public[1:], 14, False)
    require(max(h) < Q, 'public coefficient range')
    f = unpack(secret[1:385], 6, True)
    g = unpack(secret[385:769], 6, True)
    big_f = unpack(secret[769:], 8, True)
    require(ring_product(h, f) == [x % Q for x in g], 'funded-key binding')
    residues = ring_product(h, big_f)
    big_g = [x-Q if x > Q//2 else x for x in residues]
    require(max(map(abs, big_g)) <= 127, 'reconstructed coefficient range')
    return [f,g,big_f,big_g]


def timed(op, args):
    begin = time.thread_time_ns()
    for _ in range(4):
        require(op(*args) == 1, 'valid key rejected during timing')
    return (time.thread_time_ns()-begin)/4


def exercise(module, psi):
    panels = []
    for fixture in range(4):
        with oqs.Signature('Falcon-padded-512') as signer:
            public = signer.generate_keypair()
            message = b'Sitoshi release preflight fixture ' + bytes([fixture])
            require(signer.verify(message, signer.sign(message), public), 'liboqs fixture signature')
            key = decode_bound_key(public, signer.export_secret_key())
        args = [Small(*row) for row in key] + [psi]
        for op in (module.direct, module.transformed):
            require(op(*args) == 1, 'valid determinant')
        # Both controls preserve h*f=g and h*F=G and all coefficient bounds.
        # Negating F,G gives determinant -q. Zeroing them gives determinant zero.
        for multiplier in (-1, 0):
            bad = args[:2] + [Small(*(multiplier*x for x in row)) for row in key[2:]] + [psi]
            require(module.direct(*bad) == 0 and module.transformed(*bad) == 0, 'invalid determinant accepted')
        direct, ntt, differences = [], [], []
        for trial in range(21):
            if trial % 2:
                b = timed(module.transformed, args)
                a = timed(module.direct, args)
            else:
                a = timed(module.direct, args)
                b = timed(module.transformed, args)
            direct.append(a)
            ntt.append(b)
            differences.append(b-a)
        panels.append({'direct_median_ns': statistics.median(direct), 'ntt_median_ns': statistics.median(ntt), 'paired_ntt_minus_direct_median_ns': statistics.median(differences)})
    return panels


def replay_sr1():
    path = ROOT / 'implementation/formal/release_sr1_folded_coset_certificate_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    decoder = json.JSONDecoder()
    for i, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(run.stdout[i:])
        except ValueError:
            continue
        if obj.get('status') == 'PASS' and obj.get('public_v07_sha256') == PUBLIC_HASH:
            prior = obj.get('prior_replay', {})
            require(prior.get('table_sha256') == TABLE_HASH and prior.get('table_bytes') == 17408, 'SR-1 coordinate table replay')
            require(prior.get('external_slh_formal_exit') == 0, 'external SLH-DSA formal replay')
            rows = obj.get('fold_fixture', [])
            require([r['checked_components'] for r in rows] == [484,480,476,472,444,344,128], 'SR-1 seven-fold fixture replay')
            return {'checked_components': [r['checked_components'] for r in rows], 'coordinate_table_sha256': TABLE_HASH, 'external_slh_formal_exit': 0}
    raise ValueError('prior SR-1 replay produced no matching verification record')


def archive(panels):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    marker = '// release-falcon-restore-ntt-certificate-v1'
    if marker.encode() in original:
        return 'already recorded'
    medians = lambda name: ', '.join(format(row[name], '.2f') for row in panels)
    section = f'''\n{marker}
== Falcon wallet restoration with a 16-bit transform

Turn 1318 measured the complete integer archive preflight on four host fixtures. Its explicit workspace was 3,072 bytes. The new experiment measures one operation within restoration, the exact NTRU determinant check for Falcon-padded-512.

The wallet first checks the archived small polynomials against the independently saved funding key and reconstructs the fourth polynomial from that key. It enforces absolute coefficient limits of 31 for the two small polynomials and 127 for the other two. These checks make every coefficient of the determinant error divisible by 12,289. The transform then checks the same error at all 512 roots of the negacyclic ring modulo 40,961. Z3 confirmed that within the integer error bound of {LIMIT:,}, only zero is divisible by both primes. The native transform matched direct evaluation on every basis vector.

On four fresh host keys, direct multiplication took {medians('direct_median_ns')} ns per call in fixture order. The transform took {medians('ntt_median_ns')} ns. The paired median differences, transform minus direct, were {medians('paired_ntt_minus_direct_median_ns')} ns. Each fixture used 21 paired thread-CPU samples and four calls per sample. Both methods accepted each funded fixture and rejected both determinant controls per fixture. The transform used three 512-element arrays of 16-bit residues. The timings include the Python-to-C call and exclude key decoding, public-key binding and reconstruction. Physical-device latency, total stack use and leakage remain open.
'''
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original + section.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'archive-check.pdf')], cwd=ROOT, check=True)
        require(path.read_bytes() == original, 'archival source changed during verification')
        shutil.copymode(path, candidate)
        os.replace(candidate, path)
    finally:
        if candidate.exists():
            candidate.unlink()
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'published v0.7 digest')
    proofs = prove_bounds()
    with tempfile.TemporaryDirectory() as tmp:
        module = load_native(Path(tmp))
        psi = check_basis(module)
        panels = exercise(module, psi)
    replay = replay_sr1()
    state = archive(panels) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'archive': state, 'public_v07_sha256': PUBLIC_HASH, 'z3_version': z3.get_version_string(), 'proofs': proofs, 'coefficient_error_bound': LIMIT, 'transform_modulus': P, 'primitive_root_order_1024': psi, 'basis_columns': N, 'ntt_explicit_array_bytes': 3*N*ct.sizeof(ct.c_uint16), 'determinant_controls_rejected': 2*len(panels), 'timing_scope': 'host determinant call after independent funded-key binding and reconstruction', 'panels': panels, 'replay': replay}, sort_keys=True))


if __name__ == '__main__':
    main()
