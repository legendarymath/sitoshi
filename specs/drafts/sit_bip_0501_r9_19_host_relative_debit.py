#!/usr/bin/env python3
'''SIT-BIP-0501 R9.19: host-relative debit pricing for the SR-1H leaf PRG.

R9.18-a sets D = R9.13 D(t) on the worst qualified host, but D(t) divides by the
reference honest block work P = 209.77 ms measured on the x86 reference host. A
keystream time measured on another board (the T-118 shards) is in that board's
milliseconds, so plugging it into D(t) mixes units:
  * a uniformly slower board (Cortex-A72 class) inflates t and can push D past a
    whole block, although its own honest block work is slower by the same factor;
  * a faster board whose SIMD is weak relative to its scalar core can get a D below
    what keeps that board's own block within 1.2x its own honest work.
R9.19 (no wire byte, tree count, envelope, carrier-class or R9.17 change):
  R9.19-a  Each host h reports, on one pinned core, the ChaCha12 keystream time X_h for
           the frozen 115,060,080-byte volume and two honest-work kernels: OpenSSL
           secp256k1 ECDSA verify and SHA-256 over 16 MiB.
  R9.19-b  s_h = min(sha_h / sha_ref, ecdsa_h / ecdsa_ref)   (least credit wins)
           X^_h = X_h / s_h ;  t^_h = T_R916 + max(0, X^_h - X_aesni_ref)
  R9.19-c  D = max over qualified REAL hosts of D(t^_h), never below the R9.18 recorded
           1,280,000 WU until real T-119 shards are ingested.
Assumption A1 (closed only by G4 on ARM): on host h the non-PRG receiver work and honest
block work both slow by some s_P >= s_h. Under A1 the Z3 lemma shows t_h/P_h <= t^_h/P,
so a debit priced from t^_h keeps every host's own block within 1.2x its honest work.
Synthetic hosts S1-S3 are exact scaled copies of the measured reference profile used to
exercise the formula; they are not measurements of any board.
Usage: python3 <this>                 full gate on the x86-64 reference host
       python3 <this> --host-profile  one-host profile for the T-119 bounty (any Linux)
'''
import ctypes as ct
import importlib.util
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

R918 = Path(__file__).resolve().parent / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'
_spec = importlib.util.spec_from_file_location('r918', str(R918))
R = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(R)

BLOCK_WU, GRID_WU = R.BLOCK_WU, R.GRID_WU
P_MS, T_R916 = R.P_MS, R.T_R916
D_R918 = 1_280_000
ROUNDS, TRIALS = 3, 5
SHA_LEN, SHA_REPS = 65536, 256
EC_REPS = 1000

HONEST_SRC = r'''
#include <openssl/sha.h>
#include <openssl/ec.h>
#include <openssl/ecdsa.h>
#include <openssl/obj_mac.h>
static EC_KEY *HK; static ECDSA_SIG *HS; static uint8_t HD[32];
int honest_setup(void){
  HK=EC_KEY_new_by_curve_name(NID_secp256k1);
  if(!HK||EC_KEY_generate_key(HK)!=1) return 1;
  for(int i=0;i<32;i++) HD[i]=(uint8_t)(i*7+1);
  HS=ECDSA_do_sign(HD,32,HK);
  return HS?0:2;
}
int honest_reject(void){
  uint8_t d[32]; memcpy(d,HD,32); d[0]^=1;
  return ECDSA_do_verify(d,32,HS,HK);
}
long long ecdsa_kernel(int reps,int *ok){
  int k=0; long long t0=tns();
  for(int i=0;i<reps;i++) k+=(ECDSA_do_verify(HD,32,HS,HK)==1);
  long long el=tns()-t0; *ok=k; return el;
}
long long sha_kernel(const uint8_t *buf,size_t len,int reps,uint8_t *out){
  uint8_t h[32]; memset(h,0,32); long long t0=tns();
  for(int i=0;i<reps;i++){ uint8_t t[32]; SHA256(buf,len,t); for(int j=0;j<32;j++) h[j]^=t[j]; }
  long long el=tns()-t0; memcpy(out,h,32); return el;
}
'''


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def fr(x):
    return Fr(x).limit_denominator(10 ** 6)


def build(tmp, flags):
    c = tmp / 'r919.c'
    c.write_text(R.chacha_src() + R.AES_SRC + HONEST_SRC)
    so = tmp / 'r919.so'
    subprocess.run(['gcc', *flags, '-fPIC', '-shared', '-Wno-deprecated-declarations', str(c), '-o', str(so),
                    '-lcrypto'], check=True)
    lib = R.bind(ct.CDLL(str(so)))
    lib.honest_setup.argtypes = []
    lib.honest_setup.restype = ct.c_int
    lib.honest_reject.argtypes = []
    lib.honest_reject.restype = ct.c_int
    lib.ecdsa_kernel.argtypes = [ct.c_int, ct.POINTER(ct.c_int)]
    lib.ecdsa_kernel.restype = ct.c_longlong
    lib.sha_kernel.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int, ct.c_void_p]
    lib.sha_kernel.restype = ct.c_longlong
    return lib


def profile(lib):
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'affinity')
    require(lib.honest_setup() == 0, 'ECDSA setup failed')
    require(lib.honest_reject() == 0, 'ECDSA accepted a changed digest')
    rng = random.Random(1)
    seeds = rng.randbytes(16 * R.LEAVES)
    salt = bytes(range(16))
    buf = ct.create_string_buffer(R.ROW)
    acc = ct.c_uint64()
    shabuf = ct.create_string_buffer(rng.randbytes(SHA_LEN), SHA_LEN)
    hout = ct.create_string_buffer(32)
    okc = ct.c_int()

    def aes():
        ns = lib.aes_expand(seeds, salt, R.LEAVES, R.ROW, buf, ct.byref(acc))
        require(ns > 0, 'aes expand failed')
        return ns / 1e6

    def chacha(lanes):
        def f():
            ns = lib.chacha_expand(lanes, 12, seeds, salt, R.LEAVES, R.ROW, buf, ct.byref(acc))
            require(ns > 0, 'chacha expand failed')
            return ns / 1e6
        return f

    def sha():
        ns = lib.sha_kernel(shabuf, SHA_LEN, SHA_REPS, hout)
        require(ns > 0, 'sha kernel failed')
        return ns / 1e6

    def ec():
        ns = lib.ecdsa_kernel(EC_REPS, ct.byref(okc))
        require(ns > 0 and okc.value == EC_REPS, 'ECDSA verify count %d' % okc.value)
        return ns / 1e3 / EC_REPS

    kern = [('aes128ctr_ms', aes), ('chacha12_l4_ms', chacha(4)), ('chacha12_l8_ms', chacha(8)),
            ('sha256_16mib_ms', sha), ('ecdsa_verify_us', ec)]
    for _, f in kern:
        f()
    raw = {k: [] for k, _ in kern}
    for r in range(ROUNDS * TRIALS):
        j = r % len(kern)
        for k, f in kern[j:] + kern[:j]:
            raw[k].append(f())
    med = {k: statistics.median(v) for k, v in raw.items()}
    spread = {k: round(max(v) / min(v), 4) for k, v in raw.items()}
    return core, med, spread


def mix_exceeds(d, t, p):
    if d is None:
        return 'no_fit'
    s = z3.Solver()
    n, w = z3.Int('n'), z3.Real('w')
    tq = z3.Q(t.numerator, t.denominator)
    pq = z3.Q(p.numerator, p.denominator)
    s.add(n >= 0, w >= 0, n * d + w <= BLOCK_WU)
    s.add(z3.ToReal(n) * tq + z3.Q(6, 5) * pq * w / BLOCK_WU > z3.Q(6, 5) * pq)
    return str(s.check())


def host_row(prof, ref, a_ref, synthetic):
    s_sha = prof['sha256_16mib_ms'] / ref['sha256_16mib_ms']
    s_ec = prof['ecdsa_verify_us'] / ref['ecdsa_verify_us']
    s = min(s_sha, s_ec)
    x = min(prof['chacha12_l4_ms'], prof['chacha12_l8_ms'])
    rest = T_R916 - a_ref
    t_abs = T_R916 + max(Fr(0), x - a_ref)
    x_hat = x / s
    t_hat = T_R916 + max(Fr(0), x_hat - a_ref)
    d_abs, d_norm = R.debit(t_abs), R.debit(t_hat)
    t_host = s * rest + x
    p_host = s * P_MS
    return {
        'synthetic': synthetic,
        's_sha': round(float(s_sha), 4), 's_ecdsa': round(float(s_ec), 4), 's_h': round(float(s), 4),
        'x_ms': round(float(x), 4), 'x_hat_ms': round(float(x_hat), 4),
        't_abs_ms': round(float(t_abs), 4), 't_hat_ms': round(float(t_hat), 4),
        'd_abs_wu': d_abs, 'd_norm_wu': d_norm,
        'proofs_abs': (BLOCK_WU // d_abs) if d_abs else 0,
        'proofs_norm': (BLOCK_WU // d_norm) if d_norm else 0,
        'host_true_t_ms_A1': round(float(t_host), 4), 'host_P_ms_A1': round(float(p_host), 4),
        'mix_abs_on_host': mix_exceeds(d_abs, t_host, p_host),
        'mix_norm_on_host': mix_exceeds(d_norm, t_host, p_host),
    }


def lemmas():
    sP, sh, rest, X = z3.Reals('sP sh rest X')
    a = z3.Solver()
    a.add(sh > 0, sP >= sh, rest >= 0, X >= 0)
    a.add(sh * (sP * rest + X) > sP * (sh * rest + X))
    b = z3.Solver()
    b.add(sh > 0, sh < 1, sP == sh, rest >= 0, X > 0)
    b.add(sh * rest + X > sh * (rest + X))
    return {'normalized_ratio_below_host_truth_under_A1': str(a.check()),
            'absolute_rule_underprices_some_fast_host': str(b.check())}


def main():
    T0 = time.time()
    require(sys.platform.startswith('linux'), 'Linux required')
    arch, flags = R.arch_flags()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        lib = build(tmp, flags)
        asm = R.asm_scan(tmp, flags)
        require(not asm['aes'] and not asm['pshufb'] and not asm['ymm'] and not asm['zmm'],
                'ChaCha kernel uses non-baseline instructions: %s' % asm)
        require(asm['paddd'] or asm['neon_add'], 'ChaCha kernel not vectorised: %s' % asm)
        kat = R.kats(lib)
        core, prof, spread = profile(lib)

    if '--host-profile' in sys.argv:
        print(json.dumps({'mode': 'host_profile', 'rule': 'SIT-BIP-0501 R9.19', 'arch': arch, 'flags': flags,
                          'pinned_cpu': core, 'keystream_bytes': R.VOL, 'sha_bytes': SHA_LEN * SHA_REPS,
                          'ecdsa_reps': EC_REPS, 'median': {k: round(v, 4) for k, v in prof.items()},
                          'max_over_min': spread, 'kat': kat, 'asm': asm, 'status': 'PASS',
                          'runtime_s': round(time.time() - T0, 2)}, indent=1))
        return

    require(arch == 'x86_64', 'reference gate runs on the x86-64 reference host')
    ref = {k: fr(v) for k, v in prof.items()}
    a_ref = ref['aes128ctr_ms']
    require(T_R916 - a_ref > 0, 'AES-NI keystream exceeds the R9.16 proof estimate')
    synth = {'S1_balanced_slow_4x': (Fr(4), Fr(4), Fr(4)),
             'S2_no_sha_ext_prg_lags': (Fr(8), Fr(2), Fr(3)),
             'S3_fast_core_weak_simd': (Fr(1, 2), Fr(1, 2), Fr(4, 5))}
    rows = {'REF_measured': host_row(ref, ref, a_ref, False)}
    for name, (ssha, sec, sprg) in synth.items():
        p = {'sha256_16mib_ms': ref['sha256_16mib_ms'] * ssha, 'ecdsa_verify_us': ref['ecdsa_verify_us'] * sec,
             'chacha12_l4_ms': ref['chacha12_l4_ms'] * sprg, 'chacha12_l8_ms': ref['chacha12_l8_ms'] * sprg,
             'aes128ctr_ms': ref['aes128ctr_ms'] * sprg}
        rows[name] = host_row(p, ref, a_ref, True)

    r0, s1, s2, s3 = rows['REF_measured'], rows['S1_balanced_slow_4x'], rows['S2_no_sha_ext_prg_lags'], rows['S3_fast_core_weak_simd']
    require(r0['d_norm_wu'] is not None, 'reference host does not fit a block')
    require(r0['d_norm_wu'] == r0['d_abs_wu'], 'reference host: normalized and absolute must agree at s=1')
    require(s1['d_norm_wu'] == r0['d_norm_wu'], 'balanced slow host must price like the reference')
    require(s1['d_abs_wu'] is None or s1['d_abs_wu'] > s1['d_norm_wu'], 'absolute rule should overcharge S1')
    require(s2['d_norm_wu'] is not None and s2['d_norm_wu'] >= r0['d_norm_wu'], 'lagging PRG must not lower D')
    require(s3['mix_abs_on_host'] == 'sat', 'expected absolute rule to break S3 at 1.2x')
    for k, r in rows.items():
        if r['d_norm_wu']:
            require(r['mix_norm_on_host'] == 'unsat', 'normalized D exceeds 1.2x on ' + k)
    lem = lemmas()
    require(lem['normalized_ratio_below_host_truth_under_A1'] == 'unsat', 'A1 lemma failed')
    require(lem['absolute_rule_underprices_some_fast_host'] == 'sat', 'absolute counterexample lemma failed')
    adopted = max(r0['d_norm_wu'], D_R918)

    out = {
        'rule': 'SIT-BIP-0501 R9.19: host-relative debit pricing (X^_h = X_h / min(s_sha, s_ecdsa))',
        'responds_to': 'R9.18-a unit mismatch; Red-Team SR1-F50 G2 path',
        'reference_profile_median': {k: round(v, 4) for k, v in prof.items()},
        'reference_max_over_min': spread,
        'kat': kat, 'asm_scan_chacha_kernel': asm,
        'rows': rows,
        'lemmas': lem,
        'adopted_d_wu': adopted,
        'adopted_proofs_per_block': BLOCK_WU // adopted,
        'rule_text': {
            'R9.19-a': 'Each qualified host reports pinned one-core medians: ChaCha12 keystream (115,060,080 B), OpenSSL secp256k1 ECDSA verify, SHA-256 over 16 MiB (--host-profile).',
            'R9.19-b': 's_h = min(sha_h/sha_ref, ecdsa_h/ecdsa_ref); t^_h = T_R916 + max(0, X_h/s_h - X_aesni_ref).',
            'R9.19-c': 'D = max over qualified real hosts of R9.13 D(t^_h), floor 1,280,000 WU (R9.18) until T-119 shards are ingested. No further Architect revision; D changes only mechanically.',
            'unchanged': 'tau=16, width 225,601, E=453,891 B, ChaCha12 leaf PRG, carrier class (<=23 claims), R9.17 W_charged = W_tx + p*(max(E,D)-E).'},
        'assumption_A1': 'Non-PRG receiver work and honest block work on host h slow by s_P >= s_h. Closed by G4: full tau=16 receiver timed on real ARM64.',
        'gates': ['T-119 shards (--host-profile) on Cortex-A72, Cortex-A76, Apple M (Linux), RISC-V; T-118 PRG-only shards are not usable alone',
                  'G4 full receiver on ARM64 to discharge A1', 'F36 independent end-to-end verifier still open'],
        'scope': 'Reference host measured on one pinned core; S1-S3 are exact scaled copies of that profile, not board measurements. No bitcoind. The debit is block space paid to miners, not a burn. v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: R9.19 ref D_norm %d (adopted %d) | S1 abs %s norm %d | S2 norm %d | S3 abs mix %s norm mix %s | lemmas %s' % (
        r0['d_norm_wu'], adopted, s1['d_abs_wu'], s1['d_norm_wu'], s2['d_norm_wu'],
        s3['mix_abs_on_host'], s3['mix_norm_on_host'], lem))


if __name__ == '__main__':
    main()
