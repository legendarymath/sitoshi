#!/usr/bin/env python3
'''SIT-BIP-0001 W3.1: same-run native measurement of m_h and the W3-d PQ-share test.

0 consensus bytes. W3 (Turn 1871) cited m_h = 9.650 from Turn 1858 and never executed its own
W3-d paired metric. This script replaces that citation with one pinned run that times, in the
same process and in order-balanced interleaved rounds:
  - 1,024 BIP-340 checks (libsecp256k1 via rust-secp256k1 0.29.1; parse + verify, no sighash),
  - the three W1 reference panels: 1,024 ML-DSA-44, 2,306 Falcon-padded-512, 496 SLH-DSA-128s,
  - four mixed blocks B = (the same 1,024 BIP-340 checks) + PQ items, for the W3-d metric
      (t(B) - t(stock subset of B)) / (1.2 * H*_h * W_P / 4,000,000).
H*_h is the largest reference median. m_h = (t_schnorr / 50) / (1.2 * H*_h / 4M).
BIP-340 fixtures come from an independent pure-Python BIP-340 signer and must verify both in
Python and in libsecp256k1. Every panel carries a changed-message negative control.
'''
import collections
import ctypes as ct
import hashlib
import json
import math
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
W3_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0001_w3_pq_share_no_amplification.py'
WU = 4_000_000
R = Fr(6, 5)
G = 50
O_WU = 513  # W3 Part A: weight of a one-check BIP-342 filler transaction
FIX = 16
N_S = 1024
CHARGE = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'SLH-DSA-128s': 6721}
REF = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-128s': 496}
WANT = {'ML-DSA-44': ['MLDSA44'], 'Falcon-padded-512': ['FALCONPADDED512'],
        'SLH-DSA-128s': ['SLHDSAPURESHA2128S', 'SLHDSASHA2128S']}
MIXES = {'mix_ml256': {'ML-DSA-44': 256}, 'mix_fa512': {'Falcon-padded-512': 512},
         'mix_slh64': {'SLH-DSA-128s': 64},
         'mix_all': {'ML-DSA-44': 64, 'Falcon-padded-512': 128, 'SLH-DSA-128s': 32}}
fails, notes = [], []

MANIFEST = '''[package]
name = "sitoshi_w3_panel"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib"]
[dependencies]
secp256k1 = "=0.29.1"
'''

RUST = r'''
use secp256k1::{schnorr::Signature, Message, Secp256k1, VerifyOnly, XOnlyPublicKey};
use std::{ffi::c_void, slice, sync::OnceLock};

fn ctx() -> &'static Secp256k1<VerifyOnly> {
    static CTX: OnceLock<Secp256k1<VerifyOnly>> = OnceLock::new();
    CTX.get_or_init(Secp256k1::verification_only)
}
fn check(row: &[u8]) -> bool {
    let key = match XOnlyPublicKey::from_slice(&row[..32]) { Ok(v) => v, Err(_) => return false };
    let msg = match Message::from_digest_slice(&row[32..64]) { Ok(v) => v, Err(_) => return false };
    let sig = match Signature::from_slice(&row[64..128]) { Ok(v) => v, Err(_) => return false };
    ctx().verify_schnorr(&sig, &msg, &key).is_ok()
}
#[no_mangle]
pub unsafe extern "C" fn schnorr(rows: *const u8, fixtures: usize, checks: usize) -> usize {
    let data = slice::from_raw_parts(rows, fixtures * 128);
    let mut passed = 0;
    for i in 0..checks {
        let j = (i % fixtures) * 128;
        if check(&data[j..j + 128]) { passed += 1; }
    }
    passed
}
type Verify = unsafe extern "C" fn(*const c_void, *const u8, usize, *const u8, usize, *const u8) -> i32;
#[no_mangle]
pub unsafe extern "C" fn pq(f: Verify, alg: *const c_void, data: *const u8, pk: usize,
                            sig: usize, fixtures: usize, checks: usize) -> usize {
    let stride = 32 + pk + sig;
    let mut passed = 0;
    for i in 0..checks {
        let row = data.add(stride * (i % fixtures));
        if f(alg, row, 32, row.add(32 + pk), sig, row.add(32)) == 0 { passed += 1; }
    }
    passed
}
'''


def need(c, m):
    if not c:
        fails.append(m)


def sha(b):
    return hashlib.sha256(b).digest()


def file_sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def flip(data, off):
    return data[:off] + bytes([data[off] ^ 1]) + data[off + 1:]


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


# ---------------------------------------------------------------- independent BIP-340 (pure Python)
P_ = 2 ** 256 - 2 ** 32 - 977
N_ = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GPT = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
       0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P_ == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P_ - 2, P_) % P_
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P_ - 2, P_) % P_
    x = (lam * lam - a[0] - b[0]) % P_
    return (x, (lam * (a[0] - x) - a[1]) % P_)


def pmul(k, pt=GPT):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def th(tag, m):
    t = sha(tag.encode())
    return sha(t + t + m)


def b32(x):
    return x.to_bytes(32, 'big')


def ib(b):
    return int.from_bytes(b, 'big')


def lift_x(x):
    if x >= P_:
        return None
    c = (pow(x, 3, P_) + 7) % P_
    y = pow(c, (P_ + 1) // 4, P_)
    if y * y % P_ != c:
        return None
    return (x, y if y % 2 == 0 else P_ - y)


def sign340(sk, msg, aux):
    d0 = ib(sk)
    if not 1 <= d0 < N_:
        raise RuntimeError('secret key out of range')
    Pp = pmul(d0)
    d = d0 if Pp[1] % 2 == 0 else N_ - d0
    t = b32(d ^ ib(th('BIP0340/aux', aux)))
    k0 = ib(th('BIP0340/nonce', t + b32(Pp[0]) + msg)) % N_
    Rp = pmul(k0)
    k = k0 if Rp[1] % 2 == 0 else N_ - k0
    e = ib(th('BIP0340/challenge', b32(Rp[0]) + b32(Pp[0]) + msg)) % N_
    return b32(Pp[0]), b32(Rp[0]) + b32((k + e * d) % N_)


def verify340(pk, msg, sig):
    Pp = lift_x(ib(pk))
    r, s = ib(sig[:32]), ib(sig[32:])
    if Pp is None or r >= P_ or s >= N_:
        return False
    e = ib(th('BIP0340/challenge', sig[:32] + pk + msg)) % N_
    Rp = padd(pmul(s), pmul(N_ - e, Pp))
    return Rp is not None and Rp[1] % 2 == 0 and Rp[0] == r


# ---------------------------------------------------------------- native build and liboqs plumbing
def mapped(prefix):
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) == 6:
            p = Path(parts[5])
            if p.name.startswith(prefix) and p.is_file():
                return p.resolve()
    raise RuntimeError('no loaded library matching ' + prefix)


def norm(s):
    return re.sub('[^A-Z0-9]', '', s.upper())


def build(tmp):
    src = tmp / 'src'
    src.mkdir()
    (src / 'lib.rs').write_text(RUST)
    (tmp / 'Cargo.toml').write_text(MANIFEST)
    env = dict(os.environ, CARGO_TARGET_DIR=str(tmp / 'target'))
    cmd = ['cargo', 'build', '--offline', '--release', '--manifest-path', str(tmp / 'Cargo.toml')]
    res = subprocess.run(cmd, env=env, timeout=150, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError('cargo build failed: ' + res.stderr[-2500:])
    so = tmp / 'target' / 'release' / 'libsitoshi_w3_panel.so'
    lib = ct.CDLL(str(so))
    lib.schnorr.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_size_t]
    lib.schnorr.restype = ct.c_size_t
    lib.pq.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_size_t, ct.c_size_t]
    lib.pq.restype = ct.c_size_t
    meta = {'secp256k1_crate': '0.29.1', 'cargo_lock': (tmp / 'Cargo.lock').read_text(),
            'rustc': subprocess.check_output(['rustc', '-V'], text=True).strip(),
            'panel_so_sha256': file_sha(so)}
    return lib, meta


def main():
    need(W3_PATH.exists(), 'W3 draft missing')
    with tempfile.TemporaryDirectory(prefix='sitoshi-w31-') as scratch:
        tmp = Path(scratch)
        lib, meta = build(tmp)

        # BIP-340 vector 0 (informational only)
        _, v0 = sign340(b32(3), bytes(32), bytes(32))
        notes.append('BIP-340 vector 0 reproduced by the Python signer: %s' % (v0.hex().upper().startswith('E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215')))

        rows = []
        for k in range(FIX):
            sk = sha(b'sitoshi-w3.1-sk' + bytes([k]))
            msg = sha(b'sitoshi-w3.1-msg' + bytes([k]))
            aux = sha(b'sitoshi-w3.1-aux' + bytes([k]))
            pk, sig = sign340(sk, msg, aux)
            need(verify340(pk, msg, sig), 'python BIP-340 self-verify %d' % k)
            need(not verify340(pk, flip(msg, 0), sig), 'python BIP-340 negative %d' % k)
            rows.append(pk + msg + sig)
        srows = b''.join(rows)
        need(lib.schnorr(srows, FIX, FIX) == FIX, 'libsecp256k1 rejects the Python BIP-340 fixtures')
        need(lib.schnorr(flip(srows, 32), FIX, FIX) == FIX - 1, 'BIP-340 changed-message control')

        import oqs
        enabled = oqs.get_enabled_sig_mechanisms()
        oqs_path = mapped('liboqs.so')
        oq = ct.CDLL(str(oqs_path))
        oq.OQS_SIG_new.argtypes = [ct.c_char_p]
        oq.OQS_SIG_new.restype = ct.c_void_p
        verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
        pqf, fixture_sizes = {}, {}
        for label, keys in WANT.items():
            names = [nm for key in keys for nm in enabled if norm(nm) == key]
            if not names:
                raise RuntimeError('missing stock algorithm ' + label)
            name = names[0]
            alg = oq.OQS_SIG_new(name.encode())
            if not alg:
                raise RuntimeError('OQS_SIG_new ' + name)
            recs = []
            for k in range(FIX):
                msg = sha(name.encode() + bytes([k]))
                with oqs.Signature(name) as signer:
                    pk = signer.generate_keypair()
                    sig = signer.sign(msg)
                    ok = signer.verify(msg, sig, pk)
                if not ok:
                    raise RuntimeError('stock positive fixture ' + name)
                recs.append((msg, pk, sig))
            kl, sl = len(recs[0][1]), len(recs[0][2])
            if any((len(m), len(p), len(s)) != (32, kl, sl) for m, p, s in recs):
                raise RuntimeError('variable record width ' + name)
            blob = b''.join(m + p + s for m, p, s in recs)
            pqf[label] = (alg, blob, kl, sl)
            fixture_sizes[label] = {'liboqs_name': name, 'pk_bytes': kl, 'sig_bytes': sl}
            need(lib.pq(verify, alg, blob, kl, sl, FIX, FIX) == FIX, 'stock positive panel ' + label)
            need(lib.pq(verify, alg, flip(blob, 0), kl, sl, FIX, FIX) == FIX - 1, 'changed-message control ' + label)

        def run_pq(label, count):
            alg, blob, kl, sl = pqf[label]
            return lib.pq(verify, alg, blob, kl, sl, FIX, count)

        tasks = {'schnorr_1024': ((lambda: lib.schnorr(srows, FIX, N_S)), N_S)}
        for label, cnt in REF.items():
            tasks['ref_' + label] = ((lambda l=label, c=cnt: run_pq(l, c)), cnt)
        for mname, comp in MIXES.items():
            def mixed(comp=comp):
                got = lib.schnorr(srows, FIX, N_S)
                for l, c in comp.items():
                    got += run_pq(l, c)
                return got
            tasks[mname] = (mixed, N_S + sum(comp.values()))

        core = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {core})
        for nm, (fn, cnt) in tasks.items():
            for _ in range(2):
                if fn() != cnt:
                    raise RuntimeError('warmup failed ' + nm)

        names = list(tasks)
        n = len(names)
        rounds = []
        for r in range(2 * n):
            base = names if r < n else names[::-1]
            order = base[r % n:] + base[:r % n]
            times = {}
            for nm in order:
                fn, cnt = tasks[nm]
                t0 = time.thread_time_ns()
                got = fn()
                el = time.thread_time_ns() - t0
                if got != cnt or el <= 0:
                    raise RuntimeError('timing validation ' + nm)
                times[nm] = el
            rounds.append({'order': order, 'thread_cpu_ns': times})
        for nm in names:
            pos = collections.Counter(rd['order'].index(nm) for rd in rounds)
            need(pos == dict.fromkeys(range(n), 2), 'order imbalance ' + nm)

    # ---------------------------------------------------------------- analysis
    med = {nm: Fr(statistics.median(rd['thread_cpu_ns'][nm] for rd in rounds)) for nm in names}
    ref_med = {l: med['ref_' + l] for l in REF}
    H = max(ref_med.values())
    H_alg = max(ref_med, key=ref_med.get)
    dP = R * H / WU  # ns per PQ-charged WU at the 1.2x ceiling
    t_s = med['schnorr_1024'] / N_S
    m_h = (t_s / G) / dP
    need(m_h >= 1, 'W3-c host qualification m_h >= 1 fails: %.4f' % float(m_h))
    rho = {l: (ref_med[l] / REF[l]) / (dP * CHARGE[l]) for l in REF}
    need(all(v <= 1 for v in rho.values()), 'reference per-item rate exceeds its cap: %s' % {k: float(v) for k, v in rho.items()})

    mix_out = {}
    for mname, comp in MIXES.items():
        WP = sum(CHARGE[l] * c for l, c in comp.items())
        diffs = [rd['thread_cpu_ns'][mname] - rd['thread_cpu_ns']['schnorr_1024'] for rd in rounds]
        per = [Fr(d) / (dP * WP) for d in diffs]
        mt = statistics.median(per)
        entry = {'composition': comp, 'W_P': WP, 'median_metric': round(float(mt), 6),
                 'max_metric': round(float(max(per)), 6), 'rounds_over_1': sum(1 for p in per if p > 1),
                 'median_pq_share_ns': float(statistics.median(diffs))}
        if len(comp) == 1:
            (l, c), = comp.items()
            paired_item = Fr(statistics.median(diffs)) / c
            entry['paired_ns_per_check'] = round(float(paired_item), 1)
            entry['reference_ns_per_check'] = round(float(ref_med[l] / REF[l]), 1)
        mix_out[mname] = entry
        need(mt <= 1, 'W3-d paired PQ-share metric > 1 for %s: %.6f' % (mname, float(mt)))

    mt_slh = Fr(mix_out['mix_slh64']['median_metric']).limit_denominator(10 ** 9)
    c_crit = mt_slh * CHARGE['SLH-DSA-128s']
    c_mut = math.ceil(c_crit) - 1
    mut_metric = mt_slh * CHARGE['SLH-DSA-128s'] / c_mut if c_mut > 0 else None
    need(mut_metric is not None and mut_metric > 1, 'mutant SLH charge not flagged')

    def z_share(charges):
        s = z3.Solver()
        s.set('timeout', 60000)
        nv = {l: z3.Int('n_' + norm(l)) for l in REF}
        for l in REF:
            s.add(nv[l] >= 0)
        Wp = z3.Sum([nv[l] * charges[l] for l in REF])
        s.add(Wp >= 1, Wp <= WU)
        s.add(z3.Sum([nv[l] * q(ref_med[l] / REF[l]) for l in REF]) > q(dP) * Wp)
        return str(s.check())

    t_slh = ref_med['SLH-DSA-128s'] / REF['SLH-DSA-128s']
    c_mut_ref = math.ceil(t_slh / dP) - 1
    z_base = z_share(CHARGE)
    z_mut = z_share(dict(CHARGE, **{'SLH-DSA-128s': c_mut_ref}))
    need(z_base == 'unsat', 'Z3 W3-b on measured rates: %s' % z_base)
    need(z_mut == 'sat', 'Z3 mutant control: %s' % z_mut)

    slack_H = R * (O_WU + G) / WU
    cpu = next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), 'unknown')
    meta.update({'liboqs': str(oqs_path), 'liboqs_sha256': file_sha(oqs_path), 'w3_sha256': file_sha(W3_PATH),
                 'driver_sha256': file_sha(__file__), 'pinned_cpu': core, 'cpu_model': cpu})
    out = {
        'spec': 'SIT-BIP-0001 W3.1: same-run native m_h and W3-d paired PQ-share panel; 0 consensus bytes',
        'meta': meta, 'fixtures': fixture_sizes,
        'median_thread_cpu_ns': {k: float(v) for k, v in med.items()},
        'Hstar_ms': float(H) / 1e6, 'Hstar_panel': H_alg,
        'schnorr_us_per_check': float(t_s) / 1e3,
        'm_h': round(float(m_h), 4), 'cited_turn_1858_m_h': 9.650,
        'reference_rate_over_cap': {k: round(float(v), 6) for k, v in rho.items()},
        'w3d_mixes': mix_out,
        'slh_threshold_charge_wu': round(float(c_crit), 1), 'slh_mutant_charge_wu': c_mut,
        'slh_mutant_metric': None if mut_metric is None else round(float(mut_metric), 6),
        'z3': {'W3b_measured_rates': z_base, 'mutant_slh_charge_%d' % c_mut_ref: z_mut},
        'W3c_excess_term_Hstar': float(R * max(Fr(0), 1 - m_h)),
        'W3e_slack_Hstar': float(slack_H), 'W3e_slack_ms': float(slack_H * H) / 1e6,
        'rounds': rounds,
        'rule_text': {
            'W3.1-a': 'm_h is measured from BIP-340 verification alone (parse + verify, no sighash) over >= 8 order-balanced interleaved rounds on one pinned core, in the same process as the three W1 reference panels; H*_h = max median of 1,024 ML-DSA-44 / 2,306 Falcon-padded-512 / 496 SLH-DSA-128s.',
            'W3.1-b': 'W3-d is executed on four fixed compositions (256 ML; 512 Falcon; 64 SLH; 64 ML + 128 Falcon + 32 SLH) over 1,024 BIP-340 checks; a host qualifies iff m_h >= 1 and every paired median <= 1.',
            'W3.1-c': 'Replaces the Turn 1858 citation in W3-c/W3-e; W3 rule text and all charges unchanged; 0 consensus bytes.'
        },
        'scope': 'One pinned server core, warm native verification (libsecp256k1 via rust-secp256k1 0.29.1, liboqs C via function pointer). Each panel cycles 16 distinct valid records. Sighash construction, legacy ECDSA and quadratic-sighash worst cases are outside the timers and enter W3-c only through T_stock(4M). No consumer or ARM64 hosts. v0.9 unaffected.',
        'notes': notes, 'fails': fails,
        'status': 'PASS' if not fails else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: W3.1 | H* %.2f ms (%s) | schnorr %.2f us | m_h %.3f (cited 9.650) | W3-d ml %.4f fa %.4f slh %.4f all %.4f | slh mutant %s WU -> %s | z3 %s/%s | %.1f s' % (
        out['status'], out['Hstar_ms'], H_alg, out['schnorr_us_per_check'], float(m_h),
        mix_out['mix_ml256']['median_metric'], mix_out['mix_fa512']['median_metric'],
        mix_out['mix_slh64']['median_metric'], mix_out['mix_all']['median_metric'],
        c_mut, out['slh_mutant_metric'], z_base, z_mut, out['runtime_s']))
    sys.exit(0 if not fails else 1)


if __name__ == '__main__':
    main()
