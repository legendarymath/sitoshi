#!/usr/bin/env python3
"""Red-Team SIT-BIP-0001 W2-F1: stock BIP-342/BIP-141 blocks versus W2's 1-WU legacy cap.

W2 (Turn 1853) caps one legacy WU at 1.2*H*/4,000,000 of same-run H* and marks that cap as an
assumption. Its Z3 lemma and the live T-005B admission rule rely on it. BIP-342 allows one
BIP-340 check per 50 WU of witness (budget = 50 + witness size, 50 per check), and BIP-141
allows 80,000 sigop-cost of P2WSH ECDSA checks at about 4.7 WU each. No Sitoshi draft changes either.

A. Native libsecp256k1 timer (rust-secp256k1 =0.29.1, the Turn 1819 pin) for BIP-340 and ECDSA
   verification on one pinned core, interleaved with W1 H* (stock liboqs ML-DSA-44,
   Falcon-padded-512, SLH-DSA-128s, as in W2 Part C) in the same run.
B. Two consensus-valid block layouts counted byte by byte: pure BIP-342 (annex padding), and
   P2WSH ECDSA at the sigop limit with BIP-342 in the remaining weight.
C. Z3: (1) W2 items plus a measured BIP-342 item admit a block above 1.2*H*;
   (2) W2 restricted to PQ items stays <= 1.2*H* x W_PQ/4M;
   (3) PQ items at W2 caps cannot raise the stock worst case while their WU density is below
   the measured BIP-342 density, and a PQ density 0.1% above it can.
Signature caches are ignored (fresh block). Sighash, annex and tapleaf hashing are not timed,
and Python call overhead inflates H*. Both favour W2. v0.9 unaffected.
"""
import json, os, sys, time, shutil, statistics, subprocess, tempfile, hashlib, platform, warnings
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
WU = 4_000_000
R = Fr(6, 5)
D, SKEL = 1_280_000, 533
H_COUNTS = {'ml_dsa_44': 1024, 'falcon_padded_512': 2306, 'slh_dsa_128s': 496}
OQS_N = {'ml_dsa_44': 1024, 'falcon_padded_512': 1024, 'slh_dsa_128s': 248}
TRIALS, N_EC, KEYS = 5, 1500, 64
RESERVE_WU = 1600  # header 320 WU + coinbase with witness commitment (Turn 1846: 800 WU coinbase-only block)
SIGOPS = 80_000
W2_ITEMS = {'ml_dsa_44': (3256, 3256), 'falcon_padded_512': (1446, 1446), 'slh_dsa_128s': (6721, 6721),
            'fe1_0xc4': (1591, 1591), 'sr1h_claim_or_chain': (1664, 1664),
            'sr1h_envelope': (D + SKEL, D), 'legacy_wu': (1, 1)}
PQ = [k for k in W2_ITEMS if k != 'legacy_wu']
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def varint(n):
    return 1 if n < 253 else 3 if n <= 0xFFFF else 5 if n <= 0xFFFFFFFF else 9


def q(f):
    f = Fr(f)
    return z3.Q(f.numerator, f.denominator)


def frac(x):
    return Fr(x).limit_denominator(10 ** 12)


MANIFEST = '''[package]
name = "w2f1_ec_timer"
version = "0.1.0"
edition = "2021"

[dependencies]
secp256k1 = { version = "=0.29.1", default-features = false, features = ["std"] }
sha2 = "=0.10.9"
libc = "0.2"
'''

RUST = r'''use secp256k1::{Keypair, Message, PublicKey, Secp256k1, SecretKey};
use sha2::{Digest, Sha256};
use std::{env, hint::black_box};

fn cpu_ns() -> i64 {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    let rc = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) };
    assert_eq!(rc, 0);
    ts.tv_sec as i64 * 1_000_000_000 + ts.tv_nsec as i64
}

fn digest(label: &str, i: usize) -> [u8; 32] {
    Sha256::digest(format!("W2-F1 {} {}", label, i).as_bytes()).into()
}

fn main() {
    let a: Vec<String> = env::args().collect();
    assert_eq!(a.len(), 4);
    let n: usize = a[1].parse().unwrap();
    let keys: usize = a[2].parse().unwrap();
    let order: usize = a[3].parse().unwrap();
    let ctx = Secp256k1::new();
    let mut sch = Vec::with_capacity(keys);
    let mut ecd = Vec::with_capacity(keys);
    for i in 0..keys {
        let sk = SecretKey::from_slice(&digest("key", i)).expect("key");
        let m = digest("sighash", i);
        let msg = Message::from_digest(m);
        let kp = Keypair::from_secret_key(&ctx, &sk);
        let (xo, _parity) = kp.x_only_public_key();
        let ss = ctx.sign_schnorr_no_aux_rand(&msg, &kp);
        let pk = PublicKey::from_secret_key(&ctx, &sk);
        let es = ctx.sign_ecdsa(&msg, &sk);
        let mut bad = m;
        bad[0] ^= 1;
        let badmsg = Message::from_digest(bad);
        assert!(ctx.verify_schnorr(&ss, &msg, &xo).is_ok());
        assert!(ctx.verify_schnorr(&ss, &badmsg, &xo).is_err());
        assert!(ctx.verify_ecdsa(&msg, &es, &pk).is_ok());
        assert!(ctx.verify_ecdsa(&badmsg, &es, &pk).is_err());
        sch.push((ss, msg, xo));
        ecd.push((es, msg, pk));
    }
    let run_s = || {
        let t0 = cpu_ns();
        let mut ok = true;
        for i in 0..n {
            let (s, m, x) = &sch[i % keys];
            ok &= ctx.verify_schnorr(black_box(s), black_box(m), black_box(x)).is_ok();
        }
        let e = cpu_ns() - t0;
        assert!(black_box(ok) && e > 0);
        e
    };
    let run_e = || {
        let t0 = cpu_ns();
        let mut ok = true;
        for i in 0..n {
            let (s, m, p) = &ecd[i % keys];
            ok &= ctx.verify_ecdsa(black_box(m), black_box(s), black_box(p)).is_ok();
        }
        let e = cpu_ns() - t0;
        assert!(black_box(ok) && e > 0);
        e
    };
    let (s_ns, e_ns) = if order % 2 == 0 {
        let s = run_s();
        (s, run_e())
    } else {
        let e = run_e();
        (run_s(), e)
    };
    println!("schnorr,{}", s_ns);
    println!("ecdsa,{}", e_ns);
}
'''


def build_native(tmp):
    if not shutil.which('cargo'):
        return None, 'cargo missing'
    (tmp / 'src').mkdir()
    (tmp / 'Cargo.toml').write_text(MANIFEST)
    (tmp / 'src' / 'main.rs').write_text(RUST)
    env = {**os.environ, 'CARGO_TARGET_DIR': str(tmp / 'target')}
    cmd = ['cargo', 'build', '--release', '--jobs', '4']
    try:
        r = subprocess.run(cmd + ['--offline'], cwd=tmp, env=env, capture_output=True, text=True, timeout=150)
        if r.returncode:
            r = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True, timeout=150)
            if r.returncode:
                return None, r.stderr[-1200:]
    except subprocess.TimeoutExpired as e:
        return None, 'cargo timeout: %s' % e
    return tmp / 'target' / 'release' / 'w2f1_ec_timer', None


def native_trial(binary, order):
    out = subprocess.check_output([str(binary), str(N_EC), str(KEYS), str(order)], text=True, timeout=120)
    vals = {}
    for line in out.split():
        k, v = line.split(',')
        vals[k] = int(v) / N_EC
    need(set(vals) == {'schnorr', 'ecdsa'}, 'native output keys')
    return vals


def cc_setup():
    from coincurve import PrivateKey, PublicKey, PublicKeyXOnly
    fx = []
    for i in range(KEYS):
        d = hashlib.sha256(b'W2-F1 key %d' % i).digest()
        m = hashlib.sha256(b'W2-F1 sighash %d' % i).digest()
        sk = PrivateKey(d)
        xo = PublicKeyXOnly.from_secret(d)
        ss = sk.sign_schnorr(m)
        es = sk.sign(m, hasher=None)
        pk = PublicKey.from_secret(d)
        bad = bytes([m[0] ^ 1]) + m[1:]
        need(xo.verify(ss, m) and not xo.verify(ss, bad), 'coincurve schnorr control')
        need(pk.verify(es, m, hasher=None) and not pk.verify(es, bad, hasher=None), 'coincurve ecdsa control')
        fx.append((ss, es, m, xo, pk))
    return fx


def cc_trial(fx, order):
    def run(which):
        t0 = time.thread_time_ns()
        ok = True
        for i in range(N_EC):
            ss, es, m, xo, pk = fx[i % KEYS]
            ok &= xo.verify(ss, m) if which == 's' else pk.verify(es, m, hasher=None)
        need(ok, 'coincurve verify')
        return (time.thread_time_ns() - t0) / N_EC
    if order % 2 == 0:
        s = run('s')
        return {'schnorr': s, 'ecdsa': run('e')}
    e = run('e')
    return {'schnorr': run('s'), 'ecdsa': e}


def oqs_setup():
    warnings.filterwarnings('ignore')
    import oqs
    enabled = list(oqs.get_enabled_sig_mechanisms())

    def pick(cands, fuzzy):
        for c in cands:
            if c in enabled:
                return c
        for e in enabled:
            u = e.upper()
            if all(f in u for f in fuzzy) and 'PREHASH' not in u and 'SHAKE' not in u:
                return e
        return None
    algs = {'ml_dsa_44': pick(['ML-DSA-44'], ['ML', 'DSA', '44']),
            'falcon_padded_512': pick(['Falcon-padded-512'], ['FALCON', 'PADDED', '512']),
            'slh_dsa_128s': pick(['SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'],
                                 ['SHA2', '128S'])}
    if None in algs.values():
        raise RuntimeError('missing mechanism: %s' % algs)
    fixtures = {}
    for k, a in algs.items():
        fx = []
        for i in range(4 if k == 'slh_dsa_128s' else 16):
            with oqs.Signature(a) as s:
                pk = s.generate_keypair()
                msg = b'W2-F1-%s-%d' % (k.encode(), i)
                fx.append((msg, s.sign(msg), pk))
        fixtures[k] = fx
    return algs, fixtures, {k: oqs.Signature(a) for k, a in algs.items()}


def oqs_trial(fixtures, vers):
    per = {}
    for k in H_COUNTS:
        fx, v, n = fixtures[k], vers[k], OQS_N[k]
        t0 = time.thread_time_ns()
        ok = True
        for i in range(n):
            m, sg, pk = fx[i % len(fx)]
            ok &= v.verify(m, sg, pk)
        per[k] = (time.thread_time_ns() - t0) / n
        need(ok, 'oqs verify failed %s' % k)
    return per


def ecdsa_layout():
    checks = 100
    script = 2 * (checks - 1) + 1          # (OP_2DUP OP_CHECKSIGVERIFY) x99, OP_CHECKSIG
    nonpush = 2 * (checks - 1) + 1
    need(nonpush <= 201, 'P2WSH non-push opcode limit')
    wit = 1 + (1 + 72) + (1 + 33) + varint(script) + script
    n_in = SIGOPS // checks                 # witness sigop cost 1 per CHECKSIG(VERIFY)
    stripped = 4 + varint(n_in) + 41 * n_in + 1 + 43 + 4
    wu = 4 * stripped + 2 + n_in * wit
    return {'checks': n_in * checks, 'inputs': n_in, 'script_bytes': script, 'witness_per_input': wit, 'wu': wu}


def tap_wit(k):
    s = 2 * k - 1                           # (OP_2DUP OP_CHECKSIGVERIFY) x(k-1), OP_CHECKSIG
    base = 1 + (1 + 64) + (1 + 32) + varint(s) + s + (1 + 33)
    need_w = 50 * k - 50
    if base >= need_w:
        return base, 0
    deficit = need_w - base
    L = max(1, deficit - 9)
    while varint(L) + L < deficit:
        L += 1
    return base + varint(L) + L, L


def tap_layout(avail):
    def fit(k):
        return 4 * 94 + 2 + tap_wit(k)[0] <= avail
    need(fit(1), 'tap layout: one check must fit')
    lo, hi = 1, 200_000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if fit(mid):
            lo = mid
        else:
            hi = mid - 1
    wit, L = tap_wit(lo)
    need(50 * lo <= 50 + wit, 'BIP-342 validation budget')
    return {'checks': lo, 'script_bytes': 2 * lo - 1, 'annex_len': L, 'wu': 4 * 94 + 2 + wit}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    algs, fixtures, vers = oqs_setup()
    backend = 'rust-secp256k1 =0.29.1 (bundled libsecp256k1), CLOCK_THREAD_CPUTIME_ID'
    trials = []
    with tempfile.TemporaryDirectory(prefix='w2f1_') as td:
        binary, err = build_native(Path(td))
        cc = None
        if binary is None:
            notes.append('native build failed, coincurve fallback: %s' % err)
            cc = cc_setup()
            backend = 'coincurve (libsecp256k1 via Python; call overhead inflates EC time slightly)'
        for t in range(TRIALS):
            def ec():
                return native_trial(binary, t) if binary else cc_trial(cc, t)
            if t % 2 == 0:
                e = ec()
                per = oqs_trial(fixtures, vers)
            else:
                per = oqs_trial(fixtures, vers)
                e = ec()
            H = max(per[k] * H_COUNTS[k] for k in per)
            trials.append({'schnorr_ns': round(e['schnorr'], 1), 'ecdsa_ns': round(e['ecdsa'], 1),
                           'oqs_per_check_ns': {k: round(v, 1) for k, v in per.items()},
                           'Hstar_ns': H, 'Hstar_ms': round(H / 1e6, 3),
                           'r_s': e['schnorr'] / H, 'r_e': e['ecdsa'] / H})

    r_s = frac(statistics.median(tr['r_s'] for tr in trials))
    r_e = frac(statistics.median(tr['r_e'] for tr in trials))
    r_s_min = frac(min(tr['r_s'] for tr in trials))
    r_e_min = frac(min(tr['r_e'] for tr in trials))
    H_med = statistics.median(tr['Hstar_ms'] for tr in trials)

    eco = ecdsa_layout()
    tapA = tap_layout(WU - RESERVE_WU)
    tapB = tap_layout(WU - RESERVE_WU - eco['wu'])
    need(RESERVE_WU + tapA['wu'] <= WU and RESERVE_WU + eco['wu'] + tapB['wu'] <= WU, 'layout weight')

    def ratios(rs, re_):
        return {'pure_bip342': float(tapA['checks'] * rs),
                'p2wsh_ecdsa_plus_bip342': float(eco['checks'] * re_ + tapB['checks'] * rs)}
    block_med, block_min = ratios(r_s, r_e), ratios(r_s_min, r_e_min)

    cap_per_wu = R / WU
    c_s = Fr(tapA['wu'], tapA['checks'])
    c_e = Fr(eco['wu'], eco['checks'])
    d_s, d_e = r_s / c_s, r_e / c_e
    over_cap = {'bip342_per_wu_over_w2_legacy_cap': float(d_s / cap_per_wu),
                'p2wsh_ecdsa_per_wu_over_w2_legacy_cap': float(d_e / cap_per_wu),
                'bip342_min_trial_over_cap': float((r_s_min / c_s) / cap_per_wu)}
    confirmed = over_cap['bip342_min_trial_over_cap'] > 1 and block_min['pure_bip342'] > 1.2

    # Z1: W2 item set plus measured BIP-342 item
    s1 = z3.Solver()
    names = list(W2_ITEMS) + ['bip342_check']
    n1 = {k: z3.Int('n_' + k) for k in names}
    C1 = {k: Fr(v[0]) for k, v in W2_ITEMS.items()}
    C1['bip342_check'] = c_s
    cap1 = {k: R * v[1] / WU for k, v in W2_ITEMS.items()}
    cap1['bip342_check'] = r_s
    for k in names:
        s1.add(n1[k] >= 0)
    s1.add(z3.Sum([n1[k] * q(C1[k]) for k in names]) <= WU)
    s1.add(z3.Sum([n1[k] * q(cap1[k]) for k in names]) > q(R))
    z1 = str(s1.check())
    z1_wit = None
    if z1 == 'sat':
        m = s1.model()
        z1_wit = {k: m[n1[k]].as_long() for k in names if m[n1[k]].as_long()}
    need(z1 == ('sat' if float(tapA['checks'] * r_s) > 1.2 else z1), 'Z1 inconsistent with layout arithmetic')

    # Z2: W2 restricted to PQ items: time <= 1.2 * W_PQ / 4M
    s2 = z3.Solver()
    n2 = {k: z3.Int('m_' + k) for k in PQ}
    for k in PQ:
        s2.add(n2[k] >= 0)
    W_pq = z3.Sum([n2[k] * W2_ITEMS[k][0] for k in PQ])
    s2.add(W_pq <= WU)
    s2.add(z3.Sum([n2[k] * q(R * W2_ITEMS[k][1] / WU) for k in PQ]) > q(R / WU) * W_pq)
    z2 = str(s2.check())
    need(z2 == 'unsat', 'Z2 PQ-only lemma expected unsat, got %s' % z2)

    # Z3: stock optimum (LP) + PQ items at W2 caps
    if d_e >= d_s:
        ne = min(Fr(SIGOPS), WU / c_e)
        t_lp = ne * r_e + (WU - ne * c_e) * d_s
    else:
        t_lp = WU * d_s

    def combined(override=None):
        s = z3.Solver()
        ne_, ns_ = z3.Real('ne'), z3.Real('ns')
        n = {k: z3.Real('p_' + k) for k in PQ}
        capd = {k: R * W2_ITEMS[k][1] / WU for k in PQ}
        if override:
            capd.update(override)
        s.add(ne_ >= 0, ns_ >= 0, ne_ <= SIGOPS, *[n[k] >= 0 for k in PQ])
        s.add(ne_ * q(c_e) + ns_ * q(c_s) + z3.Sum([n[k] * W2_ITEMS[k][0] for k in PQ]) <= WU)
        s.add(ne_ * q(r_e) + ns_ * q(r_s) + z3.Sum([n[k] * q(capd[k]) for k in PQ]) > q(t_lp))
        return str(s.check())
    pq_max_density = max(R * W2_ITEMS[k][1] / WU / W2_ITEMS[k][0] for k in PQ)
    z3a = combined()
    need(z3a == ('unsat' if pq_max_density <= d_s else 'sat'), 'Z3 combined inconsistent with densities')
    z3b = combined({'ml_dsa_44': d_s * Fr(1001, 1000) * 3256})
    need(z3b == 'sat', 'Z3 tightness expected sat, got %s' % z3b)

    out = {
        'spec': 'Red-Team W2-F1 vs SIT-BIP-0001 W2 legacy_wu cap and T-005B admission rule',
        'backend': backend, 'cpu': cpu, 'host': platform.machine(),
        'oqs_mechanisms': algs, 'trials': trials,
        'median': {'Hstar_ms': H_med, 'schnorr_us': statistics.median(tr['schnorr_ns'] for tr in trials) / 1e3,
                   'ecdsa_us': statistics.median(tr['ecdsa_ns'] for tr in trials) / 1e3,
                   'r_s': float(r_s), 'r_e': float(r_e)},
        'w2_legacy_cap_ns_per_wu_at_median_Hstar': float(cap_per_wu) * H_med * 1e6,
        'layouts': {'reserve_wu': RESERVE_WU, 'pure_bip342': tapA, 'p2wsh_ecdsa': eco, 'bip342_after_ecdsa': tapB},
        'block_ratio_over_Hstar': {'median_trial': block_med, 'least_favourable_trial': block_min,
                                   'w2_lemma_claims_at_most': 1.2},
        'density_over_w2_cap': over_cap,
        'pq_max_density_over_bip342_density': float(pq_max_density / d_s),
        'z3': {'Z1_w2_plus_bip342_overrun': z1, 'Z1_witness': z1_wit,
               'Z2_pq_only_lemma': z2, 'Z3_pq_cannot_raise_stock_worst': z3a,
               'Z3_tight_pq_density_x1.001': z3b, 'stock_lp_ratio': float(t_lp)},
        'finding': ('W2-F1 CONFIRMED: stock BIP-342 checks exceed W2 legacy_wu cap; W2 lemma false on unchanged consensus'
                    if confirmed else 'W2-F1 not confirmed on this host'),
        'demand': ['W2-e: drop legacy_wu from the lemma; bound PQ-charged items only: t_PQ <= 1.2*H* x W_PQ/4M (Z2)',
                   'T-005B: an exploit must time PQ-charged items alone; stock ECDSA/BIP-340 checks are timed separately and subtracted',
                   'State the constitution reference explicitly: PQ items add nothing to the stock worst case while their density stays below BIP-342 (Z3)'],
        'remaining_release_blockers': ['SR1-F36: seed opening, GGM expansion, leaf commitments, field conversion untimed (R9.25-b np_h)',
                                       'W2-F1: W2 lemma/T-005B admission rule must adopt W2-e before entering SIT-BIP-0001'],
        'scope': 'One pinned server core. Fresh block, no signature cache. Sighash, annex and tapleaf hashing not timed (favours W2). H* via liboqs Python (inflates H*, favours W2). Layouts are consensus-valid but non-standard (annex, large tapscript), so a miner must build them. Core -par script threads not used. v0.9 unaffected.',
        'notes': notes, 'fails': fails,
        'status': 'PASS' if not fails else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: W2-F1 confirmed=%s | H* %.2f ms | schnorr %.2f us ecdsa %.2f us | pure BIP-342 %d checks -> %.3fx H* (min %.3fx) | ECDSA+BIP-342 %d+%d -> %.3fx | cap breach %.2fx | Z1 %s Z2 %s Z3 %s tight %s' % (
        out['status'], confirmed, H_med, out['median']['schnorr_us'], out['median']['ecdsa_us'], tapA['checks'],
        block_med['pure_bip342'], block_min['pure_bip342'], eco['checks'], tapB['checks'],
        block_med['p2wsh_ecdsa_plus_bip342'], over_cap['bip342_per_wu_over_w2_legacy_cap'], z1, z2, z3a, z3b))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Exception as e:
        print(json.dumps({'status': 'FAIL', 'error': '%s: %s' % (type(e).__name__, e), 'fails': fails, 'notes': notes}))
        sys.exit(1)
