#!/usr/bin/env python3
'''SIT-BIP-0501 R7.2a / R7.2b: hedged SR-1 mask derivation and canonical grinding nonce.

Responds to Red-Team Turn 1203 (SR1-F7 layer-0 rerun), which asked for a hedged mask so that R7.2's
closure does not depend on a working RNG. Wallet rules only: no wire bytes, no consensus change, no
verifier change.

Normative text (replaces the mask sentence of R7.2). Z denotes a single 0x00 byte.

  R7.2a Hedged mask key. For every SR-1 proof the prover computes
          root = HMAC-SHA512(seed64, 'Sitoshi/SR1/wallet-mask/v1' Z 'root' Z)
          K    = HMAC-SHA512(root, 'Sitoshi/SR1/wallet-mask/v1' Z 'attempt' Z || profile32 || stmt32 || sighash32 || rho32)
        where rho32 is drawn fresh from the wallet's CSPRNG for each proof attempt and sighash32 is the
        BIP-341 digest that R7.1 binds. The h = 2048 mask coefficients are
          SHAKE256('Sitoshi/SR1/wallet-mask/v1' Z 'coefficients' Z || K || chunk_be32), 36 bytes per
        coefficient, reduced mod p (joint reduction bias < 2^-277, Surveyor Turn 1202). This is exactly
        derive_attempt/mask_chunk in implementation/crypto/sr1_wallet_attempt_mask.py; this script checks
        byte equality.
  R7.2b Canonical grinding nonce. The prover searches grinding nonces in increasing order from 0 and
        uses the first passing nonce. Its query positions are then a deterministic function of
        (T' commitment, R7.1 binding). A wallet must not continue a search from a different start
        or rerun grinding under an unchanged mask.

Why both parts are needed: per Turn 1203, leakage occurs only when one mask is opened at two different
position sets. Under R7.2a, two proofs share K only if (seed, profile, stmt, sighash, rho) are all
equal, unless HMAC collides. Under R7.2b, equal inputs produce equal positions, so D stays the same and
leak(D) = min(D, n+h) - min(D, h) adds 0.

This script runs Red-Team's exact layer-0 rank model with all masks grouped by key. It covers four
policies (A: seed-only mask as in Turn 1197; B: R7.2 RNG-only mask; C: R7.2a without R7.2b;
D: R7.2a + R7.2b) and four scenarios (fee bumps or same-sighash retries, with a working RNG or with
rho stuck at 0^32). It requires D to leak 0 everywhere and A, B and C each to leak in their predicted
cell. It also recovers the trace exactly from the real wallet mask in the leaking controls and checks
a Z3 lemma over uninterpreted functions.

Leak computation. leak = rank([T | M]) - rank(M) = dim(rowspace ∩ {mask part = 0}). Masks with
distinct keys occupy disjoint column blocks, so that intersection is the sum over key groups of
(group rowspace ∩ {group mask part = 0}). Each group's part is read off an RREF with mask columns
first, and leak is the rank of the stacked trace equations. On every small-model cell the script also
runs Red-Team's direct rank(full) - rank(mask) and requires equality.

Z3 note: HMAC injectivity is asserted as its ground instances at the two queried points. A universally
quantified injectivity of K: S x S -> S over an uninterpreted sort has only infinite models, so the
sat control did not terminate under MBQI (cause of the previous 180 s timeout).

Scope: layer-0 openings only. Fold and terminal hiding (F7b, quadratic in R) remain open. HMAC is
modeled as collision-free. The canonical-nonce rule is wallet-side; consensus cannot check it.
'''
import hashlib
import hmac
import importlib.util
import json
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC_F7 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_sr1_f7_layer0_mask_reuse_audit.py'
SRC_MASK = ROOT / 'implementation' / 'crypto' / 'sr1_wallet_attempt_mask.py'
K_PROOFS = 5
STUCK = bytes(32)
Z = bytes(1)
START = time.time()


def log(msg):
    print('[r7.2a %6.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


F7 = load('r72a_f7', SRC_F7)
WM = load('r72a_wallet_mask', SRC_MASK)
P = F7.P

SEED = hashlib.sha512(b'SIT-BIP-0501 R7.2a public test seed').digest()
STMT = hashlib.sha256(b'SIT-BIP-0501 R7.2a statement').digest()
PROFILE = hashlib.sha256(b'SIT-BIP-0501 R7.2a profile R7').digest()

# policy -> (mask derivation, nonce rule)
POLICIES = {
    'A_seed_only_mask': ('seed_only', 'canonical'),
    'B_r7_2_rng_only_mask': ('rng_only', 'canonical'),
    'C_r7_2a_without_r7_2b': ('hedged', 'attempt'),
    'D_r7_2a_plus_r7_2b': ('hedged', 'canonical'),
}
SCENARIOS = ['fee_bump_healthy_rng', 'fee_bump_stuck_rng', 'retry_same_sighash_healthy_rng', 'retry_same_sighash_stuck_rng']
EXPECT_LEAK = {
    ('A_seed_only_mask', 'fee_bump_healthy_rng'), ('A_seed_only_mask', 'fee_bump_stuck_rng'),
    ('B_r7_2_rng_only_mask', 'fee_bump_stuck_rng'),
    ('C_r7_2a_without_r7_2b', 'retry_same_sighash_stuck_rng'),
}


def mask_key(kind, sighash, rho):
    if kind == 'seed_only':
        return hmac.digest(SEED, b'Sitoshi/SR1/T1197-seed-only-mask', 'sha512')
    if kind == 'rng_only':
        return hashlib.sha512(b'Sitoshi/SR1/R7.2-rng-only-mask' + rho).digest()
    return WM.derive_attempt(SEED, STMT, sighash, PROFILE, rho)


def scenario_inputs(name, label):
    out = []
    for j in range(K_PROOFS):
        bump = name.startswith('fee_bump')
        sig = F7.tagged(F7.BIND, b'stmt|r7.2a|' + label + b'|' + (bytes([j]) if bump else Z))
        rho = STUCK if name.endswith('stuck_rng') else hashlib.sha256(b'rho|' + label + bytes([j])).digest()
        out.append((sig, rho, j))
    return out


def proofs_for(model, policy, scen, label):
    kind, nonce_rule = POLICIES[policy]
    out = []
    for sig, rho, attempt in scenario_inputs(scen, label):
        key = mask_key(kind, sig, rho)
        nonce = 0 if nonce_rule == 'canonical' else attempt
        # Positions depend on the mask through the T' commitment and on the R7.1 binding.
        pts = model.positions(hashlib.sha256(key + sig).digest(), nonce)
        out.append((key, pts))
    return out


def distinct_points(proofs):
    return len(set(i for _, pts in proofs for i in pts))


def leak_direct(model, proofs):
    '''Red-Team T1203 form: rank(full) - rank(mask), one h-column block per distinct key.'''
    keys = []
    for k, _ in proofs:
        if k not in keys:
            keys.append(k)
    g, h = len(keys), model.h
    full, mk = [], []
    for k, pts in proofs:
        j = keys.index(k)
        for i in pts:
            t, r = model.row(i)
            pad = [0] * (h * j) + r + [0] * (h * (g - 1 - j))
            full.append(t + pad)
            mk.append(pad)
    return F7.rank(full) - F7.rank(mk), distinct_points(proofs), g


def leak_blocks(model, proofs):
    '''Same quantity, computed per key group (mask blocks are column-disjoint).'''
    order, groups = [], {}
    for k, pts in proofs:
        if k not in groups:
            groups[k] = []
            order.append(k)
        groups[k].extend(pts)
    h = model.h
    eqs = []
    for k in order:
        rows = []
        for i in groups[k]:
            t, r = model.row(i)
            rows.append(r + t)
        rk, A = F7.rref(rows)
        for j in range(rk):
            if not A[j, :h].any():
                eqs.append([int(x) for x in A[j, h:]])
    leak = F7.rank(eqs) if eqs else 0
    return leak, distinct_points(proofs), len(order)


def recover_from_wallet_mask(model, proofs, label):
    keys = set(k for k, _ in proofs)
    require(len(keys) == 1, 'recovery control expects one shared mask')
    key = next(iter(keys))
    sb = hashlib.sha256(b'R7.2a trace|' + label).digest()
    t_true = [hashlib.sha256(sb + j.to_bytes(4, 'little')).digest()[0] & 1 for j in range(model.n)]
    coeffs = list(WM.coefficients(key))[:model.h]
    r_true = [c % P for c in coeffs]
    rec = model.recover([pts for _, pts in proofs], t_true, r_true)
    return rec == t_true


def matrix(model, mname, label, cross_check):
    rows = {}
    for pol in POLICIES:
        for scen in SCENARIOS:
            pr = proofs_for(model, pol, scen, label)
            single = leak_blocks(model, pr[:1])
            if cross_check:
                require(single == leak_direct(model, pr[:1]), '%s %s %s single-proof block/direct mismatch' % (mname, pol, scen))
            require(single[0] == 0, '%s %s %s single proof leaks %d' % (mname, pol, scen, single[0]))
            leak, D, groups = leak_blocks(model, pr)
            if cross_check:
                d = leak_direct(model, pr)
                require(d == (leak, D, groups), '%s %s %s block %s != direct %s' % (mname, pol, scen, (leak, D, groups), d))
            expect = (pol, scen) in EXPECT_LEAK
            require((leak > 0) == expect, '%s %s %s leak %d, expected leak=%s' % (mname, pol, scen, leak, expect))
            if groups == 1:
                require(leak == model.formula(D), '%s %s %s shared leak %d != formula %d' % (mname, pol, scen, leak, model.formula(D)))
            cell = {'leak': leak, 'distinct_points': D, 'distinct_masks': groups, 'expected_leak': expect,
                    'direct_rank_cross_checked': cross_check}
            if expect and groups == 1 and D >= model.n + model.h:
                cell['exact_trace_recovered_from_wallet_mask'] = recover_from_wallet_mask(model, pr, label + pol.encode())
                require(cell['exact_trace_recovered_from_wallet_mask'], '%s %s %s recovery failed' % (mname, pol, scen))
            rows['%s|%s' % (pol, scen)] = cell
    return rows


def conformance():
    sig = F7.tagged(F7.BIND, b'conformance')
    rho = hashlib.sha256(b'conformance rho').digest()
    K = WM.derive_attempt(SEED, STMT, sig, PROFILE, rho)
    ver = b'Sitoshi/SR1/wallet-mask/v1' + Z
    root = hmac.digest(SEED, ver + b'root' + Z, 'sha512')
    K2 = hmac.digest(root, ver + b'attempt' + Z + PROFILE + STMT + sig + rho, 'sha512')
    require(K == K2, 'R7.2a text does not match Surveyor derive_attempt')
    blk = hashlib.shake_256(ver + b'coefficients' + Z + K + (0).to_bytes(4, 'big')).digest(36)
    require(int.from_bytes(blk, 'big') % WM.P == next(WM.coefficients(K)), 'coefficient 0 mismatch')
    return {'r7_2a_text_equals_derive_attempt': True, 'coefficient_0_matches': True, 'K_sha256': sha(K)}


def z3_lemma():
    S = z3.DeclareSort('Bytes')
    Kf = z3.Function('K', S, S, S)           # K(sighash, rho)
    inv_s = z3.Function('inv_s', S, S)
    inv_r = z3.Function('inv_r', S, S)
    Tc = z3.Function('Tcommit', S, S)        # T' commitment from mask key
    Pos = z3.Function('Pos', S, S, z3.IntSort(), S)
    Can = z3.Function('Canon', S, S, z3.IntSort())
    s1, s2, r1, r2 = z3.Consts('s1 s2 r1 r2', S)
    n1, n2 = z3.Ints('n1 n2')

    def inj(s, r):
        # Ground instance of HMAC injectivity (collision-freeness) at the queried point.
        return [inv_s(Kf(s, r)) == s, inv_r(Kf(s, r)) == r]

    base = inj(s1, r1) + inj(s2, r2) + [Kf(s1, r1) == Kf(s2, r2)]
    k1, k2 = Kf(s1, r1), Kf(s2, r2)
    out = {}
    s = z3.Solver()
    s.set('timeout', 30000)
    s.add(*base)
    s.add(Pos(Tc(k1), s1, Can(Tc(k1), s1)) != Pos(Tc(k2), s2, Can(Tc(k2), s2)))
    out['same_mask_different_positions_under_r7_2a_b'] = str(s.check())
    s = z3.Solver()
    s.set('timeout', 30000)
    s.add(*base)
    s.add(Pos(Tc(k1), s1, n1) != Pos(Tc(k2), s2, n2))
    out['same_mask_different_positions_free_nonce'] = str(s.check())
    require(out['same_mask_different_positions_under_r7_2a_b'] == 'unsat', 'z3 lemma failed: %s' % out)
    require(out['same_mask_different_positions_free_nonce'] == 'sat', 'z3 control should be sat: %s' % out)
    out['injectivity_axiom_form'] = 'ground instances at (s1,r1),(s2,r2); quantifier-free UF'
    return out


def main():
    log('R7.2a/R7.2b on Red-Team T1203 layer-0 model; p=%d' % P)
    conf = conformance()
    models = [('small_n64_h64_q12', F7.Model(64, 64, 12), True),
              ('medium_n128_h128_q24', F7.Model(128, 128, 24), False)]
    results = {}
    for mname, model, cross in models:
        for t in range(2):
            key = '%s/trial%d' % (mname, t)
            results[key] = matrix(model, mname, b'%s-%d' % (mname.encode(), t), cross)
            d = [results[key]['D_r7_2a_plus_r7_2b|' + s]['leak'] for s in SCENARIOS]
            c = {k: v['leak'] for k, v in results[key].items() if v['expected_leak']}
            log('%s: R7.2a+b leaks %s; controls %s; direct cross-check=%s' % (key, d, c, cross))
    zl = z3_lemma()
    log('z3: %s' % zl)
    lv = F7.live()
    d_total = sum(r['D_r7_2a_plus_r7_2b|' + s]['leak'] for r in results.values() for s in SCENARIOS)
    require(d_total == 0, 'R7.2a+b leaked')
    n_cross = sum(1 for r in results.values() for v in r.values() if v['direct_rank_cross_checked'])
    report = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R7.2a (hedged mask key) + R7.2b (canonical grinding nonce); wallet rules, 0 wire bytes, no consensus change',
        'responds_to': 'Red-Team Turn 1203 SR1-F7 hedge request; Surveyor Turn 1202 wallet mask; Architect Turn 1195 R7',
        'conformance_with_surveyor_derivation': conf,
        'matrix': results,
        'cells_cross_checked_against_direct_rank': n_cross,
        'r7_2a_plus_b_total_leak': d_total,
        'z3': dict(zl, z3_version=z3.get_version_string()),
        'live_reference_policy_B_stuck_rng': {'k_first_leak': lv['expected_with_collisions']['k_first_leak'],
                                              'k_full_recovery': lv['expected_with_collisions']['k_full_recovery'],
                                              'policy_D_fee_bumps_before_leak': 'none in model (one mask per sighash)'},
        'wire_bytes_added': 0,
        'sources': {'f7_audit': sha(SRC_F7.read_bytes()), 'wallet_mask': sha(SRC_MASK.read_bytes()),
                    'self': sha(Path(__file__).read_bytes())},
        'scope': 'Layer-0 openings only (exactly linear). F7b fold/terminal hiding open. HMAC modeled collision-free. Canonical-nonce rule is wallet-side; consensus cannot check it. Determinism of the R7 reference prover grinding is not measured here.',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R7.2a+b leak 0 in all %d policy-D cells (fee bumps and same-sighash retries, healthy and stuck RNG); controls leak as predicted: seed-only on fee bumps, RNG-only on stuck-RNG fee bumps, hedged-without-canonical-nonce on stuck-RNG retries; exact trace recovery from the real wallet mask in shared-mask controls; block leak equals direct rank on %d small-model cells; Z3 lemma unsat/sat' % (
        4 * len(results), n_cross))


if __name__ == '__main__':
    main()
