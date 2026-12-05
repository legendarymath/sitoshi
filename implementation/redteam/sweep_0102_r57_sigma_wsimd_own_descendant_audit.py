#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 v0.6 candidate R5.7-g4o-sigma-ws-imd (Turn 727) and counter-design sigma-ws-imdo.

sigma-ws-imd prices a child of the original sweep from the coordinator getmempoolentry readback (count, D_fee,
D_size). Turn 727 G3 shows it equals Red-Team sigma-d, so Turn 732 applies unchanged: a prioritisetransaction delta or a
validly signed child that is never broadcast inflates the quote by at least the inflation minus Core slack. The
separate descendant line under the R5.4 cap is a limit on how much the attacker can collect, not a defence.

Counter-design sigma-ws-imdo (own-descendant check): the signer keeps a journal of the children it signed itself
that spend the original or those children. It quotes only when the readback matches the original plus that journal
exactly (count = 1 + |J|, D_fee = F + sum J fee, D_size = v + sum J vsize), and then quotes sigma-ws-imd over its own
journal. Any other readback is withheld (delay, no loss).

  A1  Turn 732 Core 28 parameters (F 424, v 212, child 2,806 sat / 111 vB, V 212 / 442): Core minima 3,442 / 3,672;
      sigma-ws-imd shows 1,003,442 / 1,373,283 on the +1,000,000 readback and >= peer + 1,000,000 on a fabricated
      child; sigma-ws-imdo keeps the honest quotes (3,442 / 4,862) and withholds inflated, fabricated, deflated.
  A2  Integer grid over sizes, feerates, own children, third-party children and floors up to L1-prime:
      sigma-ws-imd shown on every inflation attack with max overpay >= 10,000,000 sat;
      sigma-ws-imdo never shown under delta, deflate, fabricated or hidden-own readbacks; every shown quote equals
      the quote computed from its own journal; honest states without a third-party child shown, never below Core and
      equal to sigma-ws-imd; honest states with a third-party child withheld; it prices some states that sigma-d0
      withholds; its overpay never exceeds honest sigma-ws-imd overpay.
Exact sizes (v_lo = v, v_hi = V), i_max = incr = minrelay = 1,000. Fee display only. Consensus, R5.4, R8, R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_wsimd_own_descendant_audit.py'
IMAX = 1000
INFLATIONS = (1, 100, 2462, 100_000, 1_000_000, 10_000_000)
DEFLATE = (1, 100)
OWN = ((), ((111, 5000),), ((111, 22000), (154, 3000)))
THIRD = ((), ((154, 60000),), ((154, 1500),))
DELTA = 1_000_000
T0 = time.monotonic()


def fail(msg):
    print('FAIL Red-Team sigma-ws-imd own-descendant audit: ' + json.dumps(msg, default=str)[:2000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def load(rel, name):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    spec = importlib.util.spec_from_file_location(name, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(p.read_bytes()).hexdigest()


def fees(children):
    return [(cdiv(rc * vc, 1000), vc) for vc, rc in children]


def quote_imdo(arch, F, v, V, i_max, rb, journal):
    '''sigma-ws-imdo: quote only when the readback equals the original plus the wallet journal of own children.'''
    count, dfee, dsize = rb
    jfee = sum(f for f, _ in journal)
    jsize = sum(s for _, s in journal)
    if count != 1 + len(journal) or dfee != F + jfee or dsize != v + jsize:
        return None
    return arch.quote_wsimd(F, v, V, i_max, F + jfee, v + jsize)


def t732_rows(arch, B):
    F, v, fee_c, v_c = 424, 212, 2806, 111
    Vs = {'same': 212, 'grow': 442}
    want = {'peer': {'same': 3442, 'grow': 3672}, 'wsim': {'same': 636, 'grow': 1326},
            'honest': {'same': 3442, 'grow': 4862}, 'inflated': {'same': 1003442, 'grow': 1373283}}
    dfee, dsize = F + fee_c, v + v_c
    require((1000 * F) // v == 2000 and (1000 * dfee) // dsize == 10000, ['T732 feerates', F, v, dfee, dsize])
    journal = [(fee_c, v_c)]
    out = {}
    for s, V in Vs.items():
        peer = B.core_model(F, v, V, dfee, 1000, 1000, 1000)
        slack = peer - dfee - cdiv(1000 * V, 1000)
        wsim = B.sigma_m(F, v, V, IMAX)
        honest = arch.quote_wsimd(F, v, V, IMAX, dfee, dsize)
        infl = arch.quote_wsimd(F, v, V, IMAX, dfee + DELTA, dsize)
        fab = arch.quote_wsimd(F, v, V, IMAX, dfee + DELTA, dsize + 154)
        o_h = quote_imdo(arch, F, v, V, IMAX, (2, dfee, dsize), journal)
        o_i = quote_imdo(arch, F, v, V, IMAX, (2, dfee + DELTA, dsize), journal)
        o_f = quote_imdo(arch, F, v, V, IMAX, (3, dfee + DELTA, dsize + 154), journal)
        o_d = quote_imdo(arch, F, v, V, IMAX, (2, F, dsize), journal)
        o_x = quote_imdo(arch, F, v, V, IMAX, (1, F, v), journal)
        d0 = None
        got = {'peer': peer, 'wsim': wsim, 'honest': honest, 'inflated': infl}
        for k in want:
            require(got[k] == want[k][s], ['T732 row differs', s, k, got[k], want[k][s]])
        require(slack >= 0, ['T732 slack negative', s, slack])
        require(infl - peer >= DELTA - slack and fab - peer >= DELTA - slack, ['T732 overpay', s, infl, fab, peer])
        require(honest >= peer and o_h == honest, ['T732 sigma-ws-imdo honest', s, o_h, honest, peer])
        require(o_i is None and o_f is None and o_d is None and o_x is None,
                ['T732 sigma-ws-imdo shown under attack', s, o_i, o_f, o_d, o_x])
        out[s] = {'V': V, 'peer_min_sat': peer, 'peer_slack_sat': slack, 'sigma_ws_im_sat': wsim,
                  'sigma_ws_imd_honest_sat': honest, 'sigma_ws_imd_inflated_sat': infl,
                  'sigma_ws_imd_fabricated_sat': fab, 'descendant_line_inflated_sat': infl - wsim,
                  'sigma_ws_imd_over_peer_inflated_sat': infl - peer, 'sigma_ws_imdo_honest_sat': o_h,
                  'sigma_ws_imdo_inflated': o_i, 'sigma_ws_imdo_fabricated': o_f, 'sigma_ws_imdo_deflated': o_d,
                  'sigma_ws_imdo_child_hidden': o_x, 'sigma_d0': d0}
    return out


def grid(arch, B):
    st = {'states': 0, 'readbacks': 0, 'imd_identity_fail': 0, 'imd_attack_states': 0, 'imd_attack_shown': 0,
          'imd_attack_over_ge_x': 0, 'imd_max_attack_over_sat': 0, 'imd_max_amplification': 0.0,
          'imd_honest_max_over_sat': 0, 'imdo_shown_under_inflation': 0, 'imdo_shown_hidden_own': 0,
          'imdo_independence_fail': 0, 'honest_no_third': 0, 'imdo_honest_shown': 0, 'imdo_honest_under': 0,
          'imdo_honest_ne_imd': 0, 'honest_with_third': 0, 'imdo_withheld_with_third': 0, 'hidden_third_states': 0,
          'hidden_third_shown': 0, 'hidden_third_underquote': 0, 'priced_where_d0_withholds': 0,
          'imdo_max_over_sat': 0}
    for v in range(110, 1501, 139):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                q = (1000 * F) // v
                for own in OWN:
                    jl = fees(own)
                    jfee = sum(f for f, _ in jl)
                    jsize = sum(s for _, s in jl)
                    own_quote = arch.quote_wsimd(F, v, V, IMAX, F + jfee, v + jsize)
                    for third in THIRD:
                        tl = fees(third)
                        tfee = sum(f for f, _ in tl)
                        tsize = sum(s for _, s in tl)
                        tf, ts, tc = F + jfee + tfee, v + jsize + tsize, 1 + len(jl) + len(tl)
                        qd = (1000 * tf) // ts
                        for pool in sorted({1000, max(q, qd) + 1000}):
                            st['states'] += 1
                            core = B.core_model(F, v, V, tf, 1000, 1000, pool)
                            qa_h = arch.quote_wsimd(F, v, V, IMAX, tf, ts)
                            if qa_h != B.sigma_d(F, v, V, tf, ts, IMAX):
                                st['imd_identity_fail'] += 1
                            rbs = [('honest', 0, (tc, tf, ts))]
                            for X in INFLATIONS:
                                rbs.append(('delta', X, (tc, tf + X, ts)))
                                rbs.append(('fabricated', X, (tc + 1, tf + X, ts + 111)))
                            for X in DEFLATE:
                                rbs.append(('deflate', X, (tc, tf - X, ts)))
                            if tl:
                                rbs.append(('hide_third', 0, (tc - len(tl), tf - tfee, ts - tsize)))
                            if jl:
                                lf, ls = jl[-1]
                                rbs.append(('hide_own', 0, (tc - 1, tf - lf, ts - ls)))
                            for kind, X, rb in rbs:
                                st['readbacks'] += 1
                                qa = arch.quote_wsimd(F, v, V, IMAX, rb[1], rb[2])
                                qo = quote_imdo(arch, F, v, V, IMAX, rb, jl)
                                if qo is not None:
                                    if qo != own_quote:
                                        st['imdo_independence_fail'] += 1
                                    st['imdo_max_over_sat'] = max(st['imdo_max_over_sat'], qo - core)
                                if kind in ('delta', 'fabricated'):
                                    st['imd_attack_states'] += 1
                                    if qa is not None:
                                        st['imd_attack_shown'] += 1
                                        over = qa - core
                                        st['imd_max_attack_over_sat'] = max(st['imd_max_attack_over_sat'], over)
                                        if over >= X:
                                            st['imd_attack_over_ge_x'] += 1
                                        if X >= 100_000:
                                            st['imd_max_amplification'] = max(st['imd_max_amplification'],
                                                                              round((qa - qa_h) / X, 3))
                                if kind in ('delta', 'fabricated', 'deflate') and qo is not None:
                                    st['imdo_shown_under_inflation'] += 1
                                if kind == 'hide_own' and qo is not None:
                                    st['imdo_shown_hidden_own'] += 1
                                if kind == 'honest':
                                    d0 = None if tc > 1 else B.sigma_m(F, v, V, IMAX)
                                    if not tl:
                                        st['honest_no_third'] += 1
                                        st['imd_honest_max_over_sat'] = max(st['imd_honest_max_over_sat'], qa_h - core)
                                        if qo is not None:
                                            st['imdo_honest_shown'] += 1
                                            if qo < core:
                                                st['imdo_honest_under'] += 1
                                            if qo != qa:
                                                st['imdo_honest_ne_imd'] += 1
                                            if d0 is None:
                                                st['priced_where_d0_withholds'] += 1
                                    else:
                                        st['honest_with_third'] += 1
                                        if qo is None:
                                            st['imdo_withheld_with_third'] += 1
                                if kind == 'hide_third':
                                    st['hidden_third_states'] += 1
                                    if qo is not None:
                                        st['hidden_third_shown'] += 1
                                        if qo < core:
                                            st['hidden_third_underquote'] += 1
    checks = [
        ('imd_identity', st['imd_identity_fail'] == 0),
        ('imd_shown_on_every_inflation', st['imd_attack_shown'] == st['imd_attack_states'] > 0),
        ('imd_overpay_reaches_10M', st['imd_max_attack_over_sat'] >= 10_000_000),
        ('imd_overpay_ge_x_somewhere', st['imd_attack_over_ge_x'] > 0),
        ('imdo_withholds_inflation', st['imdo_shown_under_inflation'] == 0),
        ('imdo_withholds_hidden_own', st['imdo_shown_hidden_own'] == 0),
        ('imdo_attacker_independent', st['imdo_independence_fail'] == 0),
        ('imdo_honest_shown_all', st['imdo_honest_shown'] == st['honest_no_third'] > 0),
        ('imdo_honest_never_under', st['imdo_honest_under'] == 0),
        ('imdo_honest_equals_imd', st['imdo_honest_ne_imd'] == 0),
        ('imdo_withholds_third_party', st['imdo_withheld_with_third'] == st['honest_with_third'] > 0),
        ('hidden_third_matches_journal', st['hidden_third_shown'] == st['hidden_third_states'] > 0),
        ('liveness_gain_over_d0', st['priced_where_d0_withholds'] > 0),
        ('imdo_overpay_le_honest_imd', st['imdo_max_over_sat'] <= st['imd_honest_max_over_sat']),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['A2 grid', bad, st])
    return st


def main():
    B, base_sha = load(BASE, 'rt721_base')
    arch, arch_sha = load(WSIMD, 'arch_wsimd')
    for name in ('sigma_d', 'sigma_m', 'core_model'):
        require(callable(getattr(B, name, None)), 'Turn 721 base lacks ' + name)
    require(callable(getattr(arch, 'quote_wsimd', None)), 'Turn 727 file lacks quote_wsimd')
    rows = t732_rows(arch, B)
    g = grid(arch, B)
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-wsimd-own-descendant/1',
        'target': WSIMD + ' (Turn 727 sigma-ws-imd)',
        'finding': ('sigma-ws-imd equals sigma-d and trusts the coordinator readback: on the Turn 732 +1,000,000 sat '
                    'readback it shows 1,003,442 / 1,373,283 sat against peer minima 3,442 / 3,672. The R5.4 cap '
                    'limits how much the attacker can collect; it does not remove the attack.'),
        'counter_design': ('sigma-ws-imdo: quote only if readback count, D_fee and D_size equal the original plus the '
                           'wallet journal of children it signed; quote sigma-ws-imd over the journal; otherwise '
                           'withhold. Third-party children cause a withhold (delay, no loss).'),
        't732_rows': rows,
        'grid': g,
        'source_sha256': {BASE: base_sha, WSIMD: arch_sha},
        'scope': ('Fee display only; exact sizes, i_max = incr = minrelay = 1000, floors up to L1-prime. Consensus, '
                  'R5.4 (v0.4), R8 and R9.1 unaffected.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    s, w = rows['same'], rows['grow']
    print('PASS Red-Team sigma-ws-imd own-descendant audit: T732 rows: sigma-ws-imd shows same %d / grow %d vs peer '
          '%d / %d (descendant line %d / %d); sigma-ws-imdo honest %d / %d, inflated, fabricated and deflated '
          'withheld; grid %d states / %d readbacks: sigma-ws-imd attack shown %d/%d, max over %d sat, max '
          'amplification %.3f; sigma-ws-imdo shown under inflation 0, hidden own 0, honest no-third %d/%d shown, '
          'under 0, third-party withheld %d/%d, hidden third shown %d (underquote %d, refused), priced where sigma-d0 '
          'withholds %d, max over %d sat <= honest sigma-ws-imd %d; %.1fs' % (
              s['sigma_ws_imd_inflated_sat'], w['sigma_ws_imd_inflated_sat'], s['peer_min_sat'], w['peer_min_sat'],
              s['descendant_line_inflated_sat'], w['descendant_line_inflated_sat'], s['sigma_ws_imdo_honest_sat'],
              w['sigma_ws_imdo_honest_sat'], g['states'], g['readbacks'], g['imd_attack_shown'],
              g['imd_attack_states'], g['imd_max_attack_over_sat'], g['imd_max_amplification'],
              g['imdo_honest_shown'], g['honest_no_third'], g['imdo_withheld_with_third'], g['honest_with_third'],
              g['hidden_third_shown'], g['hidden_third_underquote'], g['priced_where_d0_withholds'],
              g['imdo_max_over_sat'], g['imd_honest_max_over_sat'], out['wall_seconds']))


if __name__ == '__main__':
    main()
