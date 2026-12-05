#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 erratum RB7: the sweep signer prices only children it signed itself.

Red-Team Turn 736 showed that sigma-ws-imd trusts the coordinator mempool readback. RB6 (Turn 737) catches a
prioritisetransaction delta, because Core then reports modified != base. It cannot catch a coordinator that reports
false but self-consistent data: a child whose base fee is raised in the report, or a valid child that exists on the
coordinator node but never reaches the receiving peer (Red-Team T4). RB6 prices that child and the quote rises by the
claimed fee.

RB7 adopts the Red-Team sigma-ws-imdo check as the final readback rule. The signer keeps a journal J of the
unconfirmed children it signed and released that spend the original sweep or one another (txid, fee, vsize).
  RB7a descendantcount == 1 and J non-empty                  -> no quote (own_descendant_missing).
  RB7b after RB1-RB6 priced: a reported txid not in J        -> no quote (foreign_descendant).
  RB7c a txid in J not reported                              -> no quote (own_descendant_missing).
  RB7d a reported entry whose base fee or vsize differs from J -> no quote (own_descendant_mismatch).
  Otherwise quote sigma-ws-imd over (F + sum J fee, v + sum J vsize). Reported values only gate the quote.
Consequence: no readback can move a shown quote. A third-party child causes a withhold (delay, no funds at risk);
pricing third-party children is deferred to v0.7. sigma-ws-imd, RB1-RB5 and RB6 are byte-unchanged (pinned).
Readback rule frozen at RB7; reopen only for an underquote or attacker-moved quote inside the label.

Gate (offline integer arithmetic; Core 28 parameters from Red-Team Turn 732):
  V  RB6 10 vectors re-run; 11 RB7 vectors.
  T  Turn 732 rows: own child quoted 3,442 / 4,862 against peer 3,442 / 3,672; the same child as a third-party child,
     a +1,000,000 delta, a +1,000,000 self-consistent base lie and a fabricated child are withheld. RB6 alone shows
     1,003,442 / 1,373,283 on the base lie.
  G  Red-Team Turn 736 grid states with explicit descendant lists: RB7 equals Red-Team quote_imdo on every readback,
     every shown quote equals the journal quote, honest states without a third-party child are shown at or above Core.
Fee display only. No consensus change; R5.4 (v0.4), R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
RT736 = 'implementation/redteam/sweep_0102_r57_sigma_wsimd_own_descendant_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
}
IMAX = 1000
DELTA = 1_000_000
LIE = (1, 2462, 1_000_000)
ATTACK = ('delta', 'fabricated', 'deflate', 'lie_base', 'lie_vsize', 'hide_own')
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RB7: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def cdiv(a, b):
    return -(-a // b)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def ent(txid, base, vsize, modified=None):
    return {'txid': txid, 'base': base, 'modified': base if modified is None else modified, 'vsize': vsize}


def jent(txid, fee, vsize):
    return {'txid': txid, 'fee': fee, 'vsize': vsize}


def readback_of(fz, fees, v, desc):
    return fz.rb_row(1 + len(desc), fees['modified'] + sum(d['modified'] for d in desc),
                     v + sum(d['vsize'] for d in desc))


def rb7(fz, r6, rb, F, v, fees, desc, journal):
    '''RB1-RB6, then RB7a-d. Returns ((D_fee, D_size) or None, reason).'''
    got, why = r6.rb6(fz, rb, F, v, fees, desc)
    if got is None:
        return None, why
    if why == 'no_descendants':
        if journal:
            return None, 'own_descendant_missing'
        return got, 'no_descendants'
    have = {d['txid']: d for d in desc}
    want = {j['txid']: j for j in journal}
    if len(have) != len(desc):
        return None, 'descendant_set_mismatch'
    if set(have) - set(want):
        return None, 'foreign_descendant'
    if set(want) - set(have):
        return None, 'own_descendant_missing'
    for t, j in want.items():
        if have[t]['base'] != j['fee'] or have[t]['vsize'] != j['vsize']:
            return None, 'own_descendant_mismatch'
    return (F + sum(j['fee'] for j in journal), v + sum(j['vsize'] for j in journal)), 'priced_own'


def vectors7(fz, r6):
    F, v = 778, 169
    a, b, c = ('a', 2462, 111), ('b', 500, 100), ('c', 500, 100)
    J1 = [jent(*a)]
    J2 = [jent(*a), jent(*c)]
    ok = {'base': F, 'modified': F}
    cases = [
        ([], [], ok, 'no_descendants'),
        ([], J1, ok, 'own_descendant_missing'),
        ([ent(*a)], J1, ok, 'priced_own'),
        ([ent(*a), ent(*b)], J1, ok, 'foreign_descendant'),
        ([ent(*b)], J1, ok, 'foreign_descendant'),
        ([ent('a', 2463, 111)], J1, ok, 'own_descendant_mismatch'),
        ([ent('a', 2462, 112)], J1, ok, 'own_descendant_mismatch'),
        ([ent('a', 2462, 111, 2462 + DELTA)], J1, ok, 'descendant_fee_delta'),
        ([ent(*a)], J1, {'base': F, 'modified': F + 1}, 'fee_delta'),
        ([ent(*a), ent(*c)], J2, ok, 'priced_own'),
        ([ent(*a)], J2, ok, 'own_descendant_missing'),
    ]
    for desc, journal, fees, want in cases:
        rb = readback_of(fz, fees, v, desc)
        got, why = rb7(fz, r6, rb, F, v, fees, desc, journal)
        require(why == want and (got is None) == (want not in ('priced_own', 'no_descendants')),
                ['RB7 vector', desc, journal, fees, want, why])
        if want == 'priced_own':
            require(got == (F + sum(j['fee'] for j in journal), v + sum(j['vsize'] for j in journal)),
                    ['RB7 vector quote basis', got])
    return len(cases)


def t732(fz, r6, w, B):
    F, v, fc, vc = 424, 212, 2806, 111
    fees0 = {'base': F, 'modified': F}
    Vs = {'same': 212, 'grow': 442}
    own = [jent('a', fc, vc)]
    honest = [ent('a', fc, vc)]
    variants = {
        'own_honest': (honest, own),
        'third_party': (honest, []),
        'child_delta': ([ent('a', fc, vc, fc + DELTA)], own),
        'base_lie': ([ent('a', fc + DELTA, vc)], own),
        'fabricated': (honest + [ent('f', DELTA, 154)], own),
    }
    peer = {s: B.core_model(F, v, V, F + fc, 1000, 1000, 1000) for s, V in Vs.items()}
    require(peer == {'same': 3442, 'grow': 3672}, ['T732 peer minima', peer])
    out = {'peer_min_sat': peer}
    for name, (desc, journal) in variants.items():
        rb = readback_of(fz, fees0, v, desc)
        g7, why7 = rb7(fz, r6, rb, F, v, fees0, desc, journal)
        g6, why6 = r6.rb6(fz, rb, F, v, fees0, desc)
        out[name] = {'rb6': why6, 'rb7': why7,
                     'rb6_quote': {s: None if g6 is None else w.quote_wsimd(F, v, V, IMAX, *g6) for s, V in Vs.items()},
                     'rb7_quote': {s: None if g7 is None else w.quote_wsimd(F, v, V, IMAX, *g7) for s, V in Vs.items()}}
    o = out['own_honest']
    require(o['rb7'] == 'priced_own' and o['rb7_quote'] == {'same': 3442, 'grow': 4862}, ['T732 own child', o])
    t = out['third_party']
    require(t['rb7'] == 'foreign_descendant' and t['rb6'] == 'priced' and t['rb6_quote'] == o['rb7_quote'],
            ['T732 third-party child', t])
    d = out['child_delta']
    require(d['rb6'] == d['rb7'] == 'descendant_fee_delta', ['T732 delta', d])
    lie = out['base_lie']
    require(lie['rb6'] == 'priced' and lie['rb6_quote'] == {'same': 1003442, 'grow': 1373283}
            and lie['rb7'] == 'own_descendant_mismatch', ['T732 base lie', lie])
    fab = out['fabricated']
    require(fab['rb6'] == 'priced' and fab['rb7'] == 'foreign_descendant', ['T732 fabricated', fab])
    return out


def shift(fees, desc, x):
    if desc:
        last = desc[-1]
        return fees, desc[:-1] + [dict(last, modified=last['modified'] + x)]
    return dict(fees, modified=fees['modified'] + x), list(desc)


def cases_for(RT, fees0, own_desc, third_desc):
    desc = own_desc + third_desc
    out = [('honest', fees0, desc)]
    for x in RT.INFLATIONS:
        out.append(('delta',) + shift(fees0, desc, x))
        out.append(('fabricated', fees0, desc + [ent('f', x, 111)]))
    for x in RT.DEFLATE:
        out.append(('deflate',) + shift(fees0, desc, -x))
    if desc:
        last = desc[-1]
        for x in LIE:
            out.append(('lie_base', fees0, desc[:-1] + [dict(last, base=last['base'] + x, modified=last['modified'] + x)]))
        out.append(('lie_vsize', fees0, desc[:-1] + [dict(last, vsize=last['vsize'] + 1)]))
    if third_desc:
        out.append(('hide_third', fees0, list(own_desc)))
    if own_desc:
        out.append(('hide_own', fees0, own_desc[:-1] + third_desc))
    return out


def grid(fz, r6, w, B, RT):
    keys = ('states', 'readbacks', 'agree_fail', 'independence_fail', 'attack_readbacks', 'attack_shown',
            'rb6_shown_attack', 'rb6_shown_rb7_withheld', 'honest_no_third', 'honest_shown', 'honest_under',
            'honest_ne_imd', 'honest_with_third', 'third_withheld', 'hide_third', 'hide_third_shown',
            'hide_third_under')
    st = {k: 0 for k in keys}
    max7, maxh = -10 ** 18, -10 ** 18
    reasons = {}
    for v in range(110, 1501, 139):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                q = (1000 * F) // v
                fees0 = {'base': F, 'modified': F}
                for own in RT.OWN:
                    jt = RT.fees(own)
                    journal = [jent('o%d' % i, f, s) for i, (f, s) in enumerate(jt)]
                    own_desc = [ent(j['txid'], j['fee'], j['vsize']) for j in journal]
                    own_q = w.quote_wsimd(F, v, V, IMAX, F + sum(f for f, _ in jt), v + sum(s for _, s in jt))
                    for third in RT.THIRD:
                        third_desc = [ent('t%d' % i, f, s) for i, (f, s) in enumerate(RT.fees(third))]
                        desc = own_desc + third_desc
                        tf = F + sum(d['base'] for d in desc)
                        ts = v + sum(d['vsize'] for d in desc)
                        qd = (1000 * tf) // ts
                        qa_h = w.quote_wsimd(F, v, V, IMAX, tf, ts)
                        for pool in sorted({1000, max(q, qd) + 1000}):
                            st['states'] += 1
                            core = B.core_model(F, v, V, tf, 1000, 1000, pool)
                            for kind, fees, d in cases_for(RT, fees0, own_desc, third_desc):
                                st['readbacks'] += 1
                                rb = readback_of(fz, fees, v, d)
                                g7, why7 = rb7(fz, r6, rb, F, v, fees, d, journal)
                                g6, _ = r6.rb6(fz, rb, F, v, fees, d)
                                q7 = None if g7 is None else w.quote_wsimd(F, v, V, IMAX, *g7)
                                q6 = None if g6 is None else w.quote_wsimd(F, v, V, IMAX, *g6)
                                agg = (rb['inclusive_count'], rb['inclusive_modified_fee_sat'], rb['inclusive_vsize'])
                                qrt = RT.quote_imdo(w, F, v, V, IMAX, agg, jt)
                                reasons[why7] = reasons.get(why7, 0) + 1
                                if q7 != qrt:
                                    st['agree_fail'] += 1
                                if q7 is not None:
                                    if q7 != own_q:
                                        st['independence_fail'] += 1
                                    max7 = max(max7, q7 - core)
                                elif q6 is not None:
                                    st['rb6_shown_rb7_withheld'] += 1
                                if kind in ATTACK:
                                    st['attack_readbacks'] += 1
                                    if q7 is not None:
                                        st['attack_shown'] += 1
                                    if q6 is not None:
                                        st['rb6_shown_attack'] += 1
                                if kind == 'honest':
                                    if not third_desc:
                                        st['honest_no_third'] += 1
                                        maxh = max(maxh, qa_h - core)
                                        if q7 is not None:
                                            st['honest_shown'] += 1
                                            if q7 < core:
                                                st['honest_under'] += 1
                                            if q7 != qa_h:
                                                st['honest_ne_imd'] += 1
                                    else:
                                        st['honest_with_third'] += 1
                                        if q7 is None:
                                            st['third_withheld'] += 1
                                if kind == 'hide_third':
                                    st['hide_third'] += 1
                                    if q7 is not None:
                                        st['hide_third_shown'] += 1
                                        if q7 < core:
                                            st['hide_third_under'] += 1
    st['rb7_max_over_sat'] = max7
    st['imd_honest_max_over_sat'] = maxh
    st['reasons'] = dict(sorted(reasons.items()))
    checks = [
        ('agrees_with_redteam_imdo', st['agree_fail'] == 0),
        ('attacker_independent', st['independence_fail'] == 0),
        ('attacks_withheld', st['attack_readbacks'] > 0 and st['attack_shown'] == 0),
        ('rb6_alone_shows_attacks', st['rb6_shown_attack'] > 0),
        ('honest_shown_all', st['honest_shown'] == st['honest_no_third'] > 0),
        ('honest_never_under', st['honest_under'] == 0),
        ('honest_equals_imd', st['honest_ne_imd'] == 0),
        ('third_party_withheld', st['third_withheld'] == st['honest_with_third'] > 0),
        ('hidden_third_matches_journal', st['hide_third_shown'] == st['hide_third'] > 0),
        ('overpay_le_honest_imd', max7 <= maxh),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in (FREEZE, WSIMD, RB6, BASE, RT736)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    fz = load(FREEZE, 'v06_rb_freeze')
    w = load(WSIMD, 'v06_wsimd')
    r6 = load(RB6, 'v06_rb6')
    B = load(BASE, 'rt721_base')
    RT = load(RT736, 'rt736_imdo')
    for mod, names in ((fz, ('v06_readback', 'rb_row')), (w, ('quote_wsimd',)), (r6, ('rb6', 'vectors')),
                       (B, ('core_model',)), (RT, ('quote_imdo', 'fees'))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    for n in ('OWN', 'THIRD', 'INFLATIONS', 'DEFLATE'):
        require(isinstance(getattr(RT, n, None), tuple), 'Red-Team grid constant missing ' + n)
    n6 = r6.vectors(fz)
    require(n6 == 10, ['RB6 vector count', n6])
    n7 = vectors7(fz, r6)
    rows = t732(fz, r6, w, B)
    g = grid(fz, r6, w, B, RT)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rb7-own-descendant-journal/1',
        'decision': {
            'v0.6_rule': ('sigma-ws-imd (sha 442af78a...) + RB1-RB5 (sha cac053d9...) + RB6 (sha 4b6ad5ed...) + RB7: '
                          'quote only if the reported descendants are exactly the signer journal of its own released '
                          'children (txid, base fee, vsize); price from the journal; otherwise withhold.'),
            'freeze_status': 'Readback rule frozen at RB7. sigma formula unchanged since Turn 727.',
            'v0.5_label': 'unchanged: sigma quotes only with descendantcount 1 and an empty journal.',
            'deferred_v0.7': 'pricing children not signed by this wallet; they withhold the quote (delay, no loss).',
            'residual': ('a released own child that never reached the peer can raise the quote by at most its own '
                         'journal fee, which the user already approved; shown on the separate descendant line.'),
        },
        'vectors': {'rb6': [n6, 10], 'rb7': [n7, n7]},
        't732_rows': rows,
        'grid': g,
        'source_sha256': hashes,
        'scope': ('Fee display only. Offline integer arithmetic on Red-Team Turn 732 Core 28 parameters and the Turn 736 '
                  'grid; i_max = incr = minrelay = 1000. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    o, lie = rows['own_honest']['rb7_quote'], rows['base_lie']['rb6_quote']
    print('PASS SIT-BIP-0102 v0.6 RB7 erratum: RB6 vectors %d/10, RB7 vectors %d/%d; T732 peer same %d / grow %d; '
          'own child quoted %d / %d; base lie +%d: RB6 shows %d / %d, RB7 withholds; third-party child, delta and '
          'fabricated child withheld; grid %d states / %d readbacks: matches Red-Team quote_imdo on all, attack '
          'readbacks shown 0/%d (RB6 alone %d), honest no-third %d/%d shown, under 0, third-party withheld %d/%d, '
          'max over %d <= honest sigma-ws-imd %d; %.1fs' % (
              n6, n7, n7, rows['peer_min_sat']['same'], rows['peer_min_sat']['grow'], o['same'], o['grow'], DELTA,
              lie['same'], lie['grow'], g['states'], g['readbacks'], g['attack_readbacks'], g['rb6_shown_attack'],
              g['honest_shown'], g['honest_no_third'], g['third_withheld'], g['honest_with_third'],
              g['rb7_max_over_sat'], g['imd_honest_max_over_sat'], time.time() - T0))


if __name__ == '__main__':
    main()
