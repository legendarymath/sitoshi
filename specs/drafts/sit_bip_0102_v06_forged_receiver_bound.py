#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6: forged-receiver bound for the RB7R+AC freeze (display line LF, no new readback rule).

Surveyor Turn 751 could not yet authenticate the receiving node (TLS verify failed). This file shows the v0.6 freeze
does not depend on that authentication for the AMOUNT it shows, only for whether it shows it.

  Lemma Q  Under RB1-RB6 + RB7 (byte-pinned), the reply's content only decides shown vs withheld. With an empty journal
           the only priced decision is no_descendants, which requires the reply to equal (F, v) exactly; with a
           non-empty journal J the only priced decision is priced_own, which prices (F + sum J fee, v + sum J vsize).
           So for ANY receiver reply the quote is in {None, Q(J)}, where Q(J) = sigma-ws-imd(F, v, V, i_max, F + sum J
           fee, v + sum J vsize) is computable offline before the reply arrives.
  LF       The display shows, beside Q(J), the worst-case excess a forged or stale reply can cause:
             B_rbf(J) = Q(J) - M0,  M0 = Core 28 single-conflict minimum with the original present, no descendants,
                                     1 sat/vB relay, incremental and mempool floors;
             B_abs(J) = Q(J) - ceil(1000 * V / 1000), for a true receiver that no longer holds the original.
           Every true receiver state has a minimum >= M0 (original held) or >= V (original gone), so the excess paid is
           <= B_rbf or <= B_abs, and AC refuses any signed fee above Q(J). A true minimum above Q(J) means Core refuses
           the replacement and nothing is paid.

Gate (offline integer arithmetic; i_max = incr = minrelay = 1000 sat/kvB):
  P  pinned hashes of sigma-ws-imd, RB, RB6, RB7, RB7R, the RB7R+AC freeze and the Red-Team Core model.
  V  11 RB7 vectors and 6 AC vectors re-run.
  T  Turn 747 rows: Q(J) 3,442 / 4,862; M0 636 / 885; B_rbf 2,806 / 3,977; B_abs 3,230 / 4,420;
     Q(empty) 636 / 1,326; B_rbf(empty) 0 / 441.
  G  704 grid points x 4 journals: seeded adversarial readbacks (forged, stale, perturbed, foreign, delta, absent,
     random) yield only None or Q(J); each honest reply is shown; every true state's excess <= bound with equality at
     the no-child uncongested state; AC submits fee Q(J) and refuses Q(J)+1.
Fee display only. No consensus change; R5.4, R8, R9.1 and the RB7R readback rule unchanged.
'''
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_forged_receiver_bound.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
RB7 = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
RB7R = 'specs/drafts/sit_bip_0102_v06_rb7r_receiver_readback.py'
ACF = 'specs/drafts/sit_bip_0102_v06_rb7r_ac_freeze.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
    RB7: 'c4678bdea3c965c259c9d8a1fa33ceb9665a2bc5d36f73866a84879318c42a71',
    RB7R: 'b98e448d596cba878d3cdfee993c376023ddcd294dde226ea7a00f4c5bb66d73',
    ACF: '87821c76c08724ee05ce01e1543ce070c0a15a5db7f1965a3fc454080d993cf1',
    BASE: 'b6567fe808f0c2061d2e037c25bb15f8377590072cc146eb1e9b6ccdf61c98ff',
}
IMAX = 1000
FUZZ = 48
POOLS = (1000, 5000, 50000)
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 forged-receiver bound: ' + json.dumps(msg, default=str)[:1500])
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


class Ctx:
    pass


def q_of(c, F, v, V, J):
    return c.w.quote_wsimd(F, v, V, IMAX, F + sum(j['fee'] for j in J), v + sum(j['vsize'] for j in J))


def m0_of(c, F, v, V):
    return c.B.core_model(F, v, V, F, 1000, 1000, 1000)


def bounds(c, F, v, V, J):
    Q = q_of(c, F, v, V, J)
    M0 = m0_of(c, F, v, V)
    return Q, M0, Q - M0, Q - cdiv(1000 * V, 1000)


def shown(c, F, v, V, J, rb, fees, desc):
    got, why = c.r7.rb7(c.fz, c.r6, rb, F, v, fees, desc, J)
    return (None if got is None else c.w.quote_wsimd(F, v, V, IMAX, *got)), why


def fuzz_reply(rng, c, F, v, J):
    ent = c.r7.ent
    pool = [ent(j['txid'], j['fee'], j['vsize']) for j in J]
    for j in J:
        pool.append(ent(j['txid'], j['fee'] + rng.choice((-1, 1, 1000, 10 ** 6)), j['vsize']))
        pool.append(ent(j['txid'], j['fee'], j['vsize'] + rng.choice((-1, 1))))
        pool.append(ent(j['txid'], j['fee'], j['vsize'], j['fee'] + rng.choice((-2000, 1, 10 ** 6))))
    for k in range(3):
        pool.append(ent('x%d' % k, rng.randrange(0, 10 ** 6), rng.randrange(60, 2000)))
    desc = rng.sample(pool, rng.randrange(0, min(4, len(pool)) + 1))
    r = rng.random()
    if r < 0.8:
        fees = {'base': F, 'modified': F}
    elif r < 0.9:
        fees = {'base': F, 'modified': F + rng.choice((-100, 1, 10 ** 6))}
    else:
        fees = {'base': F + rng.choice((-1, 1, 10 ** 6)), 'modified': F}
    r = rng.random()
    if r < 0.8:
        rb = c.fz.rb_row(1 + len(desc), fees['modified'] + sum(d['modified'] for d in desc),
                         v + sum(d['vsize'] for d in desc))
    elif r < 0.9:
        rb = dict(c.fz.ABSENT)
    else:
        rb = c.fz.rb_row(rng.randint(1, 4), rng.randint(0, 2 * 10 ** 6), rng.randint(1, 5000))
    return rb, fees, desc


def t747(c):
    F, v = 424, 212
    Vs = {'same': 212, 'grow': 442}
    own = [c.r7.jent('a', 2806, 111)]
    out = {}
    for name, J in (('own_journal', own), ('empty_journal', [])):
        row = {}
        for s, V in Vs.items():
            Q, M0, Br, Ba = bounds(c, F, v, V, J)
            row[s] = {'quote_sat': Q, 'm0_sat': M0, 'forged_bound_original_held_sat': Br,
                      'forged_bound_original_gone_sat': Ba}
        out[name] = row
    o, e = out['own_journal'], out['empty_journal']
    want_o = {'same': (3442, 636, 2806, 3230), 'grow': (4862, 885, 3977, 4420)}
    want_e = {'same': (636, 636, 0, 424), 'grow': (1326, 885, 441, 884)}
    for s in Vs:
        for row, want in ((o, want_o), (e, want_e)):
            got = (row[s]['quote_sat'], row[s]['m0_sat'], row[s]['forged_bound_original_held_sat'],
                   row[s]['forged_bound_original_gone_sat'])
            require(got == want[s], ['T747 row', s, got, want[s]])
    return out


def grid(c):
    rng = random.Random(752)
    st = {k: 0 for k in ('points', 'journals', 'fuzz_replies', 'fuzz_shown', 'fuzz_other_amount',
                          'honest_shown', 'honest_total', 'true_states', 'true_paid', 'true_refused',
                          'bound_fail', 'tight_rbf', 'tight_abs', 'q_below_m0', 'ac_fail')}
    reasons = {}
    max_rbf = max_abs = 0
    prev = {('p', 0): 10 ** 9}
    for v in range(110, 1501, 139):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                st['points'] += 1
                fc = max(1, cdiv(10000 * (v + 111), 1000) - F)
                journals = ([], [c.r7.jent('a', fc, 111)],
                            [c.r7.jent('a', fc, 111), c.r7.jent('b', 500, 100)],
                            [c.r7.jent('a', 10 ** 6, 154)])
                for J in journals:
                    st['journals'] += 1
                    Q, M0, Br, Ba = bounds(c, F, v, V, J)
                    if Q < M0:
                        st['q_below_m0'] += 1
                    max_rbf, max_abs = max(max_rbf, Br), max(max_abs, Ba)
                    # honest reply from a receiver holding exactly the journal
                    desc = [c.r7.ent(j['txid'], j['fee'], j['vsize']) for j in J]
                    fees = {'base': F, 'modified': F}
                    rb = c.r7.readback_of(c.fz, fees, v, desc)
                    q, _ = shown(c, F, v, V, J, rb, fees, desc)
                    st['honest_total'] += 1
                    if q == Q:
                        st['honest_shown'] += 1
                    # adversarial replies
                    for _ in range(FUZZ):
                        rb, fees, desc = fuzz_reply(rng, c, F, v, J)
                        q, why = shown(c, F, v, V, J, rb, fees, desc)
                        reasons[why] = reasons.get(why, 0) + 1
                        st['fuzz_replies'] += 1
                        if q is not None:
                            st['fuzz_shown'] += 1
                            if q != Q:
                                st['fuzz_other_amount'] += 1
                    # true receiver states
                    sj = sum(j['fee'] for j in J)
                    for dtrue in sorted({F, F + sj, F + 500, F + sj + 20000, F + 10 ** 6}):
                        for pool in POOLS:
                            st['true_states'] += 1
                            core = c.B.core_model(F, v, V, dtrue, 1000, 1000, pool)
                            if Q >= core:
                                st['true_paid'] += 1
                                if Q - core > Br:
                                    st['bound_fail'] += 1
                                if dtrue == F and pool == 1000 and Q - core == Br:
                                    st['tight_rbf'] += 1
                            else:
                                st['true_refused'] += 1
                    for pool in POOLS:
                        st['true_states'] += 1
                        floor = cdiv(max(1000, pool) * V, 1000)
                        if Q >= floor:
                            st['true_paid'] += 1
                            if Q - floor > Ba:
                                st['bound_fail'] += 1
                            if pool == 1000 and Q - floor == Ba:
                                st['tight_abs'] += 1
                        else:
                            st['true_refused'] += 1
                    # AC caps the signed fee at Q
                    for fee, want in ((Q, 'submit'), (Q + 1, 'over_cap')):
                        got = c.ac.ac([('p', 0)], [10 ** 9 - fee], prev, Q)
                        if got != (fee, want):
                            st['ac_fail'] += 1
    st['max_forged_bound_original_held_sat'] = max_rbf
    st['max_forged_bound_original_gone_sat'] = max_abs
    st['reasons'] = dict(sorted(reasons.items()))
    checks = [
        ('lemma_q_only_journal_amount', st['fuzz_other_amount'] == 0 and st['fuzz_shown'] > 0),
        ('fuzz_withholds_some', st['fuzz_shown'] < st['fuzz_replies']),
        ('honest_reply_shown', st['honest_shown'] == st['honest_total'] > 0),
        ('quote_at_least_m0', st['q_below_m0'] == 0),
        ('excess_within_bound', st['bound_fail'] == 0),
        ('bound_tight_original_held', st['tight_rbf'] == st['journals']),
        ('bound_tight_original_gone', st['tight_abs'] == st['journals']),
        ('ac_caps_at_quote', st['ac_fail'] == 0),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in PINNED}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    c = Ctx()
    c.fz = load(FREEZE, 'v06_rb_freeze')
    c.w = load(WSIMD, 'v06_wsimd')
    c.r6 = load(RB6, 'v06_rb6')
    c.r7 = load(RB7, 'v06_rb7')
    c.ac = load(ACF, 'v06_rb7r_ac')
    c.B = load(BASE, 'rt721_base')
    for mod, names in ((c.fz, ('rb_row',)), (c.w, ('quote_wsimd',)), (c.r6, ('rb6',)),
                       (c.r7, ('rb7', 'vectors7', 'ent', 'jent', 'readback_of')), (c.ac, ('ac', 'ac_vectors')),
                       (c.B, ('core_model',))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    require(isinstance(getattr(c.fz, 'ABSENT', None), dict), 'missing RB ABSENT row')
    n7 = c.r7.vectors7(c.fz, c.r6)
    require(n7 == 11, ['RB7 vector count', n7])
    nac = c.ac.ac_vectors()
    require(nac == 6, ['AC vector count', nac])
    rows = t747(c)
    g = grid(c)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-forged-receiver-bound/1',
        'decision': {
            'lemma_q': ('Under RB1-RB6 + RB7 the shown quote is None or Q(J) for every receiver reply; the reply decides '
                        'only whether the quote is shown.'),
            'display_line_LF': ('Show B_rbf(J) = Q(J) - M0 (original held) and B_abs(J) = Q(J) - V (original gone) '
                                'beside the quote as the maximum excess a forged or stale receiver reply can cause.'),
            'endpoint_authentication': ('Affects liveness and precision only. Turn 751 TLS binding remains useful but '
                                        'is not required for the amount bound.'),
            'readback_rule': 'unchanged: frozen at RB7R; AC unchanged.',
            'deferred_v0.7': 'pricing children not signed by this wallet.',
        },
        'vectors': {'rb7': [n7, 11], 'ac': [nac, 6]},
        't747_rows': rows,
        'grid': g,
        'source_sha256': hashes,
        'scope': ('Fee display only. Offline integer arithmetic with the Red-Team Turn 721 Core 28 single-conflict model; '
                  'i_max = incr = minrelay = 1000 sat/kvB; extra inputs of a grown replacement are confirmed. No '
                  'consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    o, e = rows['own_journal'], rows['empty_journal']
    print('PASS SIT-BIP-0102 v0.6 forged-receiver bound: RB7 vectors %d/11, AC %d/6; T747 Q(J) %d / %d, bound held %d / '
          '%d, gone %d / %d; Q(empty) %d / %d, bound held %d / %d; grid %d points x 4 journals, %d adversarial replies: '
          'shown %d, other amount 0; honest shown %d/%d; %d true states, paid %d, refused %d, excess > bound 0, tight '
          '%d/%d; AC caps at Q; %.1fs' % (
              n7, nac, o['same']['quote_sat'], o['grow']['quote_sat'],
              o['same']['forged_bound_original_held_sat'], o['grow']['forged_bound_original_held_sat'],
              o['same']['forged_bound_original_gone_sat'], o['grow']['forged_bound_original_gone_sat'],
              e['same']['quote_sat'], e['grow']['quote_sat'], e['same']['forged_bound_original_held_sat'],
              e['grow']['forged_bound_original_held_sat'], g['points'], g['fuzz_replies'], g['fuzz_shown'],
              g['honest_shown'], g['honest_total'], g['true_states'], g['true_paid'], g['true_refused'],
              g['tight_rbf'], g['journals'], time.time() - T0))


if __name__ == '__main__':
    main()
