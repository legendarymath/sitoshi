#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6: replay of Red-Team Turn 758 (own_alternatives) against the frozen RB7 text. No new rule.

Red-Team Turn 758 re-implemented RB7 with an outpoint-presence check (a journal entry counts as present if ANY
reported child spends its outpoint) and found a 47,194 sat underquote when the wallet signed two conflicting
children a (2,806 sat) and b (50,000 sat) and the coordinator holds a while the peer holds b. It proposed RB7a
(price the highest journaled fee per outpoint).

The frozen Turn 742 text (sha c4678bde...) is stricter. RB7c: a txid in J that is not reported -> no quote.
Conflicting children can never both sit in one honest mempool, so with J = {a, b} every honest reply withholds
(own_descendant_missing), whichever node is read. The underquote belongs to the re-implementation only.

RB7a is rejected for v0.6: with receiver readback (RB7R) and a receiver holding a, it prices b and overquotes that
receiver by b - a. That is a funds-side error, which the v0.6 freeze policy forbids.

A forged reply listing both a and b is shown at Q(J) = sigma-ws-imd(F + a + b, v + 2*111), which is exactly
Lemma Q of Turn 756; LF already displays Q(J) - M0 as the forged-reply excess, and AC caps the signed fee at Q(J).
Candidate for v0.7 (not v0.6): signer-side journal conflict check JC, withhold offline when J holds two entries
spending the same outpoint, removing the forged-reply exposure to superseded alternatives.

Gate (offline integer arithmetic; Core 28 single-conflict model from Red-Team Turn 721; incr = minrelay = 1000):
  P  pinned hashes: RB freeze, sigma-ws-imd, RB6, RB7, RB7R, RB7R+AC freeze, LF bound, Turn 759 handoff, RT721 base.
  V  11 RB7 vectors and 6 AC vectors re-run; 6 new alternative-journal vectors.
  T  Turn 747 parameters (F 424, v 212, child vsize 111, V 212 / 442): Red-Team's four readings and the frozen rule.
  G  grid of fee pairs x node holdings x readers: frozen RB7 never shows an honest alternative state; the
     outpoint-presence variant underquotes from coordinator readback exactly by the fee gap; RB7a overquotes a
     receiver holding the cheaper child exactly by the fee gap; forged both-children replies show only Q(J).
Fee display only. No consensus change; R5.4, R8, R9.1, RB7R, AC and LF unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rt758_alternatives_replay.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
RB7 = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
RB7R = 'specs/drafts/sit_bip_0102_v06_rb7r_receiver_readback.py'
ACF = 'specs/drafts/sit_bip_0102_v06_rb7r_ac_freeze.py'
LF = 'specs/drafts/sit_bip_0102_v06_forged_receiver_bound.py'
HANDOFF = 'specs/drafts/sit_bip_v06_architect_handoff.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
RT758 = 'implementation/redteam/sweep_0102_v06_rb7_live_two_node_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
    RB7: 'c4678bdea3c965c259c9d8a1fa33ceb9665a2bc5d36f73866a84879318c42a71',
    RB7R: 'b98e448d596cba878d3cdfee993c376023ddcd294dde226ea7a00f4c5bb66d73',
    ACF: '87821c76c08724ee05ce01e1543ce070c0a15a5db7f1965a3fc454080d993cf1',
    LF: '05623027d8eae604f94007e82e6c268d123a646397780a43b40d26e1b96541fd',
    HANDOFF: 'dfeed4ed568e697389ada5d55c38b6ef1eaaa5bb935eeb6f017372a7bbe06edd',
    BASE: 'b6567fe808f0c2061d2e037c25bb15f8377590072cc146eb1e9b6ccdf61c98ff',
}
IMAX = 1000
VC = 111
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RT758 alternatives replay: ' + json.dumps(msg, default=str)[:1500])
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


def frozen(c, F, v, J, held):
    '''Frozen RB1-RB7 on an honest reply listing exactly the txids in held (subset of J).'''
    fee = {j['txid']: j for j in J}
    desc = [c.r7.ent(t, fee[t]['fee'], fee[t]['vsize']) for t in held]
    fees = {'base': F, 'modified': F}
    rb = c.r7.readback_of(c.fz, fees, v, desc)
    return c.r7.rb7(c.fz, c.r6, rb, F, v, fees, desc, J)


def rt_variant(F, J, outpoint, held, V, mode):
    '''Red-Team Turn 758 reading: outpoint presence; rb7 prices held children, rb7a the max per present outpoint.'''
    fee = {j['txid']: j['fee'] for j in J}
    present = {outpoint[t] for t in held}
    if any(outpoint[j['txid']] not in present for j in J):
        return None
    if mode == 'rb7':
        own = sum(fee[t] for t in held)
    else:
        own = sum(max(j['fee'] for j in J if outpoint[j['txid']] == op) for op in present)
    return F + own + cdiv(1000 * V, 1000)


def rt_peer_min(F, J, held, V):
    fee = {j['txid']: j['fee'] for j in J}
    return F + sum(fee[t] for t in held) + cdiv(1000 * V, 1000)


def q_of(c, F, v, V, J):
    return c.w.quote_wsimd(F, v, V, IMAX, F + sum(j['fee'] for j in J), v + sum(j['vsize'] for j in J))


def alt_vectors(c):
    F, v = 778, 169
    J = [c.r7.jent('a', 2462, VC), c.r7.jent('b', 50000, VC)]
    cases = [((), 'own_descendant_missing'), (('a',), 'own_descendant_missing'),
             (('b',), 'own_descendant_missing'), (('a', 'b'), 'priced_own')]
    for held, want in cases:
        got, why = frozen(c, F, v, J, held)
        require(why == want, ['alt vector', held, why, want])
        if want == 'priced_own':
            require(got == (F + 52462, v + 2 * VC), ['alt vector basis', got])
    J1 = [c.r7.jent('a', 2462, VC)]
    got, why = frozen(c, F, v, J1, ('a',))
    require(why == 'priced_own' and got == (F + 2462, v + VC), ['single-child control', why, got])
    got, why = frozen(c, F, v, [c.r7.jent('b', 50000, VC)], ('b',))
    require(why == 'priced_own', ['retired-a control', why])
    return len(cases) + 2


def t747(c):
    F, v, A, Bf = 424, 212, 2806, 50000
    J = [c.r7.jent('a', A, VC), c.r7.jent('b', Bf, VC)]
    op = {'a': 0, 'b': 0}
    out = {}
    for s, V in (('same', 212), ('grow', 442)):
        core = {h: c.B.core_model(F, v, V, F + f, 1000, 1000, 1000) for h, f in (('a', A), ('b', Bf))}
        row = {'core_min_holding_a': core['a'], 'core_min_holding_b': core['b']}
        # Red-Team live phase: coordinator holds a, peer (receiver) holds b
        row['rt_rb7_coordinator_gap'] = rt_variant(F, J, op, ('a',), V, 'rb7') - rt_peer_min(F, J, ('b',), V)
        row['rt_rb7a_coordinator_gap'] = rt_variant(F, J, op, ('a',), V, 'rb7a') - rt_peer_min(F, J, ('b',), V)
        row['rt_rb7_rb7r_gap'] = rt_variant(F, J, op, ('b',), V, 'rb7') - rt_peer_min(F, J, ('b',), V)
        # reverse: receiver holds a, read under RB7R
        row['rt_rb7a_receiver_a_gap'] = rt_variant(F, J, op, ('a',), V, 'rb7a') - rt_peer_min(F, J, ('a',), V)
        row['rt_rb7a_receiver_a_wsimd_over_core'] = (
            c.w.quote_wsimd(F, v, V, IMAX, F + Bf, v + VC) - core['a'])
        row['frozen'] = {k: frozen(c, F, v, J, h)[1] for k, h in
                         (('coordinator_a', ('a',)), ('receiver_b', ('b',)), ('receiver_empty', ()))}
        qj = q_of(c, F, v, V, J)
        m0 = c.B.core_model(F, v, V, F, 1000, 1000, 1000)
        got, why = frozen(c, F, v, J, ('a', 'b'))
        row['forged_both'] = {'decision': why, 'quote_sat': c.w.quote_wsimd(F, v, V, IMAX, *got),
                              'q_j_sat': qj, 'lf_bound_original_held_sat': qj - m0}
        require(row['rt_rb7_coordinator_gap'] == A - Bf == -47194, ['T747 RT underquote', s, row])
        require(row['rt_rb7a_coordinator_gap'] == 0 and row['rt_rb7_rb7r_gap'] == 0, ['T747 RT exact', s, row])
        require(row['rt_rb7a_receiver_a_gap'] == Bf - A == 47194, ['T747 RB7a overquote', s, row])
        require(row['rt_rb7a_receiver_a_wsimd_over_core'] >= 47194, ['T747 RB7a wsimd', s, row])
        require(set(row['frozen'].values()) == {'own_descendant_missing'}, ['T747 frozen withholds', s, row])
        require(why == 'priced_own' and row['forged_both']['quote_sat'] == qj, ['T747 forged both = Q(J)', s, row])
        require(core['b'] > core['a'], ['core order', s, core])
        out[s] = row
    return out


def grid(c):
    st = {k: 0 for k in ('states', 'frozen_shown_honest', 'rt_coord_under', 'rt_coord_under_exact',
                          'rb7a_over', 'rb7a_over_exact', 'rb7r_rt_exact', 'forged_both', 'forged_other_amount')}
    fees = (500, 2806, 50000, 10 ** 6)
    for v in range(110, 1501, 278):
        for V in sorted({v, 2 * v + 3}):
            for r in (1000, 4600):
                F = cdiv(r * v, 1000)
                for fa, fb in product(fees, fees):
                    if fa == fb:
                        continue
                    J = [c.r7.jent('a', fa, VC), c.r7.jent('b', fb, VC)]
                    op = {'a': 0, 'b': 0}
                    qj = q_of(c, F, v, V, J)
                    for coord, recv in product(((), ('a',), ('b',)), repeat=2):
                        st['states'] += 1
                        for held in (coord, recv):
                            if frozen(c, F, v, J, held)[0] is not None:
                                st['frozen_shown_honest'] += 1
                        if coord and recv and coord != recv:
                            gap = rt_variant(F, J, op, coord, V, 'rb7') - rt_peer_min(F, J, recv, V)
                            fee = {'a': fa, 'b': fb}
                            if gap < 0:
                                st['rt_coord_under'] += 1
                                if gap == fee[coord[0]] - fee[recv[0]]:
                                    st['rt_coord_under_exact'] += 1
                        if recv:
                            if rt_variant(F, J, op, recv, V, 'rb7') == rt_peer_min(F, J, recv, V):
                                st['rb7r_rt_exact'] += 1
                            over = rt_variant(F, J, op, recv, V, 'rb7a') - rt_peer_min(F, J, recv, V)
                            fee = {'a': fa, 'b': fb}
                            if over > 0:
                                st['rb7a_over'] += 1
                                if over == max(fa, fb) - fee[recv[0]]:
                                    st['rb7a_over_exact'] += 1
                    got, why = frozen(c, F, v, J, ('a', 'b'))
                    st['forged_both'] += 1
                    if got is None or c.w.quote_wsimd(F, v, V, IMAX, *got) != qj:
                        st['forged_other_amount'] += 1
    checks = [
        ('frozen_never_shows_honest_alternatives', st['frozen_shown_honest'] == 0),
        ('rt_coordinator_underquote_reproduced', st['rt_coord_under'] > 0
         and st['rt_coord_under_exact'] == st['rt_coord_under']),
        ('rt_rb7_exact_under_rb7r', st['rb7r_rt_exact'] > 0),
        ('rb7a_overquotes_cheaper_receiver', st['rb7a_over'] > 0 and st['rb7a_over_exact'] == st['rb7a_over']),
        ('forged_both_only_q_j', st['forged_other_amount'] == 0 and st['forged_both'] > 0),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in PINNED}
    hashes['self'] = sha(SELF)
    hashes['rt758_unpinned'] = sha(RT758) if (ROOT / RT758).is_file() else None
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    c = Ctx()
    c.fz = load(FREEZE, 'v06_rb_freeze')
    c.w = load(WSIMD, 'v06_wsimd')
    c.r6 = load(RB6, 'v06_rb6')
    c.r7 = load(RB7, 'v06_rb7')
    c.ac = load(ACF, 'v06_rb7r_ac')
    c.B = load(BASE, 'rt721_base')
    for mod, names in ((c.fz, ('rb_row', 'v06_readback')), (c.w, ('quote_wsimd',)), (c.r6, ('rb6',)),
                       (c.r7, ('rb7', 'vectors7', 'ent', 'jent', 'readback_of')), (c.ac, ('ac', 'ac_vectors')),
                       (c.B, ('core_model',))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    n7 = c.r7.vectors7(c.fz, c.r6)
    require(n7 == 11, ['RB7 vector count', n7])
    nac = c.ac.ac_vectors()
    require(nac == 6, ['AC vector count', nac])
    nalt = alt_vectors(c)
    rows = t747(c)
    g = grid(c)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rt758-alternatives-replay/1',
        'decision': {
            'rt758_underquote': ('Not a defect of frozen RB7. RB7c withholds when any journaled txid is unreported; two '
                                 'conflicting own children are never both reported by an honest node, so the frozen '
                                 'rule withholds. The -47,194 sat gap comes from the outpoint-presence re-implementation.'),
            'rb7a': ('Rejected for v0.6. Under RB7R with a receiver holding the cheaper child it overquotes by the fee '
                     'gap (47,194 sat at Turn 747 parameters).'),
            'liveness_cost': ('With superseded alternatives in J the quote stays withheld until the wallet resolves '
                              'which child confirmed or drops out (delay, no funds at risk).'),
            'v0.6_status': 'unchanged: sigma-ws-imd + RB1-RB7 + RB7R + AC + LF, all hash-pinned.',
            'deferred_v0.7': ['pricing children not signed by this wallet',
                              'JC: offline withhold when J holds two entries spending one outpoint',
                              'journal retirement of superseded own alternatives'],
        },
        'vectors': {'rb7': [n7, 11], 'ac': [nac, 6], 'alternatives': [nalt, nalt]},
        't747_rows': rows,
        'grid': g,
        'source_sha256': hashes,
        'scope': ('Fee display only. Offline integer arithmetic; Red-Team Turn 721 Core 28 single-conflict model; '
                  'incr = minrelay = 1000 sat/kvB. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    s, gr = rows['same'], rows['grow']
    print('PASS SIT-BIP-0102 v0.6 RT758 alternatives replay: RB7 %d/11, AC %d/6, alternatives %d/%d; T747 frozen RB7 '
          'withholds coordinator-a, receiver-b, receiver-empty; RT outpoint RB7 coordinator gap %d, under RB7R %d; '
          'RB7a receiver-a over %d (wsimd over Core %d / %d); forged a+b shown only at Q(J) %d / %d (LF %d / %d); '
          'grid %d states: frozen honest shown 0, RT under %d exact, RB7a over %d exact; %.1fs' % (
              n7, nac, nalt, nalt, s['rt_rb7_coordinator_gap'], s['rt_rb7_rb7r_gap'], s['rt_rb7a_receiver_a_gap'],
              s['rt_rb7a_receiver_a_wsimd_over_core'], gr['rt_rb7a_receiver_a_wsimd_over_core'],
              s['forged_both']['q_j_sat'], gr['forged_both']['q_j_sat'],
              s['forged_both']['lf_bound_original_held_sat'], gr['forged_both']['lf_bound_original_held_sat'],
              g['states'], g['rt_coord_under'], g['rb7a_over'], time.time() - T0))


if __name__ == '__main__':
    main()
