#!/usr/bin/env python3
'''Red-Team closure audit of the frozen SIT-BIP-0102 v0.6 fee-display stack (sigma-ws-imd + RB1-RB7 + AC).

Turn 758 reported a 47,194 sat RB7 underquote. Turn 762 showed the gap came from the Red-Team re-implementation,
which counted a journal entry as present when any reported child spent its outpoint. The frozen RB7c withholds
when any journaled txid is missing. This audit drops the re-implementation and calls the hash-pinned modules.

  P  pins: RB freeze, sigma-ws-imd, RB6, RB7, RB7R+AC freeze, Red-Team Turn 721 Core 28 model.
  V  RB7 11 vectors and AC 6 vectors re-run from the pinned modules.
  R  retraction: Turn 747 alternatives (A 2,806 / B 50,000 sat). The outpoint-only reading reproduces -47,194 sat;
     frozen RB7 withholds for coordinator-A, receiver-B and empty receivers.
  S  shown-amount closure: seeded adversarial replies (dropped, foreign, swapped and duplicated children, base and
     vsize lies, child and parent fee deltas, arbitrary inclusive totals, original absent). Every shown quote must
     equal Q(J) = sigma-ws-imd(F + sum J fee, v + sum J vsize).
  H  honest liveness: a reply listing exactly J is shown at Q(J), and Q(J) >= the Core 28 single-conflict minimum
     for mempool floors up to s_lo + incr (term-by-term dominance, checked at every point). Floors above that are
     counted only; they are outside the v0.6 label (delay, AC prevents overpayment).
  A  AC: across random transactions, submit implies 0 <= fee <= shown quote; fee = cap submits, cap + 1 refused.
Fee display only. Consensus, R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'implementation/redteam/sweep_0102_v06_frozen_stack_closure_audit.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
RB7 = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
ACF = 'specs/drafts/sit_bip_0102_v06_rb7r_ac_freeze.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
    RB7: 'c4678bdea3c965c259c9d8a1fa33ceb9665a2bc5d36f73866a84879318c42a71',
    ACF: '87821c76c08724ee05ce01e1543ce070c0a15a5db7f1965a3fc454080d993cf1',
    BASE: 'b6567fe808f0c2061d2e037c25bb15f8377590072cc146eb1e9b6ccdf61c98ff',
}
IMAX = 1000
INCR = 1000
MINRELAY = 1000
VC = 111
SEED = 758762
TRIALS = 30000
REPLIES_PER_TRIAL = 4
AC_TRIALS = 20000
KINDS = ('honest', 'shuffle', 'drop', 'foreign', 'swap', 'dup', 'lie_base', 'lie_vsize', 'delta_child',
         'delta_parent')
T0 = time.time()


def fail(msg):
    print('FAIL Red-Team v0.6 frozen-stack closure audit: ' + json.dumps(msg, default=str)[:1500])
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


class M:
    pass


def decide(m, F, v, fees, rb, desc, J):
    return m.r7.rb7(m.fz, m.r6, rb, F, v, fees, desc, J)


def honest_rb(m, F, v, desc):
    fees = {'base': F, 'modified': F}
    return fees, m.r7.readback_of(m.fz, fees, v, desc)


def q_of(m, F, v, V, J):
    return m.w.quote_wsimd(F, v, V, IMAX, F + sum(j['fee'] for j in J), v + sum(j['vsize'] for j in J))


def outpoint_only(F, J, op, held, V):
    '''The withdrawn Turn 758 reading: a journal entry counts as present if any held child spends its outpoint.'''
    present = {op[t] for t in held}
    if any(op[j['txid']] not in present for j in J):
        return None
    fee = {j['txid']: j['fee'] for j in J}
    return F + sum(fee[t] for t in held) + cdiv(INCR * V, 1000)


def retraction(m):
    F, v, A, B = 424, 212, 2806, 50000
    J = [m.r7.jent('a', A, VC), m.r7.jent('b', B, VC)]
    op = {'a': 0, 'b': 0}
    out = {}
    for s, V in (('same', 212), ('grow', 442)):
        peer_b = F + B + cdiv(INCR * V, 1000)
        gap = outpoint_only(F, J, op, ('a',), V) - peer_b
        frozen = {}
        for name, held in (('coordinator_a', ('a',)), ('receiver_b', ('b',)), ('receiver_empty', ())):
            desc = [m.r7.ent(t, {'a': A, 'b': B}[t], VC) for t in held]
            fees, rb = honest_rb(m, F, v, desc)
            got, why = decide(m, F, v, fees, rb, desc, J)
            frozen[name] = why
            require(got is None, ['frozen RB7 showed an alternative state', s, name, why])
        require(gap == A - B == -47194, ['outpoint-only gap', s, gap])
        require(set(frozen.values()) == {'own_descendant_missing'}, ['frozen reasons', s, frozen])
        out[s] = {'outpoint_only_gap_sat': gap, 'frozen': frozen, 'q_j_if_both_reported_sat': q_of(m, F, v, V, J)}
    return out


def mutate(rng, m, kind, fees, desc):
    if kind == 'shuffle':
        rng.shuffle(desc)
    elif kind == 'drop' and desc:
        desc.pop(rng.randrange(len(desc)))
    elif kind == 'foreign':
        desc.append(m.r7.ent('f%d' % rng.randrange(1000), rng.randint(1, 2 * 10 ** 6), rng.randint(61, 4000)))
    elif kind == 'swap' and desc:
        i = rng.randrange(len(desc))
        desc[i] = dict(desc[i], txid='x%d' % rng.randrange(1000))
    elif kind == 'dup' and desc:
        desc.append(dict(desc[rng.randrange(len(desc))]))
    elif kind == 'lie_base' and desc:
        i = rng.randrange(len(desc))
        b = max(0, desc[i]['base'] + rng.choice((-1, 1, 1000, 10 ** 6, -desc[i]['base'])))
        desc[i] = dict(desc[i], base=b, modified=b)
    elif kind == 'lie_vsize' and desc:
        i = rng.randrange(len(desc))
        desc[i] = dict(desc[i], vsize=max(1, desc[i]['vsize'] + rng.choice((-1, 1, 50, -50))))
    elif kind == 'delta_child' and desc:
        i = rng.randrange(len(desc))
        desc[i] = dict(desc[i], modified=desc[i]['modified'] + rng.choice((1, 1000, 10 ** 6)))
    elif kind == 'delta_parent':
        x = rng.choice((1, 1000, 10 ** 6))
        if rng.random() < 0.5:
            fees = dict(fees, modified=fees['modified'] + x)
        else:
            fees = {'base': fees['base'] + x, 'modified': fees['modified'] + x}
    return fees, desc


def closure(m, rng):
    st = {'trials': 0, 'replies': 0, 'shown': 0, 'withheld': 0, 'other_amount': 0, 'honest_exact': 0,
          'honest_shown': 0, 'honest_under_label': 0, 'beyond_label_points': 0, 'beyond_label_under': 0}
    reasons = {}
    example = None
    for _ in range(TRIALS):
        st['trials'] += 1
        v = rng.randint(110, 2000)
        r = rng.choice((1000, 2000, 4600, 25000, rng.randint(1000, 100000)))
        F = cdiv(r * v, 1000)
        V = rng.choice((v, v + 43, 2 * v + 3, 3 * v))
        J = [m.r7.jent('o%d' % i, rng.choice((1, 154, 500, 2806, 50000, 10 ** 6, rng.randint(1, 2 * 10 ** 6))),
                       rng.choice((61, 111, 169, rng.randint(61, 4000)))) for i in range(rng.randint(0, 3))]
        Q = q_of(m, F, v, V, J)
        require(Q is not None, ['Q(J) undefined', F, v, V, J])
        exact = [m.r7.ent(j['txid'], j['fee'], j['vsize']) for j in J]
        fees, rb = honest_rb(m, F, v, exact)
        got, why = decide(m, F, v, fees, rb, exact, J)
        st['honest_exact'] += 1
        if got is not None and m.w.quote_wsimd(F, v, V, IMAX, *got) == Q:
            st['honest_shown'] += 1
        dfee = F + sum(j['fee'] for j in J)
        dsize = v + sum(j['vsize'] for j in J)
        s_lo = max((1000 * F) // v, (1000 * dfee) // dsize)
        for pool in (MINRELAY, s_lo + INCR):
            if Q < m.B.core_model(F, v, V, dfee, INCR, MINRELAY, pool):
                st['honest_under_label'] += 1
        st['beyond_label_points'] += 1
        if Q < m.B.core_model(F, v, V, dfee, INCR, MINRELAY, s_lo + INCR + 1000):
            st['beyond_label_under'] += 1
        for _ in range(REPLIES_PER_TRIAL):
            fees = {'base': F, 'modified': F}
            desc = [m.r7.ent(j['txid'], j['fee'], j['vsize']) for j in J]
            for _ in range(rng.randint(1, 3)):
                fees, desc = mutate(rng, m, rng.choice(KINDS), fees, desc)
            mode = rng.random()
            if mode < 0.8:
                rb = m.r7.readback_of(m.fz, fees, v, desc)
            elif mode < 0.95:
                rb = m.fz.rb_row(rng.randint(1, 5), F + rng.randint(-100, 3 * 10 ** 6), v + rng.randint(-10, 9000))
            else:
                rb = dict(m.fz.ABSENT)
            got, why = decide(m, F, v, fees, rb, desc, J)
            st['replies'] += 1
            reasons[why] = reasons.get(why, 0) + 1
            if got is None:
                st['withheld'] += 1
                continue
            st['shown'] += 1
            shown = m.w.quote_wsimd(F, v, V, IMAX, *got)
            if shown != Q:
                st['other_amount'] += 1
                if example is None:
                    example = {'F': F, 'v': v, 'V': V, 'J': J, 'desc': desc, 'fees': fees, 'rb': rb,
                               'why': why, 'shown': shown, 'q_j': Q}
    st['reasons'] = dict(sorted(reasons.items()))
    checks = [
        ('shown_amount_is_q_j', st['other_amount'] == 0),
        ('some_shown', st['shown'] > 0),
        ('some_withheld', st['withheld'] > 0),
        ('honest_exact_always_shown', st['honest_shown'] == st['honest_exact'] > 0),
        ('honest_never_under_core_within_label', st['honest_under_label'] == 0),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['closure', bad, st, example])
    return st


def ac_fuzz(m, rng):
    st = {'txs': 0, 'submit': 0, 'over_cap_refused': 0, 'other_refusals': 0, 'boundary_pairs': 0, 'violations': 0}
    for _ in range(AC_TRIALS):
        prev = {('p%d' % i, i % 2): rng.randint(1, 10 ** 7) for i in range(4)}
        keys = list(prev)
        ins = [rng.choice(keys + [('u', 0)]) for _ in range(rng.randint(1, 4))]
        cap = rng.choice((None, rng.randint(0, 10 ** 6)))
        total = sum(prev.get(k, 0) for k in ins)
        outs = [max(0, total - rng.randint(0, 2 * 10 ** 6))]
        fee, d = m.ac.ac(ins, outs, prev, cap)
        st['txs'] += 1
        if d == 'submit':
            st['submit'] += 1
            if cap is None or fee is None or not (0 <= fee <= cap):
                st['violations'] += 1
        elif d == 'over_cap':
            st['over_cap_refused'] += 1
        else:
            st['other_refusals'] += 1
        if cap is not None and prev[keys[0]] >= cap + 1:
            val = prev[keys[0]]
            a = m.ac.ac([keys[0]], [val - cap], prev, cap)
            b = m.ac.ac([keys[0]], [val - cap - 1], prev, cap)
            st['boundary_pairs'] += 1
            if a != (cap, 'submit') or b != (cap + 1, 'over_cap'):
                st['violations'] += 1
    require(st['violations'] == 0 and st['submit'] > 0 and st['boundary_pairs'] > 0, ['AC fuzz', st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in PINNED}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    m = M()
    m.fz = load(FREEZE, 'v06_rb_freeze')
    m.w = load(WSIMD, 'v06_wsimd')
    m.r6 = load(RB6, 'v06_rb6')
    m.r7 = load(RB7, 'v06_rb7')
    m.ac = load(ACF, 'v06_rb7r_ac')
    m.B = load(BASE, 'rt721_base')
    for mod, names in ((m.fz, ('rb_row', 'v06_readback')), (m.w, ('quote_wsimd',)), (m.r6, ('rb6',)),
                       (m.r7, ('rb7', 'vectors7', 'ent', 'jent', 'readback_of')), (m.ac, ('ac', 'ac_vectors')),
                       (m.B, ('core_model',))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    require(isinstance(getattr(m.fz, 'ABSENT', None), dict), 'missing ABSENT row')
    n7 = m.r7.vectors7(m.fz, m.r6)
    require(n7 == 11, ['RB7 vector count', n7])
    nac = m.ac.ac_vectors()
    require(nac == 6, ['AC vector count', nac])
    rng = random.Random(SEED)
    rt = retraction(m)
    cl = closure(m, rng)
    ac = ac_fuzz(m, rng)
    record = {
        'schema': 'sitoshi/redteam-sit-bip-0102-v06-frozen-stack-closure/1',
        'role': 'Red-Team',
        'decision': {
            'turn_758_finding': ('Withdrawn. The -47,194 sat gap belongs to the outpoint-only re-implementation; the '
                                 'frozen RB7c withholds whenever a journaled txid is unreported.'),
            'v0.6_veto': 'Lifted for SIT-BIP-0102 v0.6 fee display: sigma-ws-imd + RB1-RB7 + RB7R + AC + LF.',
            'deferred_v0.7_liveness': ['journal retirement or JC check for superseded own alternatives',
                                       'pricing children not signed by this wallet',
                                       'receiver mempool floors above s_lo + incr'],
        },
        'vectors': {'rb7': [n7, 11], 'ac': [nac, 6]},
        'retraction_t747': rt,
        'closure': cl,
        'ac_fuzz': ac,
        'seed': SEED,
        'source_sha256': hashes,
        'scope': ('Fee display only. Offline integer arithmetic on pinned modules; Core 28 single-conflict model from '
                  'Red-Team Turn 721; i_max = incr = minrelay = 1000 sat/kvB. Consensus, R5.4, R8, R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team v0.6 frozen-stack closure: RB7 %d/11, AC %d/6; T747 outpoint-only gap %d sat withdrawn, '
          'frozen RB7 withholds 3/3 alternative states; %d adversarial replies: shown %d, withheld %d, other amount %d; '
          'honest exact-journal shown %d/%d, under Core within label %d; floor above label under %d/%d (v0.7); '
          'AC %d txs, submit %d, over-cap refused %d, boundary pairs %d, violations %d; %.1fs' % (
              n7, nac, rt['same']['outpoint_only_gap_sat'], cl['replies'], cl['shown'], cl['withheld'],
              cl['other_amount'], cl['honest_shown'], cl['honest_exact'], cl['honest_under_label'],
              cl['beyond_label_under'], cl['beyond_label_points'], ac['txs'], ac['submit'], ac['over_cap_refused'],
              ac['boundary_pairs'], ac['violations'], time.time() - T0))


if __name__ == '__main__':
    main()
