#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 erratum RB7-J: one journal entry per child txid, whatever witness the signer produced.

Turn 764 (Surveyor) signed one Taproot payment twice: the default 64-byte Schnorr signature and an explicit
SIGHASH_ALL 65-byte one. Both kept the same txid and fee; the wtxid changed and vsize went from 111 to 112 vB.
Turn 763 measured the case where a wallet signs again after losing its cache.

The frozen RB7 reference matches the readback by txid but sums the journal as a list. A signer that journals
both witness variants of its own child therefore prices the child fee twice. On the Turn 747 parameters
(sweep 212 vB / 424 sat, child 2,806 sat) the shown quote becomes 6,248 / 6,575 sat instead of 3,442 / 4,862,
and AC accepts a submission at the inflated cap. If the receiver holds the other variant, RB7d withholds.

RB7-J (journal identity):
  J1 The journal is a map txid -> (fee, set of signed wtxids, set of their vsizes). Re-signing a child adds a
     witness variant to its entry and never adds a second fee. Variants of one txid with different fees are a
     signer fault: withhold (journal_fee_conflict).
  J2 RB7d passes when the reported base fee equals the entry fee, the reported vsize is one of the signed
     variant vsizes and, if a wtxid is reported, it is one of the signed wtxids.
  J3 Q(J) prices each child at its smallest signed vsize. The amount stays independent of the reply, and a
     smaller descendant size can only raise the sigma-ws-imd package term.
For journals with unique txids RB7-J equals frozen RB7 on every input (differential below). sigma-ws-imd,
RB1-RB6, RB7R, AC and LF are hash-pinned and unchanged. Fee display only. No consensus change; R5.4, R8 and
R9.1 unchanged.

Grid classification (resubmission): frozen RB7 is classified by the basis it PRICES, not by whether the
resulting quote differs from Q(J). Frozen RB7d keeps only the last journal variant per txid (dict overwrite)
while pricing sums the list, so per state it prices (F + 2 fc, v + 2 vc + d) on every read that matches the
last variant and withholds the other read. Where sigma-ws-imd is insensitive to the doubled package the quote
happens to equal Q(J); those reads are still double-priced and are reported as frozen_quote_unmoved.
'''
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rb7j_witness_variant_journal.py'
FB = 'specs/drafts/sit_bip_0102_v06_forged_receiver_bound.py'
FB_SHA = '05623027d8eae604f94007e82e6c268d123a646397780a43b40d26e1b96541fd'
HANDOFF = 'specs/drafts/sit_bip_v06_architect_handoff.py'
HANDOFF_SHA = 'dfeed4ed568e697389ada5d55c38b6ef1eaaa5bb935eeb6f017372a7bbe06edd'
IMAX = 1000
F0, V0 = 424, 212
FC, VC = 2806, 111
SIZES = {'same': 212, 'grow': 442}
WANT_CORE = {'same': 3442, 'grow': 3672}
WANT_Q = {'same': 3442, 'grow': 4862}
WANT_DOUBLE = {'same': 6248, 'grow': 6575}
FUZZ = 16
DIFF_TRIALS = 4000
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RB7-J: ' + json.dumps(msg, default=str)[:1500])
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


def setup():
    hashes = {FB: sha(FB), HANDOFF: sha(HANDOFF)}
    require(hashes[FB] == FB_SHA, ['forged-bound hash changed', hashes[FB]])
    require(hashes[HANDOFF] == HANDOFF_SHA, ['handoff hash changed', hashes[HANDOFF]])
    spec = importlib.util.spec_from_file_location('v06_forged_bound', ROOT / FB)
    fb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fb)
    for rel, want in fb.PINNED.items():
        hashes[rel] = sha(rel)
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    hashes['self'] = sha(SELF)
    c = fb.Ctx()
    c.fz = fb.load(fb.FREEZE, 'v06_rb_freeze')
    c.w = fb.load(fb.WSIMD, 'v06_wsimd')
    c.r6 = fb.load(fb.RB6, 'v06_rb6')
    c.r7 = fb.load(fb.RB7, 'v06_rb7')
    c.ac = fb.load(fb.ACF, 'v06_rb7r_ac')
    c.B = fb.load(fb.BASE, 'rt721_base')
    return c, hashes


def jw(c, txid, fee, vsize, wtxid):
    return dict(c.r7.jent(txid, fee, vsize), wtxid=wtxid)


def ew(c, txid, base, vsize, wtxid, modified=None):
    return dict(c.r7.ent(txid, base, vsize, modified), wtxid=wtxid)


def canon(journal):
    '''J1: one entry per txid; None if two variants of one txid disagree on fee.'''
    by, order = {}, []
    for j in journal:
        t = j['txid']
        if t not in by:
            by[t] = {'txid': t, 'fee': j['fee'], 'vsizes': set(), 'wtxids': set()}
            order.append(t)
        e = by[t]
        if e['fee'] != j['fee']:
            return None
        e['vsizes'].add(j['vsize'])
        if j.get('wtxid') is not None:
            e['wtxids'].add(j['wtxid'])
    return [dict(by[t], vsize=min(by[t]['vsizes'])) for t in order]


def q_canon(c, F, v, V, journal):
    cj = canon(journal)
    if cj is None:
        return None
    return c.w.quote_wsimd(F, v, V, IMAX, F + sum(e['fee'] for e in cj), v + sum(e['vsize'] for e in cj))


def q_list(c, F, v, V, journal):
    return c.w.quote_wsimd(F, v, V, IMAX, F + sum(j['fee'] for j in journal), v + sum(j['vsize'] for j in journal))


def rb7j(c, rb, F, v, fees, desc, journal):
    '''RB1-RB6 (pinned), then RB7a-c unchanged and RB7d per J2; price per J3.'''
    cj = canon(journal)
    if cj is None:
        return None, 'journal_fee_conflict'
    got, why = c.r6.rb6(c.fz, rb, F, v, fees, desc)
    if got is None:
        return None, why
    if why == 'no_descendants':
        if cj:
            return None, 'own_descendant_missing'
        return got, 'no_descendants'
    have = {d['txid']: d for d in desc}
    want = {e['txid']: e for e in cj}
    if len(have) != len(desc):
        return None, 'descendant_set_mismatch'
    if set(have) - set(want):
        return None, 'foreign_descendant'
    if set(want) - set(have):
        return None, 'own_descendant_missing'
    for t, e in want.items():
        d = have[t]
        if d['base'] != e['fee'] or d['vsize'] not in e['vsizes']:
            return None, 'own_descendant_mismatch'
        if e['wtxids'] and d.get('wtxid') is not None and d['wtxid'] not in e['wtxids']:
            return None, 'own_descendant_mismatch'
    return (F + sum(e['fee'] for e in cj), v + sum(e['vsize'] for e in cj)), 'priced_own'


def quote(c, got, F, v, V):
    return None if got is None else c.w.quote_wsimd(F, v, V, IMAX, *got)


def t764(c):
    fees0 = {'base': F0, 'modified': F0}
    J1 = [jw(c, 'a', FC, VC, 'w0')]
    J2 = [jw(c, 'a', FC, VC, 'w0'), jw(c, 'a', FC, VC + 1, 'w1')]
    Jx = [jw(c, 'a', FC, VC, 'w0'), jw(c, 'a', FC + 1, VC + 1, 'w1')]
    a0 = ew(c, 'a', FC, VC, 'w0')
    a1 = ew(c, 'a', FC, VC + 1, 'w1')
    table = [
        ('single_variant_held', J1, [a0], 'Q', 'Q'),
        ('two_variants_receiver_holds_w1', J2, [a1], 'D', 'Q'),
        ('two_variants_receiver_holds_w0', J2, [a0], None, 'Q'),
        ('two_variants_unsigned_vsize', J2, [ew(c, 'a', FC, VC + 2, 'w2')], None, None),
        ('two_variants_unsigned_wtxid', J2, [ew(c, 'a', FC, VC + 1, 'w9')], 'D', None),
        ('two_variants_child_missing', J2, [], None, None),
        ('two_variants_plus_foreign', J2, [a1, ew(c, 'f', 20000, 111, 'wf')], None, None),
        ('variant_fee_conflict', Jx, [a0], None, None),
    ]
    want = {'Q': WANT_Q, 'D': WANT_DOUBLE, None: {'same': None, 'grow': None}}
    core = {s: c.B.core_model(F0, V0, V, F0 + FC, 1000, 1000, 1000) for s, V in SIZES.items()}
    require(core == WANT_CORE, ['Core minima', core])
    rows = {}
    for name, J, desc, wf, wj in table:
        rb = c.r7.readback_of(c.fz, fees0, V0, desc)
        gf, whyf = c.r7.rb7(c.fz, c.r6, rb, F0, V0, fees0, desc, J)
        gj, whyj = rb7j(c, rb, F0, V0, fees0, desc, J)
        row = {'frozen_reason': whyf, 'rb7j_reason': whyj}
        for s, V in SIZES.items():
            qf, qj = quote(c, gf, F0, V0, V), quote(c, gj, F0, V0, V)
            require(qf == want[wf][s], ['frozen expectation', name, s, qf, whyf])
            require(qj == want[wj][s], ['RB7-J expectation', name, s, qj, whyj])
            row[s] = {'frozen_quote_sat': qf, 'rb7j_quote_sat': qj,
                      'frozen_over_core_sat': None if qf is None else qf - core[s]}
        rows[name] = row
    require(rows['variant_fee_conflict']['rb7j_reason'] == 'journal_fee_conflict', ['fee conflict', rows])
    for s, V in SIZES.items():
        require(q_canon(c, F0, V0, V, J2) == WANT_Q[s], ['canonical Q(J)', s])
        require(q_list(c, F0, V0, V, J2) == WANT_DOUBLE[s], ['list Q(J)', s])
    q112 = {s: c.w.quote_wsimd(F0, V0, V, IMAX, F0 + FC, V0 + VC + 1) for s, V in SIZES.items()}
    require(q112 == {'same': 3442, 'grow': 4849}, ['quote priced at 112 vB', q112])
    return rows, core, q112


def ac_rows(c):
    prev = {('p', 0): 10 ** 9}
    out = {}
    for label, cap in (('frozen_double_cap', WANT_DOUBLE['grow']), ('rb7j_cap', WANT_Q['grow'])):
        try:
            got = c.ac.ac([('p', 0)], [10 ** 9 - WANT_DOUBLE['grow']], prev, cap)
            if isinstance(got, tuple) and len(got) == 2 and got[1] == 'submit':
                res = 'submit:%d' % got[0]
            else:
                res = 'refused:' + str(got[1] if isinstance(got, tuple) else got)[:60]
        except Exception as e:
            res = 'refused:raised_' + type(e).__name__
        out[label] = res
    require(out['frozen_double_cap'] == 'submit:%d' % WANT_DOUBLE['grow'], ['AC under frozen cap', out])
    require(out['rb7j_cap'].startswith('refused'), ['AC under RB7-J cap', out])
    return out


def differential(c):
    rng = random.Random(7640)
    reasons = {}
    for _ in range(DIFF_TRIALS):
        v = rng.randrange(110, 1501)
        V = rng.choice((v, v + 43, 2 * v + 3, 3 * v))
        F = cdiv(rng.choice((1000, 2000, 4600, 25000)) * v, 1000)
        J = [c.r7.jent('o%d' % i, rng.randrange(1, 50001), rng.randrange(100, 401)) for i in range(rng.randrange(0, 4))]
        own = [c.r7.ent(j['txid'], j['fee'], j['vsize']) for j in J]
        third = [c.r7.ent('t0', rng.randrange(1, 50001), rng.randrange(100, 401))] if rng.random() < 0.3 else []
        desc = own + third
        fees = {'base': F, 'modified': F}
        kind = rng.randrange(7)
        if kind == 1 and own:
            desc = own[:-1] + third
        elif kind == 2:
            desc = desc + [c.r7.ent('f', rng.randrange(1, 10 ** 6), 111)]
        elif kind == 3 and desc:
            last = desc[-1]
            desc = desc[:-1] + [dict(last, base=last['base'] + 1, modified=last['modified'] + 1)]
        elif kind == 4 and desc:
            last = desc[-1]
            desc = desc[:-1] + [dict(last, vsize=last['vsize'] + 1)]
        elif kind == 5 and desc:
            last = desc[-1]
            desc = desc[:-1] + [dict(last, modified=last['modified'] + 1000)]
        elif kind == 6:
            fees = {'base': F, 'modified': F + 1}
        rb = c.r7.readback_of(c.fz, fees, v, desc)
        a = c.r7.rb7(c.fz, c.r6, rb, F, v, fees, desc, J)
        b = rb7j(c, rb, F, v, fees, desc, J)
        require(a == b, ['differential', J, desc, fees, a, b])
        require(quote(c, a[0], F, v, V) == quote(c, b[0], F, v, V), ['differential quote', J, desc])
        reasons[a[1]] = reasons.get(a[1], 0) + 1
    require(len(reasons) >= 5, ['differential coverage', reasons])
    return {'trials': DIFF_TRIALS, 'mismatches': 0, 'reasons': dict(sorted(reasons.items()))}


def grid(c):
    rng = random.Random(764)
    keys = ('states', 'states_same_vsize', 'states_grown_vsize', 'honest_reads', 'rb7j_shown', 'rb7j_ne_q',
            'q_under_core', 'frozen_priced_double', 'frozen_priced_double_want', 'frozen_priced_other',
            'frozen_withheld', 'frozen_withheld_want', 'frozen_withheld_other_reason', 'frozen_quote_moved',
            'frozen_quote_unmoved', 'frozen_quote_below_q', 'fuzz_replies', 'fuzz_shown', 'fuzz_other_amount')
    st = {k: 0 for k in keys}
    max_over_q = max_over_core = max_q_over_core = 0
    for v in range(110, 1501, 139):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                fees0 = {'base': F, 'modified': F}
                for fc in (500, 2806, 20000):
                    for vc in (111, 154):
                        for d in (0, 1):
                            st['states'] += 1
                            st['states_same_vsize' if d == 0 else 'states_grown_vsize'] += 1
                            J2 = [jw(c, 'a', fc, vc, 'w0'), jw(c, 'a', fc, vc + d, 'w1')]
                            Q = q_canon(c, F, v, V, J2)
                            double = (F + 2 * fc, v + 2 * vc + d)
                            core = c.B.core_model(F, v, V, F + fc, 1000, 1000, 1000)
                            if Q < core:
                                st['q_under_core'] += 1
                            max_q_over_core = max(max_q_over_core, Q - core)
                            for w, s in (('w0', vc), ('w1', vc + d)):
                                st['honest_reads'] += 1
                                desc = [ew(c, 'a', fc, s, w)]
                                rb = c.r7.readback_of(c.fz, fees0, v, desc)
                                qj = quote(c, rb7j(c, rb, F, v, fees0, desc, J2)[0], F, v, V)
                                if qj is not None:
                                    st['rb7j_shown'] += 1
                                if qj != Q:
                                    st['rb7j_ne_q'] += 1
                                # frozen RB7d keeps the last journal variant per txid; pricing sums the list
                                if s == vc + d:
                                    st['frozen_priced_double_want'] += 1
                                else:
                                    st['frozen_withheld_want'] += 1
                                gf, whyf = c.r7.rb7(c.fz, c.r6, rb, F, v, fees0, desc, J2)
                                if gf is None:
                                    st['frozen_withheld'] += 1
                                    if whyf != 'own_descendant_mismatch':
                                        st['frozen_withheld_other_reason'] += 1
                                elif gf == double:
                                    st['frozen_priced_double'] += 1
                                    qf = quote(c, gf, F, v, V)
                                    if qf == Q:
                                        st['frozen_quote_unmoved'] += 1
                                    else:
                                        st['frozen_quote_moved'] += 1
                                        if qf < Q:
                                            st['frozen_quote_below_q'] += 1
                                        max_over_q = max(max_over_q, qf - Q)
                                    max_over_core = max(max_over_core, qf - core)
                                else:
                                    st['frozen_priced_other'] += 1
                            pool = [ew(c, 'a', fc, vc, 'w0'), ew(c, 'a', fc, vc + d, 'w1'),
                                    ew(c, 'a', fc, vc + 2, 'wx'), ew(c, 'a', fc + 1, vc, 'w0'),
                                    ew(c, 'a', fc, vc, 'w0', fc + 1000), ew(c, 'a', fc + 10 ** 6, vc + d, 'w1'),
                                    ew(c, 'a', fc, vc + d, 'w9'), ew(c, 'f', 20000, 111, 'wf'),
                                    ew(c, 'g', 10 ** 6, 154, 'wg')]
                            for _ in range(FUZZ):
                                desc = rng.sample(pool, rng.randint(0, 3))
                                st['fuzz_replies'] += 1
                                rb = c.r7.readback_of(c.fz, fees0, v, desc)
                                qj = quote(c, rb7j(c, rb, F, v, fees0, desc, J2)[0], F, v, V)
                                if qj is not None:
                                    st['fuzz_shown'] += 1
                                    if qj != Q:
                                        st['fuzz_other_amount'] += 1
    st['frozen_max_over_q_sat'] = max_over_q
    st['frozen_max_over_core_sat'] = max_over_core
    st['rb7j_max_q_over_core_sat'] = max_q_over_core
    checks = [
        ('rb7j_shows_every_honest_read',
         st['rb7j_shown'] == st['honest_reads'] == 2 * st['states'] > 0),
        ('rb7j_quote_is_canonical_Q', st['rb7j_ne_q'] == 0),
        ('Q_never_under_core', st['q_under_core'] == 0),
        ('frozen_prices_list_sum',
         st['frozen_priced_double'] == st['frozen_priced_double_want']
         == 2 * st['states_same_vsize'] + st['states_grown_vsize'] and st['frozen_priced_other'] == 0),
        ('frozen_withholds_other_variant',
         st['frozen_withheld'] == st['frozen_withheld_want'] == st['states_grown_vsize']
         and st['frozen_withheld_other_reason'] == 0),
        ('frozen_double_moves_quote', st['frozen_quote_moved'] > 0 and max_over_q > 0),
        ('fuzz_only_none_or_Q', st['fuzz_replies'] > 0 and st['fuzz_shown'] > 0 and st['fuzz_other_amount'] == 0),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['grid', bad, st])
    return st


def main():
    c, hashes = setup()
    rows, core, q112 = t764(c)
    acr = ac_rows(c)
    diff = differential(c)
    g = grid(c)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rb7j-witness-variant-journal/1',
        'decision': {
            'erratum': ('RB7-J: the signer journal is keyed by txid; re-signing a child adds a witness variant '
                        '(wtxid, vsize) to its entry and never a second fee; RB7d accepts any signed variant; '
                        'Q(J) prices each child once at its smallest signed vsize; fee conflict withholds.'),
            'unchanged': 'sigma-ws-imd, RB1-RB6, RB7a-c, RB7R, AC and LF (hash-pinned).',
            'equivalence': 'identical to frozen RB7 on journals with unique txids (differential).',
        },
        'core_min_sat': core,
        'quote_priced_at_112_vb_sat': q112,
        't764_rows': rows,
        'ac_rows': acr,
        'differential': diff,
        'grid': g,
        'source_sha256': hashes,
        'scope': ('Fee display only. Offline integer arithmetic on Turn 747 / Turn 764 parameters; '
                  'i_max = incr = minrelay = 1000. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 v0.6 RB7-J: T764 Core %d / %d, RB7-J %d / %d, frozen double %d / %d; AC %s vs %s; '
          'differential %d/%d equal; grid %d states: RB7-J shown %d/%d all = Q(J), under Core 0; frozen priced '
          'list sum %d/%d (quote moved %d, unmoved %d, max +%d over Q, +%d over Core), withheld %d/%d; fuzz %d '
          'replies, shown %d, other amount 0; %.1fs' % (
              core['same'], core['grow'], WANT_Q['same'], WANT_Q['grow'], WANT_DOUBLE['same'], WANT_DOUBLE['grow'],
              acr['frozen_double_cap'], acr['rb7j_cap'], diff['trials'], diff['trials'], g['states'],
              g['rb7j_shown'], g['honest_reads'], g['frozen_priced_double'], g['frozen_priced_double_want'],
              g['frozen_quote_moved'], g['frozen_quote_unmoved'], g['frozen_max_over_q_sat'],
              g['frozen_max_over_core_sat'], g['frozen_withheld'], g['frozen_withheld_want'], g['fuzz_replies'],
              g['fuzz_shown'], time.time() - T0))


if __name__ == '__main__':
    main()
