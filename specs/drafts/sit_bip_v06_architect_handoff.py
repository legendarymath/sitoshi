#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 Architect handoff: frozen fee-display and submission rule text for the Release Editor.

The v0.6 readback loop ran from Turn 718 to Turn 756. This file adds no rule. It:
  1. checks the hash pins of every v0.6 module through the Turn 756 forged-receiver bound (itself pinned);
  2. re-runs 11 RB7 vectors, 6 AC vectors, the Turn 747 rows and the 704-point forged-reply grid;
  3. replays each Red-Team / Benchmarker finding since Turn 721 offline against the frozen stack on the Turn 747
     Core 28 parameters (sweep 212 vB / 424 sat, own child 111 vB / 2,806 sat, same 212 vB / grow 442 vB);
  4. emits the normative rule text and the freeze policy.
Fee display and wallet submission only. No consensus change; R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_v06_architect_handoff.py'
FB = 'specs/drafts/sit_bip_0102_v06_forged_receiver_bound.py'
FB_SHA = '05623027d8eae604f94007e82e6c268d123a646397780a43b40d26e1b96541fd'
F, V_O = 424, 212
SIZES = {'same': 212, 'grow': 442}
WANT_Q = {'empty': {'same': 636, 'grow': 1326}, 'own': {'same': 3442, 'grow': 4862}}
T0 = time.time()

RULES = [
    ('Q', 'normative',
     'The signer shows Q(J) = sigma-ws-imd(F, v, V, i_max, F + sum J.fee, v + sum J.vsize), where J is the journal of '
     'children this wallet signed on the original sweep. Any other state withholds the quote.'),
    ('RB1-RB6', 'normative',
     'The readback reports the original sweep with base fee == modified fee == F and vsize v. The inclusive '
     'descendant count, modified fee and vsize equal the sum over the reported descendants. No descendant carries a '
     'fee delta.'),
    ('RB7', 'normative',
     'The reported descendant set equals J exactly by txid, fee and vsize. A missing own child or any extra child '
     'withholds.'),
    ('RB7R', 'normative',
     'The readback is taken from the endpoint that will receive the replacement, with the tip and mempool_sequence '
     'unchanged between the first and last read.'),
    ('AC', 'normative',
     'Before submission the signer decodes its own signed replacement and sums its inputs from its confirmed-coin '
     'record. It refuses an unknown input, a duplicated input, a negative fee, or a fee above the shown Q(J). It '
     'submits with maxfeerate=0 because Core cannot express an exact satoshi cap as a fee rate (Turns 744, 748).'),
    ('LF', 'normative',
     'Beside Q(J) the display shows B_rbf = Q(J) - M0 and B_abs = Q(J) - V. These bound the extra fee a forged or '
     'stale receiver reply can cause (Turn 756).'),
    ('EP', 'informative',
     'The signer should pin the receiver TLS leaf. Turn 754: the non-selected gateway saw only ping. Pinning '
     'affects liveness and precision only; LF bounds the amount without it.'),
    ('SCOPE', 'normative',
     'A child not signed by this wallet always withholds the quote. Pricing such children is deferred to v0.7.'),
    ('FREEZE', 'policy',
     'v0.6 accepts an erratum only if a finding shows a displayed amount other than Q(J) or a submitted fee above '
     'Q(J). All other findings go to v0.7.'),
]


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 Architect handoff: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def setup():
    hashes = {FB: sha(FB)}
    require(hashes[FB] == FB_SHA, ['forged-bound hash changed', hashes[FB]])
    fb = load(FB, 'v06_forged_bound')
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
    return fb, c, hashes


def phases(fb, c):
    a = c.r7.jent('a', 2806, 111)
    own = c.r7.ent('a', 2806, 111)
    own_delta = c.r7.ent('a', 2806, 111, 2806 + 10 ** 6)
    foreign_refused = c.r7.ent('x', 10 ** 6, 154)
    foreign_20k = c.r7.ent('f', 20000, 111)
    clean = {'base': F, 'modified': F}
    parent_delta = {'base': F, 'modified': F + 10 ** 6}
    # (name, source turn, journal, descendants, fees, original present, expected)
    table = [
        ('no_child', 'T733', [], [], clean, True, 'empty'),
        ('own_child', 'T742/T752', [a], [own], clean, True, 'own'),
        ('third_party_child_peer_refused', 'T736/T745', [], [foreign_refused], clean, True, None),
        ('own_child_not_at_receiver', 'T747a', [a], [], clean, True, None),
        ('own_plus_foreign_20000_at_receiver', 'T747b', [a], [own, foreign_20k], clean, True, None),
        ('foreign_20000_only', 'T747b', [a], [foreign_20k], clean, True, None),
        ('own_child_fee_delta', 'T741', [a], [own_delta], clean, True, None),
        ('parent_fee_delta', 'T741', [a], [own], parent_delta, True, None),
        ('original_absent_after_restart', 'T746', [a], [], clean, False, None),
    ]
    out, shown, withheld = [], 0, 0
    for name, turn, J, desc, fees, present, want in table:
        row = {'phase': name, 'source': turn}
        for s, V in SIZES.items():
            rb = c.r7.readback_of(c.fz, fees, V_O, desc) if present else dict(c.fz.ABSENT)
            q, why = fb.shown(c, F, V_O, V, J, rb, fees, desc)
            qj = fb.q_of(c, F, V_O, V, J)
            require(q is None or q == qj, ['amount other than Q(J)', name, s, q, qj])
            if want is None:
                require(q is None, ['expected withhold', name, s, q, why])
                withheld += 1
            else:
                require(q == WANT_Q[want][s], ['expected quote', name, s, q, WANT_Q[want][s], why])
                shown += 1
            row[s] = {'quote_sat': q, 'reason': why}
        out.append(row)
    return out, shown, withheld


def ac_result(c, ins, outs, prev, q):
    try:
        got = c.ac.ac(ins, outs, prev, q)
    except Exception as e:
        return 'refused:raised_' + type(e).__name__
    if isinstance(got, tuple) and len(got) == 2:
        return ('submit:%d' % got[0]) if got[1] == 'submit' else 'refused:' + str(got[1])[:60]
    return 'refused:' + str(got)[:60]


def ac_checks(c):
    Q = WANT_Q['own']['same']
    prev = {('p', 0): 10 ** 9}
    cases = {
        'at_quote': ac_result(c, [('p', 0)], [10 ** 9 - Q], prev, Q),
        'cap_plus_one': ac_result(c, [('p', 0)], [10 ** 9 - Q - 1], prev, Q),
        'unknown_input': ac_result(c, [('q', 0)], [10 ** 9 - Q], prev, Q),
        'duplicate_input': ac_result(c, [('p', 0), ('p', 0)], [10 ** 9 - Q], prev, Q),
        'negative_fee': ac_result(c, [('p', 0)], [10 ** 9 + 1], prev, Q),
    }
    require(cases['at_quote'] == 'submit:%d' % Q, ['AC at quote', cases])
    for k in ('cap_plus_one', 'unknown_input', 'duplicate_input', 'negative_fee'):
        require(cases[k].startswith('refused'), ['AC must refuse', k, cases])
    return cases


def main():
    fb, c, hashes = setup()
    n7 = c.r7.vectors7(c.fz, c.r6)
    require(n7 == 11, ['RB7 vectors', n7])
    nac = c.ac.ac_vectors()
    require(nac == 6, ['AC vectors', nac])
    rows = fb.t747(c)
    g = fb.grid(c)
    require(g['fuzz_other_amount'] == 0 and g['bound_fail'] == 0, ['grid', g])
    ph, n_shown, n_withheld = phases(fb, c)
    ac = ac_checks(c)
    ledger = [
        {'turn': 'T721', 'finding': 'CPFP child on the original sweep breaks the floor lemma', 'closed_by': 'sigma-ws-imd + RB7',
         'replay': 'own_child shown at Q(J); every other child state withheld'},
        {'turn': 'T736/T745', 'finding': 'third-party child refused by the peer quoted near 1,000,636 sat', 'closed_by': 'RB7 / SCOPE',
         'replay': 'third_party_child_peer_refused withheld'},
        {'turn': 'T741', 'finding': 'prioritisetransaction delta on child or parent', 'closed_by': 'RB1-RB6',
         'replay': 'own_child_fee_delta and parent_fee_delta withheld'},
        {'turn': 'T747', 'finding': 'coordinator read: own child not relayed / foreign 20,000 sat child at receiver', 'closed_by': 'RB7R',
         'replay': 'own_child_not_at_receiver, own_plus_foreign, foreign_only withheld'},
        {'turn': 'T746', 'finding': 'receiver restart without saved mempool', 'closed_by': 'RB1 (original present)',
         'replay': 'original_absent_after_restart withheld'},
        {'turn': 'T744/T748', 'finding': 'no integer sat/kvB expresses an exact satoshi cap', 'closed_by': 'AC',
         'replay': 'cap+1, unknown, duplicate, negative refused'},
        {'turn': 'T751/T754', 'finding': 'receiver authentication', 'closed_by': 'LF (amount) + EP (liveness, informative)',
         'replay': 'grid: %d adversarial replies, other amount 0' % g['fuzz_replies']},
    ]
    record = {
        'schema': 'sitoshi/sit-bip-v06-architect-handoff/1',
        'rules': [{'id': i, 'status': s, 'text': t} for i, s, t in RULES],
        'closure_ledger': ledger,
        'phase_replay': ph,
        'ac_checks': ac,
        'vectors': {'rb7': [n7, 11], 'ac': [nac, 6]},
        't747_rows': rows,
        'grid_summary': {k: g[k] for k in ('points', 'journals', 'fuzz_replies', 'fuzz_shown', 'fuzz_other_amount',
                                           'true_states', 'true_paid', 'true_refused', 'bound_fail')},
        'source_sha256': hashes,
        'scope': ('Fee display and wallet submission only. Offline replay on the Turn 747 Core 28 parameters through '
                  'the hash-pinned v0.6 modules. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 v0.6 Architect handoff: %d rules, %d pinned sources; RB7 %d/11, AC %d/6; '
          'grid %d replies other amount 0; %d phases x 2 sizes: shown %d (no child 636 / 1326, own child 3442 / 4862), '
          'withheld %d; AC at quote %s, cap+1 %s, unknown %s, duplicate %s, negative %s; %d ledger rows closed; %.1fs' % (
              len(RULES), len(hashes) - 1, n7, nac, g['fuzz_replies'], len(ph), n_shown, n_withheld,
              ac['at_quote'], ac['cap_plus_one'], ac['unknown_input'], ac['duplicate_input'], ac['negative_fee'],
              len(ledger), time.time() - T0))


if __name__ == '__main__':
    main()
