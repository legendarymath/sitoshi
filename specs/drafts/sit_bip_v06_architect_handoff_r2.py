#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 Architect handoff r2: fold erratum RB7-J into the frozen fee-display rule text and close the loop.

Turn 759 froze the v0.6 rule text (Q, RB1-RB6, RB7, RB7R, AC, LF, EP, SCOPE, FREEZE). Turn 771 verified erratum
RB7-J: the signer journal is keyed by txid, so a re-signed child (Turn 764: 111 vB / 112 vB, same txid and fee)
adds a witness variant and never a second fee. This file adds no rule. It:
  1. loads the Turn 771 RB7-J module, whose setup() re-checks the forged-bound, handoff and all v0.6 pins, and
     records the RB7-J source hash as the new pin for v0.6;
  2. re-runs RB7-J's T764 rows, AC rows, 4,000-trial differential and 2,112-state grid;
  3. replays every Turn 759 handoff phase (T733..T747) through BOTH frozen RB7 and RB7-J and requires identical
     (quote, decision) pairs, since every handoff journal has unique txids;
  4. replays Turn 762 alternative children A (2,806 sat) / B (50,000 sat): RB7-J must withhold every honest view
     and price a forged A+B reply exactly at the frozen quote;
  5. emits the amended normative rule text and the v0.7 queue.
Fee display and wallet submission only. No consensus change; R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_v06_architect_handoff_r2.py'
RBJ = 'specs/drafts/sit_bip_0102_v06_rb7j_witness_variant_journal.py'
F, V_O = 424, 212
SIZES = {'same': 212, 'grow': 442}
WANT_Q = {'empty': {'same': 636, 'grow': 1326}, 'own': {'same': 3442, 'grow': 4862}}
T0 = time.time()

RULES = [
    ('J', 'normative',
     'The signer journal J maps each child txid it signed on the original sweep to (fee, set of signed wtxids, set of '
     'their vsizes). Signing a child again adds a witness variant to its entry and never a second fee. Two variants of '
     'one txid with different fees are a signer fault and withhold the quote (journal_fee_conflict).'),
    ('Q', 'normative',
     'The signer shows Q(J) = sigma-ws-imd(F, v, V, i_max, F + sum over entries of fee, v + sum over entries of the '
     'smallest signed vsize). Any other state withholds the quote.'),
    ('RB1-RB6', 'normative',
     'Unchanged from Turn 759: the original sweep is reported with base == modified == F and vsize v; inclusive '
     'descendant count, modified fee and vsize equal the sum over reported descendants; no descendant carries a fee delta.'),
    ('RB7-J', 'normative',
     'The reported descendant txids equal the journal txids exactly. A missing journaled txid or any extra txid '
     'withholds. For each entry the reported base fee equals the entry fee, the reported vsize is one of the signed '
     'vsizes and, if a wtxid is reported, it is one of the signed wtxids. Replaces RB7 (Turn 742); identical to RB7 '
     'when every txid is journaled once.'),
    ('RB7R', 'normative', 'Unchanged: read from the endpoint that will receive the replacement, tip and mempool_sequence stable.'),
    ('AC', 'normative', 'Unchanged: decode own replacement, refuse unknown/duplicate input, negative fee or fee > shown Q(J); maxfeerate=0.'),
    ('LF', 'normative', 'Unchanged: show B_rbf = Q(J) - M0 and B_abs = Q(J) - V beside Q(J).'),
    ('EP', 'informative', 'Unchanged: pin the receiver TLS leaf (liveness and precision only).'),
    ('SCOPE', 'normative', 'Unchanged: a child not signed by this wallet always withholds the quote.'),
    ('FREEZE', 'policy',
     'The v0.6 fee-display stack is closed at RB7-J. Only a finding that shows an amount other than Q(J) or submits '
     'a fee above Q(J) reopens v0.6; everything else goes to the v0.7 queue below.'),
]

V07_QUEUE = [
    {'source': 'T767', 'item': 'indefinite withholding while the journal holds superseded alternative children (liveness)'},
    {'source': 'T767', 'item': 'pricing children the wallet did not sign (SCOPE relaxation)'},
    {'source': 'T767', 'item': 'receiver mempool floors above s_lo + incr (19,206 / 30,000 states under Core)'},
    {'source': 'T771', 'item': 'journal pruning: drop variants of a txid once one variant is mined or conflicted out'},
]


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 Architect handoff r2: ' + json.dumps(msg, default=str)[:1500])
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


def both(j, c, F_, v, V, J, rb, fees, desc):
    gf, whyf = c.r7.rb7(c.fz, c.r6, rb, F_, v, fees, desc, J)
    gj, whyj = j.rb7j(c, rb, F_, v, fees, desc, J)
    return j.quote(c, gf, F_, v, V), whyf, j.quote(c, gj, F_, v, V), whyj


def handoff_phases(j, c):
    a = c.r7.jent('a', 2806, 111)
    own = c.r7.ent('a', 2806, 111)
    own_delta = c.r7.ent('a', 2806, 111, 2806 + 10 ** 6)
    foreign_refused = c.r7.ent('x', 10 ** 6, 154)
    foreign_20k = c.r7.ent('f', 20000, 111)
    clean = {'base': F, 'modified': F}
    parent_delta = {'base': F, 'modified': F + 10 ** 6}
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
    rows, identical, shown, withheld = [], 0, 0, 0
    for name, turn, J, desc, fees, present, want in table:
        row = {'phase': name, 'source': turn}
        for s, V in SIZES.items():
            rb = c.r7.readback_of(c.fz, fees, V_O, desc) if present else dict(c.fz.ABSENT)
            qf, whyf, qj, whyj = both(j, c, F, V_O, V, J, rb, fees, desc)
            require(qf == qj and whyf == whyj, ['RB7-J diverges from frozen RB7', name, s, qf, whyf, qj, whyj])
            identical += 1
            if want is None:
                require(qj is None, ['expected withhold', name, s, qj, whyj])
                withheld += 1
            else:
                require(qj == WANT_Q[want][s], ['expected quote', name, s, qj, WANT_Q[want][s]])
                shown += 1
            row[s] = {'quote_sat': qj, 'reason': whyj}
        rows.append(row)
    return rows, identical, shown, withheld


def alternatives(j, c):
    J = [c.r7.jent('a', 2806, 111), c.r7.jent('b', 50000, 111)]
    A, B = c.r7.ent('a', 2806, 111), c.r7.ent('b', 50000, 111)
    fees = {'base': F, 'modified': F}
    out = {}
    honest_withheld = 0
    for s, V in SIZES.items():
        row = {}
        for label, desc in (('receiver_holds_a', [A]), ('receiver_holds_b', [B]), ('receiver_empty', [])):
            rb = c.r7.readback_of(c.fz, fees, V_O, desc)
            qf, whyf, qj, whyj = both(j, c, F, V_O, V, J, rb, fees, desc)
            require(qj is None and qf is None, ['alternative must withhold', s, label, qf, qj])
            require(whyj == whyf == 'own_descendant_missing', ['alternative reason', s, label, whyf, whyj])
            honest_withheld += 1
            row[label] = whyj
        rb = c.r7.readback_of(c.fz, fees, V_O, [A, B])
        qf, whyf, qj, whyj = both(j, c, F, V_O, V, J, rb, fees, [A, B])
        require(qj is not None and qj == qf, ['forged a+b must equal frozen quote', s, qf, qj])
        require(qj == j.q_canon(c, F, V_O, V, J), ['forged a+b must equal Q(J)', s, qj])
        row['forged_a_plus_b_quote_sat'] = qj
        out[s] = row
    require(honest_withheld == 6, ['alternative honest count', honest_withheld])
    return out, honest_withheld


def main():
    j = load(RBJ, 'v06_rb7j')
    c, hashes = j.setup()
    hashes[RBJ] = hashes.pop('self')
    hashes['self'] = sha(SELF)
    rows764, core, q112 = j.t764(c)
    require(rows764['two_variants_receiver_holds_w1']['same']['rb7j_quote_sat'] == 3442, ['T764 same', rows764])
    require(rows764['two_variants_receiver_holds_w1']['grow']['rb7j_quote_sat'] == 4862, ['T764 grow', rows764])
    require(rows764['two_variants_receiver_holds_w1']['grow']['frozen_quote_sat'] == 6575, ['T764 frozen', rows764])
    acr = j.ac_rows(c)
    diff = j.differential(c)
    g = j.grid(c)
    n7 = c.r7.vectors7(c.fz, c.r6)
    require(n7 == 11, ['RB7 vectors', n7])
    nac = c.ac.ac_vectors()
    require(nac == 6, ['AC vectors', nac])
    ph, identical, n_shown, n_withheld = handoff_phases(j, c)
    require(identical == 18 and n_shown == 4 and n_withheld == 14, ['phase counts', identical, n_shown, n_withheld])
    alt, alt_withheld = alternatives(j, c)
    ledger = [
        {'turn': 'T721..T756', 'finding': 'all Turn 759 ledger rows', 'replay': '%d/18 phase-size pairs identical under RB7-J' % identical},
        {'turn': 'T758/T762/T767', 'finding': 'conflicting alternative children A/B', 'replay': 'RB7-J withholds %d/6 honest views; forged A+B = Q(J)' % alt_withheld},
        {'turn': 'T764/T771', 'finding': 're-signed child double-priced by list-sum RB7', 'closed_by': 'RB7-J',
         'replay': 'RB7-J 3442 / 4862 vs frozen 6248 / 6575; AC %s under frozen cap, %s under RB7-J cap' % (acr['frozen_double_cap'], acr['rb7j_cap'])},
    ]
    record = {
        'schema': 'sitoshi/sit-bip-v06-architect-handoff/2',
        'rules': [{'id': i, 'status': s, 'text': t} for i, s, t in RULES],
        'v07_queue': V07_QUEUE,
        'closure_ledger': ledger,
        'phase_replay': ph,
        'alternatives_replay': alt,
        't764_core_min_sat': core,
        'ac_rows': acr,
        'differential': diff,
        'grid_summary': {k: g[k] for k in ('states', 'honest_reads', 'rb7j_shown', 'rb7j_ne_q', 'q_under_core',
                                           'fuzz_replies', 'fuzz_shown', 'fuzz_other_amount')},
        'vectors': {'rb7': [n7, 11], 'ac': [nac, 6]},
        'source_sha256': hashes,
        'scope': ('Fee display and wallet submission only. Offline replay on Turn 747 / Turn 764 Core 28 parameters '
                  'through the hash-pinned v0.6 modules plus RB7-J. No consensus change; R5.4, R8 and R9.1 unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 v0.6 Architect handoff r2: %d rules (RB7 -> RB7-J); RB7 %d/11, AC %d/6; handoff phases %d/18 '
          'identical under RB7-J (shown %d, withheld %d); alternatives A/B withheld %d/6, forged A+B = Q(J) %d / %d; '
          'T764 RB7-J 3442 / 4862 vs frozen 6248 / 6575, AC %s vs %s; differential %d/%d; grid %d states shown %d/%d, '
          'other amount 0; v0.7 queue %d; RB7-J sha %s; %.1fs' % (
              len(RULES), n7, nac, identical, n_shown, n_withheld, alt_withheld,
              alt['same']['forged_a_plus_b_quote_sat'], alt['grow']['forged_a_plus_b_quote_sat'],
              acr['frozen_double_cap'], acr['rb7j_cap'], diff['trials'], diff['trials'], g['states'],
              g['rb7j_shown'], g['honest_reads'], len(V07_QUEUE), hashes[RBJ][:12], time.time() - T0))


if __name__ == '__main__':
    main()
