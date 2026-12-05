#!/usr/bin/env python3
'''SIT-BIP-0103 v0.4 freeze: R7 is the frozen hardware-signer sweep rule (shared with SIT-BIP-0102).

Directive 9 limits any single revision loop to 6 turns. 0103 went through R3..R7 (Turns 445, 450,
455, 467, 473), so R7 is frozen here for v0.4. A later change goes to v0.5. The only exception is a
Red-Team break in which the frozen device approves more than 10,280 sat from one deposit in spends
that are valid under 0102.

This file does three things:
 1. Pins the R5, R6 and R7 sources by SHA-256 (S1-S17 live in R5, S18-S19 in R6, S20-S21 in R7).
 2. Runs a frozen conformance corpus of 14 expected outcomes on the R7 device and checks each one,
    plus the Turn 452 parity replay. It prints a corpus digest for independent replay.
 3. Clause isolation: three mutants each remove exactly one new clause (S18, S19 or S20). Each mutant
    must flip that clause's expected outcomes and leave the fee-cap and Turn 440 honest-schedule
    outcomes unchanged. That shows the clause is load-bearing and the corpus detects its removal.

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, the 0102 fixture validator as the
consensus model and a Python sealed-store model. No bitcoind and no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R5_PATH = HERE / 'sit_bip_0103_r5_cohort_sweep_gate.py'
R6_PATH = HERE / 'sit_bip_0103_r6_descendant_gate.py'
R7_PATH = HERE / 'sit_bip_0103_r7_liveness_gate.py'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R7 = _load('sit_bip_0103_r7_for_v04_freeze', R7_PATH)
R6, R5, S = R7.R6, R7.R5, R7.S
Refused = R7.Refused
CAP, HONEST, RCP = R7.CAP, R7.HONEST, R7.RCP
stx, txid, pt, ev5, setup, salt, View = R7.stx, R7.txid, R7.pt, R7.ev5, R7.setup, R7.salt, R7.View
Device7 = R7.Device7


# ---------------------------------------------------------------- mutants (one clause removed each)
class NoS18(Device7):
    '''S18 removed: no candidate or parent check against enrolled-root funding txids.'''

    def _forbidden(self):
        return frozenset()


class NoS19(Device7):
    '''S19 removed: the recursive R5 parent walk replaces the iterative walk.'''

    def review(self, pin, t, evidence):
        p = self.resolve(pin)
        self._s20(p, t)
        self._gate(t)
        return R5.Reviewer5(p, evidence).review(View(t))


class NoS20(Device7):
    '''S20 removed: zero-value change outputs are accepted again.'''

    def _s20(self, pin, t):
        return None


# ---------------------------------------------------------------- frozen corpus
def run(fn):
    try:
        r = fn()
    except Refused as e:
        return 'refused: ' + str(e)
    except RecursionError:
        return 'RecursionError'
    return r


def deposit(dev, tag, change_idx=(100,)):
    troot = hashlib.sha256(b'Sitoshi 0103 v04 freeze ' + tag).digest()
    ext, f = setup(dev.kh, troot, [0], 1_000_000, b'v04-' + tag)
    C = [S.script(dev.kh, salt(troot, i)) for i in change_idx]
    pin = dev.enroll([(txid(f), 0)], {txid(f): f.stripped()}, {txid(ext): ext.stripped()}, set(C))
    return f, C, pin


def vectors(cls, signer, pk):
    out = {}
    kh = S.tagged('key', pk)

    # Lineage fee cap (S8-S10): exactly the cap is approved; 1 sat over is refused.
    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, b'cap')
    out['cap.at_cap'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(1_000_000 - CAP, C[0])]), {}))
    out['cap.one_over'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(1_000_000 - CAP - 1, C[0])]), {}))

    # S20: zero-value change output next to a payment.
    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, b'zero')
    out['zero_change'] = run(lambda: dev.review(pin, stx([pt(f, 0)], [(0, C[0]), (1_000_000 - 100, RCP)]), {}))

    # S18 candidate: pins enrolled top-down (Turn 459); the lower pin's hop creates the upper root.
    ch = R6.Chain6(kh, [CAP, CAP], b'v04-topdown')
    dev = cls(signer=signer, pk=pk)
    ch.enroll(dev, 1, {ch.scripts[2]})
    p0 = ch.enroll(dev, 0, {ch.scripts[1]})
    out['top_down'] = run(lambda: dev.review(p0, ch.txs[1], {}))

    # S18 parent: an unsigned fetched parent creates an enrolled root.
    up = R6.unsigned_parent(cls, signer, pk)
    out['unsigned_parent'] = ('refused: ' + up) if isinstance(up, str) else up

    # S18 stride-2 chain: realizable fee from one deposit.
    out['stride_realizable_sat'] = R6.stride(cls, signer, pk)['realizable_fee_sat']

    # S12: once a hop is signed, its output cannot start a fresh allowance.
    ch = R6.Chain6(kh, [CAP, 0], b'v04-succ')
    dev = cls(signer=signer, pk=pk)
    p0 = ch.enroll(dev, 0, {ch.scripts[1]})
    dev.sign_sweep(p0, ch.txs[1], {}, (ch.salts[0],))
    out['successor'] = run(lambda: (ch.enroll(dev, 1, {ch.scripts[2]}), 'enrolled')[1])

    # Evidence handling: missing parent, authentic parent, and a parent record whose bytes hash elsewhere.
    ch = R6.Chain6(kh, [100, 100], b'v04-missing')
    dev = cls(signer=signer, pk=pk)
    p0 = ch.enroll(dev, 0, {ch.scripts[1], ch.scripts[2]})
    out['missing_parent'] = run(lambda: dev.review(p0, ch.txs[2], {}))
    out['with_parent'] = run(lambda: dev.review(p0, ch.txs[2], ch.evidence(0, 2)))
    out['parent_txid'] = run(lambda: dev.review(p0, ch.txs[2], {txid(ch.txs[1]): ev5(ch.txs[2])}))

    # S19: review depth 300 (beyond R5's 247-parent RecursionError), 1,024 accepted, 1,025 refused.
    dev = cls(signer=signer, pk=pk)
    f, C, pin = deposit(dev, b'depth', (300,))
    txs, recs, prev = [], [], pt(f, 0)
    for _ in range(1026):
        t = stx([prev], [(1_000_000, C[0])])
        txs.append(t)
        recs.append((txid(t), ev5(t)))
        prev = pt(t, 0)
    for n in (300, 1024, 1025):
        out['depth.%d' % n] = run(lambda: dev.review(pin, txs[n], dict(recs[:n])))

    # Turn 440 honest five-spend schedule.
    orig = R5.Device5
    R5.Device5 = cls
    try:
        out['honest_fees_sat'] = R5.honest(cls(), hashlib.sha256(b'Sitoshi 0103 v04 honest tree').digest())['fees_sat']
    finally:
        R5.Device5 = orig
    return out


EXPECTED = {
    'cap.at_cap': {'fee': CAP, 'remaining': 0},
    'cap.one_over': 'refused: lineage fee cap',
    'zero_change': 'refused: zero-value change',
    'top_down': 'refused: creates enrolled root',
    'unsigned_parent': 'refused: creates enrolled root',
    'stride_realizable_sat': CAP,
    'successor': 'refused: successor required',
    'missing_parent': 'refused: missing parent',
    'with_parent': {'fee': 100, 'remaining': CAP - 200},
    'parent_txid': 'refused: parent txid',
    'depth.300': {'fee': 0, 'remaining': CAP},
    'depth.1024': {'fee': 0, 'remaining': CAP},
    'depth.1025': 'refused: review work limit',
    'honest_fees_sat': HONEST,
}

MUTANTS = (
    ('no_S18', NoS18, {'top_down', 'unsigned_parent', 'stride_realizable_sat'}),
    ('no_S19', NoS19, {'depth.300', 'depth.1024'}),
    ('no_S20', NoS20, {'zero_change'}),
)
INVARIANT = {'cap.at_cap', 'cap.one_over', 'honest_fees_sat'}

CLAUSES = {
    'S1-S17': 'unchanged from R5 (pinned by r5_sha256); includes S10 fee apportionment receipt, S12 enrollment successor gate, S15 one enrollment per root, S17 0102 signature is the fee approval',
    'S18': 'no reviewed transaction (candidate or fetched parent) creates an enrolled root',
    'S19': 'iterative post-order parent walk; depth bounded only by the 1,024-record work limit',
    'S20': 'refuse a candidate with a zero-value change output',
    'S21': 'the signing call returns the 0102 witness with the 2,428-byte S10 receipt for the same total',
}


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    base = vectors(Device7, signer, pk)
    bad = {k: (base.get(k), v) for k, v in EXPECTED.items() if base.get(k) != v}
    assert not bad, bad
    assert set(base) == set(EXPECTED)
    par = R7.parity(signer, pk, secret)
    for label in ('equal_outputs', 'unequal_outputs'):
        assert par[label]['derived_shares_sat'] == [5_103, 5_104], par[label]
        assert par[label]['lineage_total_sat'] == CAP
    corpus = {'vectors': base,
              'turn452_parity_shares': {k: par[k]['derived_shares_sat'] for k in ('equal_outputs', 'unequal_outputs')}}
    digest = hashlib.sha256(canon(corpus).encode()).hexdigest()

    isolation = {}
    for name, cls, must in MUTANTS:
        out = vectors(cls, signer, pk)
        flipped = sorted(k for k in EXPECTED if out[k] != base[k])
        assert must <= set(flipped), (name, flipped)
        assert not (INVARIANT & set(flipped)), (name, flipped)
        isolation[name] = {'flipped': flipped, 'observed': {k: out[k] for k in flipped}}

    result = {
        'schema': 'sitoshi/sit-bip-0103-v04-freeze/1',
        'frozen_revision': 'R7', 'frozen_for': 'v0.4', 'algorithm': R7.ALG, 'cap_sat': CAP,
        'clauses': CLAUSES,
        'corpus_vectors': len(EXPECTED), 'corpus': corpus, 'corpus_sha256': digest,
        'clause_isolation': isolation,
        'invariant_under_every_mutant': sorted(INVARIANT),
        'reopen_condition': 'a Red-Team order or layout under which the frozen Device7 approves more than 10,280 sat from one deposit in 0102-valid spends; otherwise changes go to v0.5',
        'adoption_gate': ['Red-Team independent replay reproduces corpus outcomes and clause isolation',
                          'Benchmarker reruns Turn 448/451/456 wallets with R7 against bitcoind'],
        'still_open': ['payment-output re-enrollment remains R1 scope',
                       'zero-fee continuation after the cap needs an outside fee input (CPFP or sponsor)',
                       'physical signer qualification'],
        'scope': 'Host liboqs ML-DSA-44; synthetic stripped transactions; 0102 fixture validator as consensus model; Python sealed-store model. No bitcoind, no hardware.',
        'sources_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (R5_PATH, R6_PATH, R7_PATH)},
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0103 v0.4 freeze (R7): %d corpus outcomes match; parity %s; corpus %s; '
          'mutants %s; cap/honest unchanged in all mutants'
          % (len(EXPECTED), corpus['turn452_parity_shares']['equal_outputs'], digest[:16],
             ', '.join('%s flips %d' % (n, len(isolation[n]['flipped'])) for n, _, _ in MUTANTS)))


if __name__ == '__main__':
    main()
