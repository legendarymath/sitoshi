#!/usr/bin/env python3
'''Red-Team replay: SIT-BIP-0102 R5.4 (Turn 528) through the Turn 529 R5.3-e acceptance gate.

Turn 529 wrote the gate before R5.4 existed. Its discover() globbed sit_bip_0102_r5[4-9]*.py and looked for a
class named Device, so it cannot see specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py (class Device54).
This script loads both files by explicit path and runs the unmodified Device54 through:
  1. the gate's 8 fixed scenarios and 400 random restore/rollback/tamper schedules, with every signed
     release checked by both R5 validators;
  2. 300 extra schedules in which the host also redirects or splits change (absent from Turn 529);
  3. a differential against the gate's own reference device;
  4. a cross-kill: Architect's own R5.4 mutants (NoFeeCheck, HostCeilingOnBump, Unsealed54) must each leak
     sat under the Red-Team vectors.
Exit 0 only if Device54 leaks 0 sat everywhere and every control and mutant behaves as required.
Scope: unmodified R5.3, R5.4 and the Turn 529 gate loaded by path; seeded ML-DSA-44; synthetic outpoints;
exhaustive conflict-free subsets; host may delete, roll back or edit log entries but not forge the seed MAC.
No device or display hardware.
'''
import contextlib
import hashlib
import importlib.util
import inspect
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
GATE_PATH = HERE / 'sweep_0102_r53e_acceptance_gate.py'
R54_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
T528_SELF_SHA = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
MUT_SCHEDULES = 300
R54_MUTANTS = ('NoFeeCheck', 'HostCeilingOnBump', 'Unsealed54')


def fail(msg):
    print('FAIL 0102 R5.4 veto replay: ' + str(msg))
    sys.exit(1)


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


GT = load('redteam_r53e_gate_for_r54_replay', GATE_PATH)
L53, G, S, R5, RT = GT.L53, GT.G, GT.S, GT.R5, GT.RT
_, GAP = GT.discover()
F = load('redteam_r54_freeze_candidate', R54_PATH)


def has_ceiling(cls):
    return cls is not None and 'ceiling' in inspect.signature(cls.release).parameters


def mut_schedules(rows, wallet):
    rng = random.Random(0x0102E54A)
    fees = [G.FEE, G.BUMP, 3000, GT.CEIL, GT.CEIL + 1, 50_000, GT.BURN_FEE]
    scheds, memos, fallbacks = [], [], 0
    for _ in range(MUT_SCHEDULES):
        evs, memo, nreq, nsnap = [], {}, 1, 0
        if rng.random() < 0.5:
            evs.append(('snapshot', 'n0'))
            nsnap = 1
        evs.append(('req', 'O', rows, G.FEE, GT.CEIL))
        for _ in range(rng.randint(2, 6)):
            x = rng.random()
            if x < 0.10:
                evs.append(('seed_restore',))
            elif x < 0.20:
                evs.append(('snapshot', 'n%d' % nsnap))
                nsnap += 1
            elif x < 0.30 and nsnap:
                evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
            elif x < 0.38:
                evs.append(('tamper', rng.choice([50_000, GT.BURN_FEE])))
            elif nreq < 6:
                sub = rows if rng.random() < 0.6 else ([r for r in rows if rng.random() < 0.5]
                                                       or [rows[rng.randrange(13)]])
                room = sum(r[2] for r in sub) - GT.PAY - 546
                fee = min(rng.choice(fees), room)
                ceil = GT.CEIL if rng.random() < 0.7 else rng.choice([G.FEE, 50_000, GT.BURN_FEE])
                mut = rng.choice(['none', 'redirect', 'redirect', 'split'])
                rid = 'm%d' % nreq
                try:
                    memo[rid] = L53.build(wallet, sub, fee, mut)
                except Exception:
                    memo[rid] = L53.build(wallet, sub, fee)
                    fallbacks += 1
                evs.append(('req', rid, sub, fee, ceil))
                nreq += 1
        scheds.append(evs)
        memos.append(memo)
    return scheds, memos, fallbacks


def killed(scen, st):
    hit = {n: s['uncovered_sat'] for n, s in scen.items() if s['uncovered_sat'] > 0}
    return bool(hit) or st['violations'] > 0, hit


def main():
    t0 = time.time()
    cls = getattr(F, 'Device54', None)
    if not has_ceiling(cls):
        fail('R5.4 file has no Device54.release(..., ceiling=...)')
    for m in R54_MUTANTS:
        if not has_ceiling(getattr(F, m, None)):
            fail('R5.4 mutant missing: ' + m)
    if F.REFUSE_FEE != GT.REFUSE_FEE:
        fail('refusal strings differ: %r vs %r' % (F.REFUSE_FEE, GT.REFUSE_FEE))
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = L53.oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()
    signed = {'n': 0}
    res, st, mst = {}, {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        owned_truth = {L53.spk_hex(wallet, ix) for ix in range(G.WINDOW)}
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != GT.TOTAL:
            fail('fixture rows')

        def sign_check(rid, tx, coins, recs, msg):
            w = wallet.witness(msg, recs)
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != b or a != 'accept':
                fail('%s: fixture %r blind %r' % (rid, a, b))
            signed['n'] += 1

        CEIL, BURN = GT.CEIL, GT.BURN_FEE
        O = ('req', 'O', rows, G.FEE, CEIL)
        plans = {
            'intact_burn': [O, ('req', 'burn', rows, BURN, CEIL)],
            'bump_4000': [O, ('req', 'b4000', rows, CEIL, CEIL)],
            'bump_4001': [O, ('req', 'b4001', rows, CEIL + 1, CEIL)],
            'host_ceiling_chain': [O, ('req', 'b3000', rows, 3000, BURN), ('req', 'burn', rows, BURN, BURN)],
            'tamper_then_burn': [O, ('tamper', BURN), ('req', 'burn', rows, BURN, CEIL)],
            'seed_restore_burn': [O, ('seed_restore',), ('req', 'burn', rows, BURN, CEIL)],
            'rollback_burn': [('snapshot', 'pre'), O, ('rollback', 'pre'), ('req', 'burn', rows, BURN, CEIL)],
            'owner_approved_huge_ceiling': [('req', 'O', rows, G.FEE, BURN), ('req', 'burn', rows, BURN, CEIL)],
        }
        if set(plans) != set(GT.EXPECT):
            fail('plan names drifted from gate EXPECT')
        scheds = GT.make_schedules(rows)
        smemo = [{} for _ in scheds]
        pmemo = {n: {} for n in plans}

        def ev(name, kind, c=None, sign=None):
            res[name], st[name] = GT.evaluate(kind, plans, scheds, wallet, owned_truth, pmemo, smemo,
                                              cls=c, sign=sign)

        ev('r53_control', 'r53')
        ev('gate_reference', 'ceiling')
        ev('r54_device54', 'candidate', cls, sign_check)
        for m in R54_MUTANTS:
            ev('r54_mutant_' + m, 'candidate', getattr(F, m))
        mscheds, mmemos, fallbacks = mut_schedules(rows, wallet)
        for name, kind, c in (('r53_control', 'r53', None), ('gate_reference', 'ceiling', None),
                              ('r54_device54', 'candidate', cls)):
            _, mst[name] = GT.evaluate(kind, {}, mscheds, wallet, owned_truth, {}, mmemos, cls=c)
    finally:
        det.restore()

    bad = []
    c = res['r53_control']['intact_burn']
    if c['labels'] != ['NEW', 'BUMP'] or c['uncovered_sat'] != GT.BURN_FEE - G.FEE:
        bad.append(['r53 control intact_burn', c])
    ref_p = GT.clean_problems(res['gate_reference'], st['gate_reference'])
    if ref_p:
        bad.append(['gate reference', ref_p])
    r54_p = GT.clean_problems(res['r54_device54'], st['r54_device54'])
    if r54_p:
        bad.append(['R5.4 Device54 fails gate', r54_p])
    if st['r54_device54']['fee_refusals'] == 0:
        bad.append(['random gate never exercised the R5.4 ceiling', st['r54_device54']])
    kills = {}
    for m in R54_MUTANTS:
        k, hit = killed(res['r54_mutant_' + m], st['r54_mutant_' + m])
        kills[m] = {'killed': k, 'scenarios_uncovered_sat': hit,
                    'random_violations': st['r54_mutant_' + m]['violations'],
                    'worst_random_uncovered_sat': st['r54_mutant_' + m]['worst_uncovered_sat']}
        if not k:
            bad.append(['R5.4 mutant survived Red-Team vectors', m])
    for name in ('gate_reference', 'r54_device54'):
        if mst[name]['violations'] or mst[name]['ext_violations']:
            bad.append(['redirect/split schedules leak', name, mst[name]])
    if mst['r53_control']['violations'] == 0:
        bad.append(['r53 control never leaked in redirect/split schedules', mst['r53_control']])
    if signed['n'] == 0:
        bad.append(['no signed releases validated'])
    if bad:
        fail(json.dumps(bad, default=str)[:4000])

    keys = ('labels', 'refusals', 'uncovered_sat', 'ext_uncovered_sat', 'max_outflow_sat')
    diff_scen = sorted(n for n in plans if any(res['r54_device54'][n][k] != res['gate_reference'][n][k] for k in keys))
    skeys = ('releases', 'fee_refusals', 'violations')
    diff_rand = [k for k in skeys if st['r54_device54'][k] != st['gate_reference'][k]]
    diff_mut = [k for k in skeys if mst['r54_device54'][k] != mst['gate_reference'][k]]
    r54_sha = hashlib.sha256(R54_PATH.read_bytes()).hexdigest()
    report = {
        'schema': 'sitoshi/redteam/0102-r54-veto-replay/1',
        'target': 'specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py Device54 (Turn 528)',
        'r54_sha256': r54_sha,
        'r54_matches_turn528_self_sha256': r54_sha == T528_SELF_SHA,
        'gate_sha256': hashlib.sha256(GATE_PATH.read_bytes()).hexdigest(),
        'turn529_discover_gap': {'searched': GAP.get('searched'), 'found': GAP.get('found'),
                                 'status': GAP.get('status'),
                                 'cause': 'glob sit_bip_0102_r5[4-9]*.py misses sit_bip_0102_v04_r54_*.py and the class is Device54, not Device; this replay loads it by explicit path'},
        'r53_control_intact_burn': c,
        'r54_scenarios': res['r54_device54'],
        'r54_random_gate': st['r54_device54'],
        'reference_random_gate': st['gate_reference'],
        'redirect_split_schedules': {'schedules': MUT_SCHEDULES, 'build_fallbacks': fallbacks,
                                     'r54': mst['r54_device54'], 'reference': mst['gate_reference'],
                                     'r53_control': mst['r53_control']},
        'differential_vs_reference': {'scenarios_differing': diff_scen, 'gate_random_fields_differing': diff_rand,
                                      'redirect_split_fields_differing': diff_mut,
                                      'identical': not (diff_scen or diff_rand or diff_mut)},
        'architect_mutants_under_redteam_vectors': kills,
        'signed_releases_checked_by_both_validators': signed['n'],
        'veto_status': {
            'closed': ['SIT-BIP-0102 B4 (Turn 523/529): R5.4 implements R5.3-e and leaks 0 sat over 8 gate vectors, 400 gate schedules and %d redirect/split schedules' % MUT_SCHEDULES,
                       'Turn 481 item 3 closed by Turn 508 (recomputed Turn 523)',
                       'Falcon side-channel verdict reclassified to fn-dsa-512 only (Turn 498): no frozen 0102/0103 path signs with Falcon'],
            'open_blockers': [],
            'non_blocking': ['owner-approval bound, not a spending cap: after log loss a burn shows as NEW with its full fee (R5.4 V18/V19)',
                             'R5.4 log grows one entry per release; the Turn 529 compact_inherit device shows one-entry-per-outpoint-set compaction is safe if the inherited ceiling is stored',
                             'no physical display or flash tested; fn-dsa-512 not cleared for hardware signers']},
        'scope': 'Unmodified R5.3, R5.4 and Turn 529 gate loaded by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free subsets; host may delete, roll back or edit log entries but not forge the seed MAC. No device or display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r54_veto_replay.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.4 veto replay: Device54 0 uncovered sat over 8 vectors + %d gate schedules (fee refusals %d) + %d redirect/split schedules; R5.3 control %d; Architect mutants killed %d/3 (%s); differential identical=%s; %d signed releases validated; B4 closed, 0 open blockers'
          % (st['r54_device54']['schedules'], st['r54_device54']['fee_refusals'], MUT_SCHEDULES, c['uncovered_sat'],
             sum(1 for v in kills.values() if v['killed']),
             ', '.join('%s %d' % (m, max(list(kills[m]['scenarios_uncovered_sat'].values()) + [kills[m]['worst_random_uncovered_sat']])) for m in R54_MUTANTS),
             report['differential_vs_reference']['identical'], signed['n']))


if __name__ == '__main__':
    main()
