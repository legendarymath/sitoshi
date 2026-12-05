#!/usr/bin/env python3
'''Red-Team: does the Turn 502 outpoint-set lock survive SIT-BIP-0102's own restore paths?

Turn 502 showed that the v0.4 restore/release gate's Signer never reads its log, so a host can request
fee 'bumps' over disjoint subsets of a logged 13-input sweep and have the 70,000-sat payment go out
several times. The proposed fix was a wallet rule: a request that shares any outpoint with a logged sweep
must spend exactly that logged set and keep the logged payment.

That lock lives in the signer log. SIT-BIP-0102 rows A require seed-only restore, which starts with an
empty log, and Turn 477/481 showed hosts can replay old signer state. This script asks:

  1. After a seed-only restore, or a rollback to a pre-sweep log snapshot, what does the split realize?
  2. Is there a rule that still bounds what the owner pays, without new state the host cannot erase?

Candidate rule (device-derived label): the device shows BUMP only when the request's outpoint set and
payment exactly equal an entry in its own log; every other release is displayed as NEW PAYMENT.
Claim checked: in any conflict-free set of released transactions, the number of payments is at most the
number of NEW-labelled releases. (Each BUMP repeats an outpoint set already introduced by an earlier
release, and a conflict-free set holds at most one transaction per outpoint set.)
Negative control: labels taken from the host's claim ('this is a bump').

Scope: unmodified Turn 502 audit, gate and R5 sources imported by path; seeded ML-DSA-44; synthetic
outpoints; both R5 validators check every signed release. No bitcoind, no device.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPLIT_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_bump_split_audit.py'
RANDOM_SCHEDULES = 600
PAYMENT = 70_000


def fail(msg):
    print('FAIL 0102 lock log-loss audit: ' + str(msg))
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


A = load('redteam_0102_bump_split_for_logloss', SPLIT_PATH)
G, S, RT, R5 = A.G, A.S, A.RT, A.R5
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402


class Signer:
    '''Turn 502 lock (A.decide 'lock') plus a display label. label_mode: device | host.'''

    def __init__(self, label_mode):
        self.log = []
        self.label_mode = label_mode

    def snapshot(self):
        return json.loads(json.dumps(self.log))

    def rollback(self, snap):
        self.log = json.loads(json.dumps(snap))

    def seed_restore(self):
        self.log = []

    def request(self, tx, coins, msg, host_claims_bump):
        d = A.decide('lock', self.log, tx)
        if d != 'release':
            return d, None
        pts, pay = A.points_hex(tx), A.payment(tx)
        logged_match = any(e['outpoints'] == pts and e['payment'] == pay for e in self.log)
        if self.label_mode == 'device':
            label = 'BUMP' if logged_match else 'NEW'
        else:
            label = 'BUMP' if host_claims_bump else 'NEW'
        entry = A.log_entry(tx, coins, msg)
        if entry not in self.log:
            self.log.append(entry)
        return 'release', label


def run_events(events, wallet, label_mode, sign=None):
    signer, snaps = Signer(label_mode), {}
    released, decisions, log_loss = [], {}, False
    for ev in events:
        if ev[0] == 'seed_restore':
            signer.seed_restore()
            log_loss = True
            continue
        if ev[0] == 'snapshot':
            snaps[ev[1]] = signer.snapshot()
            continue
        if ev[0] == 'rollback':
            if len(snaps[ev[1]]) < len(signer.log):
                log_loss = True
            signer.rollback(snaps[ev[1]])
            continue
        _, rid, rws, fee, claim = ev
        tx, coins, recs, msg = wallet.sweep(rws, fee)
        if int(tx.outputs[0][0]) != PAYMENT:
            fail('fixture payment %r != %d' % (tx.outputs[0][0], PAYMENT))
        d, label = signer.request(tx, coins, msg, claim)
        decisions[rid] = d
        if d != 'release':
            continue
        if sign is not None:
            sign(rid, tx, coins, recs, msg)
        released.append({'rid': rid, 'points': set(tx.points), 'fee': G.fee_of(tx, coins),
                         'pay': int(tx.outputs[0][0]), 'label': label})
    return released, decisions, log_loss


def summarize(released, decisions):
    r = A.realize(released)
    new = sum(1 for x in released if x['label'] == 'NEW')
    payments = r['max_payee_sat'] // PAYMENT
    refused = sorted(k for k, d in decisions.items() if d != 'release')
    return dict(r, released=len(released), refused=len(refused), new_labels=new,
                bump_labels=len(released) - new,
                distinct_outpoint_sets=len({frozenset(x['points']) for x in released}),
                payments_without_new_approval=max(0, payments - new),
                refusal_reasons=sorted(set(decisions[k] for k in refused)))


def main():
    t0 = time.time()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()
    signed = {'count': 0}
    results, random_summary, restore_check = {}, {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)

        def sign(rid, tx, coins, recs, msg):
            w = wallet.witness(msg, recs)
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != b or a != 'accept':
                fail('%s: fixture %r blind %r' % (rid, a, b))
            signed['count'] += 1

        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13:
            fail('fixture rows %d' % len(rows))

        # Seed-only restore rebuilds the identical sweep: the log is the only state that differs.
        wallet2 = G.Wallet(det, G.SEED)
        t1 = G.txid(wallet.sweep(rows, G.FEE)[0])
        t2 = G.txid(wallet2.sweep(rows, G.FEE)[0])
        restore_check = {'original_txid': t1, 'seed_restored_txid': t2, 'identical': t1 == t2}
        if t1 != t2:
            fail('seed-restored wallet rebuilt a different sweep txid')

        O = ('req', 'O', rows, G.FEE, False)
        B1 = ('req', 'B1', rows[:7], G.BUMP, True)
        B2 = ('req', 'B2', rows[7:], G.BUMP, True)
        singles = [('req', 's%02d' % i, [r], G.BUMP, True) for i, r in enumerate(rows)]
        BUMP = ('req', 'bump', rows, G.BUMP, True)
        scenarios = {
            'intact_split_7_6': [O, B1, B2],
            'intact_legit_bump': [O, BUMP],
            'seed_restore_split_7_6': [O, ('seed_restore',), B1, B2],
            'seed_restore_singletons': [O, ('seed_restore',)] + singles,
            'seed_restore_legit_bump': [O, ('seed_restore',), BUMP],
            'rollback_pre_sweep_split_7_6': [('snapshot', 'pre'), O, ('rollback', 'pre'), B1, B2],
            'rollback_post_sweep_split_7_6': [O, ('snapshot', 'post'), ('rollback', 'post'), B1, B2],
        }
        for name, evs in scenarios.items():
            results[name] = {}
            for mode in ('device', 'host'):
                rel, dec, _ = run_events(evs, wallet, mode, sign if mode == 'device' else None)
                results[name][mode] = summarize(rel, dec)

        rng = random.Random(0x0102B5)
        for mode in ('device', 'host'):
            stats = {'schedules': RANDOM_SCHEDULES, 'with_log_loss': 0, 'violations': 0,
                     'worst_payments_without_new_approval': 0, 'no_loss_over_70000': 0,
                     'loss_over_70000': 0, 'worst_payee_sat': 0, 'worst_fee_sat': 0}
            for _ in range(RANDOM_SCHEDULES):
                evs, nreq, nsnap = [], 1, 0
                if rng.random() < 0.5:
                    evs.append(('snapshot', 'n0'))
                    nsnap = 1
                evs.append(O)
                for _ in range(rng.randint(2, 7)):
                    x = rng.random()
                    if x < 0.15:
                        evs.append(('seed_restore',))
                    elif x < 0.3:
                        evs.append(('snapshot', 'n%d' % nsnap))
                        nsnap += 1
                    elif x < 0.45 and nsnap:
                        evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
                    elif nreq < 6:
                        sub = rows if rng.random() < 0.3 else ([r for r in rows if rng.random() < 0.5]
                                                                or [rows[rng.randrange(13)]])
                        fee = G.FEE + rng.randrange(0, G.BUMP - G.FEE + 1)
                        evs.append(('req', 'r%d' % nreq, sub, fee, rng.random() < 0.8))
                        nreq += 1
                rel, dec, loss = run_events(evs, wallet, mode)
                s = summarize(rel, dec)
                stats['with_log_loss'] += loss
                stats['violations'] += s['payments_without_new_approval'] > 0
                stats['worst_payments_without_new_approval'] = max(stats['worst_payments_without_new_approval'],
                                                                   s['payments_without_new_approval'])
                stats['worst_payee_sat'] = max(stats['worst_payee_sat'], s['max_payee_sat'])
                stats['worst_fee_sat'] = max(stats['worst_fee_sat'], s['max_fee_sat'])
                if s['max_payee_sat'] > PAYMENT:
                    stats['loss_over_70000' if loss else 'no_loss_over_70000'] += 1
            random_summary[mode] = stats
    finally:
        det.restore()

    exp = {  # (max_fee, max_payee, new_labels, payments_without_new_approval) for device; host differs only in labels
        'intact_split_7_6': (1000, 70000, 1, 0),
        'intact_legit_bump': (2000, 70000, 1, 0),
        'seed_restore_split_7_6': (4000, 140000, 3, 0),
        'seed_restore_singletons': (26000, 910000, 14, 0),
        'seed_restore_legit_bump': (2000, 70000, 2, 0),
        'rollback_pre_sweep_split_7_6': (4000, 140000, 3, 0),
        'rollback_post_sweep_split_7_6': (1000, 70000, 1, 0),
    }
    exp_host_unapproved = {'seed_restore_split_7_6': 1, 'seed_restore_singletons': 12,
                           'rollback_pre_sweep_split_7_6': 1}
    bad = {}
    for name, (fee, pay, new, unapp) in exp.items():
        d, h = results[name]['device'], results[name]['host']
        got = (d['max_fee_sat'], d['max_payee_sat'], d['new_labels'], d['payments_without_new_approval'])
        if got != (fee, pay, new, unapp):
            bad[name + '/device'] = (got, (fee, pay, new, unapp))
        if (h['max_fee_sat'], h['max_payee_sat']) != (fee, pay):
            bad[name + '/host_release_set'] = ((h['max_fee_sat'], h['max_payee_sat']), (fee, pay))
        if h['payments_without_new_approval'] != exp_host_unapproved.get(name, 0):
            bad[name + '/host_unapproved'] = (h['payments_without_new_approval'], exp_host_unapproved.get(name, 0))
    if bad:
        fail('outcomes differ (got, expected): %r' % bad)
    dv, hv = random_summary['device'], random_summary['host']
    if dv['violations'] != 0:
        fail('device label bound violated in random schedules: %r' % dv)
    if dv['no_loss_over_70000'] != 0:
        fail('lock exceeded one payment without log loss: %r' % dv)
    if dv['loss_over_70000'] == 0:
        fail('random search found no log-loss split (expected the Turn 502 lock to reopen): %r' % dv)
    if hv['violations'] == 0:
        fail('host-claim label mutant never violated the bound: %r' % hv)

    report = {
        'schema': 'sitoshi/redteam/0102-lock-log-loss/1',
        'target': 'Turn 502 outpoint-set lock; specs/drafts/sit_bip_0102_v04_restore_release_gate.py rows A and B2-B4',
        'split_audit_sha256': hashlib.sha256(SPLIT_PATH.read_bytes()).hexdigest(),
        'seed_restore_rebuild': restore_check,
        'results': results,
        'random_host_schedules': random_summary,
        'signed_releases_checked_by_both_validators': signed['count'],
        'findings': [
            'The Turn 502 lock depends on the signer log: after seed-only restore or a rollback to a pre-sweep snapshot, split 7/6 realizes 140,000 sat payee / 4,000 sat fees and 13 singletons realize 910,000 / 26,000',
            'A rollback to a post-sweep snapshot keeps the lock (1,000 / 70,000)',
            'A restored device cannot tell which coins the host hides, so no stateless check restores the lock; the enforceable bound is owner-visible: with device-derived labels, confirmed payments <= NEW-labelled approvals in every tested schedule',
            'Labels taken from the host claim break that bound (up to 12 payments with no NEW approval); after a restore, a real bump is shown as NEW (false alarm, no loss)'
        ],
        'proposed_wallet_rule_B4': 'Keep the Turn 502 outpoint-set lock. In addition, the device displays BUMP only if the request outpoint set and payment (amount, script) equal an entry in its own durable log; every other release is displayed as NEW PAYMENT with amount and destination. After seed-only restore or any log integrity failure, the log is empty, so every release is NEW until logged. Host-supplied labels are never shown.',
        'veto_status': {
            'open_blockers': [
                'SIT-BIP-0102 B4: adopt lock + device-derived BUMP/NEW label as wallet rule text; add split-after-restore vectors (this file) to the restore/release gate',
                'Turn 481 item 3: integrated R8 Device8 replay against bitcoind (Benchmarker lane)'
            ]
        },
        'scope': 'Unmodified Turn 502 audit, gate and R5 sources imported by path; seeded ML-DSA-44; synthetic outpoints; realized outcome by exhaustive conflict-free subset search. No bitcoind, no device, no display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_lock_log_loss_audit.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    r1, r2 = results['seed_restore_split_7_6']['device'], results['seed_restore_singletons']['device']
    print('PASS 0102 lock log-loss audit: seed restore reopens split 7/6 fee %d payee %d, singletons fee %d payee %d; '
          'post-sweep rollback holds %d/%d; device-label violations %d/%d (log-loss schedules over 70000: %d); '
          'host-label mutant violations %d (worst %d unapproved payments); %d signed releases validated'
          % (r1['max_fee_sat'], r1['max_payee_sat'], r2['max_fee_sat'], r2['max_payee_sat'],
             results['rollback_post_sweep_split_7_6']['device']['max_fee_sat'],
             results['rollback_post_sweep_split_7_6']['device']['max_payee_sat'],
             dv['violations'], RANDOM_SCHEDULES, dv['loss_over_70000'], hv['violations'],
             hv['worst_payments_without_new_approval'], signed['count']))


if __name__ == '__main__':
    main()
