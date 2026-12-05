#!/usr/bin/env python3
'''Red-Team audit of the SIT-BIP-0102 v0.4 restore/release gate, rows B2-B4 (offline fee bumps).

Turn 495's gate claims that a fee bump spends the same outpoints as the original, so at most the
larger fee is paid. Its Signer appends (txid, digest, fee shown, outpoints) to a log but never reads
the log before releasing a signature. The bound therefore holds only for the inputs the gate chose.

Attack: after the 13-input sweep (fee 1,000 sat, payment 70,000 sat) is logged, the host asks for
"bumps" that each spend a disjoint subset of the same deposits at 2,000 sat. Every bump conflicts with
the original but not with the others, so all of them can confirm. Each one repeats the payment.

Defense (wallet rule, no consensus change): a request that shares any outpoint with a logged sweep
must spend exactly that logged outpoint set and keep its payment output; otherwise refuse. A weaker
mutant that lets a bump spend any subset of the logged set is tested as a negative control.

Realized outcome = the conflict-free subset of released transactions that maximizes the fee (and,
separately, the payee total), found by exhaustive search. Every released spend must be accepted by
both of R5's validators (fixture and blind stock-liboqs).

Scope: unmodified gate and R5 files imported by path; seeded ML-DSA-44; synthetic outpoints. No bitcoind, no device.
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
GATE_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_v04_restore_release_gate.py'
RANDOM_SCHEDULES = 400


def fail(msg):
    print('FAIL 0102 bump-split audit: ' + str(msg))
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


G = load('sit_bip_0102_v04_gate_for_redteam_split', GATE_PATH)
S, RT, R5 = G.S, G.RT, G.R5
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402


def script_hex(s):
    return s.hex() if isinstance(s, (bytes, bytearray)) else str(s)


def payment(tx):
    amt, spk = tx.outputs[0]
    return [int(amt), script_hex(spk)]


def points_hex(tx):
    return sorted(p.hex() for p in tx.points)


def log_entry(tx, coins, msg):
    return {'txid': G.txid(tx), 'digest': msg.hex(), 'fee_shown': G.fee_of(tx, coins),
            'outpoints': points_hex(tx), 'payment': payment(tx)}


def decide(kind, log, tx):
    '''r5: the gate's Signer (never reads its log). lock: exact outpoint-set lock. subset: mutant.'''
    if kind == 'r5':
        return 'release'
    pts = points_hex(tx)
    pay = payment(tx)
    for e in log:
        if not set(e['outpoints']) & set(pts):
            continue
        if kind == 'subset':
            if not set(pts) <= set(e['outpoints']):
                return 'refused: spends outside logged sweep'
        elif pts != e['outpoints']:
            return 'refused: partial overlap with logged sweep'
        if pay != e['payment']:
            return 'refused: replacement changes payment'
    return 'release'


def realize(released):
    '''Exhaustive conflict-free subsets: (max fee, payee at that subset), (max payee).'''
    n = len(released)
    best_fee, best_fee_pay, best_pay = 0, 0, 0
    for mask in range(1, 1 << n):
        seen, fee, pay, ok = set(), 0, 0, True
        for i in range(n):
            if mask >> i & 1:
                ps = released[i]['points']
                if seen & ps:
                    ok = False
                    break
                seen |= ps
                fee += released[i]['fee']
                pay += released[i]['pay']
        if not ok:
            continue
        if fee > best_fee or (fee == best_fee and pay > best_fee_pay):
            best_fee, best_fee_pay = fee, pay
        best_pay = max(best_pay, pay)
    return {'max_fee_sat': best_fee, 'payee_at_max_fee_sat': best_fee_pay, 'max_payee_sat': best_pay}


def main():
    t0 = time.time()
    gate_sha = hashlib.sha256(GATE_PATH.read_bytes()).hexdigest()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()

    def both(rid, tx, coins, w):
        try:
            S.validate(tx, coins, w, det)
            a = 'accept'
        except S.Invalid as exc:
            a = str(exc)
        b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
        if a != b:
            fail('%s: fixture %r vs blind %r' % (rid, a, b))
        return a

    results, random_summary = {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        extra = [r for r in store if r[0] >= G.WINDOW]
        if len(rows) != 13 or len(extra) != 1:
            fail('fixture rows %d extra %d' % (len(rows), len(extra)))

        O = ('O', rows, G.FEE)
        scenarios = {
            'legit_same_set_bump': [O, ('bump', rows, G.BUMP)],
            'split_7_6': [O, ('B1', rows[:7], G.BUMP), ('B2', rows[7:], G.BUMP)],
            'split_13_singletons': [O] + [('s%02d' % i, [r], G.BUMP) for i, r in enumerate(rows)],
            'fresh_disjoint_sweep_1500': [O, ('fresh1500', extra, G.FEE)],
        }
        for name, reqs in scenarios.items():
            results[name] = {}
            for kind in ('r5', 'lock', 'subset'):
                log, released, decisions = [], [], {}
                for rid, rws, fee in reqs:
                    tx, coins, recs, msg = wallet.sweep(rws, fee)
                    d = decide(kind, log, tx)
                    decisions[rid] = d
                    if d != 'release':
                        continue
                    entry = log_entry(tx, coins, msg)
                    if entry not in log:
                        log.append(entry)
                    log = json.loads(json.dumps(log))  # durable across a crash between requests
                    w = wallet.witness(msg, recs)
                    v = both(name + '/' + kind + '/' + rid, tx, coins, w)
                    if v != 'accept':
                        fail('%s/%s/%s released spend rejected: %s' % (name, kind, rid, v))
                    released.append({'points': set(tx.points), 'fee': G.fee_of(tx, coins), 'pay': tx.outputs[0][0]})
                refused = sorted(k for k, d in decisions.items() if d != 'release')
                results[name][kind] = dict(realize(released), released=len(released), refused=len(refused),
                                           refusal_reasons=sorted(set(decisions[k] for k in refused)))

        # Seeded random host schedules: decision logic only (no signing needed to decide).
        rng = random.Random(0x0102B4)
        for kind in ('r5', 'lock', 'subset'):
            worst_fee = worst_pay = over = 0
            for _ in range(RANDOM_SCHEDULES):
                log, released = [], []
                reqs = [(rows, G.FEE)]
                for _ in range(rng.randint(1, 4)):
                    if rng.random() < 0.3:
                        sub = rows
                    else:
                        sub = [r for r in rows if rng.random() < 0.5] or [rows[rng.randrange(13)]]
                    reqs.append((sub, G.FEE + rng.randrange(0, G.BUMP - G.FEE + 1)))
                for rws, fee in reqs:
                    tx, coins, recs, msg = wallet.sweep(rws, fee)
                    if decide(kind, log, tx) != 'release':
                        continue
                    entry = log_entry(tx, coins, msg)
                    if entry not in log:
                        log.append(entry)
                    released.append({'points': set(tx.points), 'fee': G.fee_of(tx, coins), 'pay': tx.outputs[0][0]})
                r = realize(released)
                worst_fee = max(worst_fee, r['max_fee_sat'])
                worst_pay = max(worst_pay, r['max_payee_sat'])
                over += r['max_fee_sat'] > G.BUMP or r['max_payee_sat'] > 70_000
            random_summary[kind] = {'schedules': RANDOM_SCHEDULES, 'worst_fee_sat': worst_fee,
                                    'worst_payee_sat': worst_pay, 'schedules_over_bound': over}
    finally:
        det.restore()

    exp = {
        ('legit_same_set_bump', 'r5'): (2000, 70000), ('legit_same_set_bump', 'lock'): (2000, 70000),
        ('legit_same_set_bump', 'subset'): (2000, 70000),
        ('split_7_6', 'r5'): (4000, 140000), ('split_7_6', 'lock'): (1000, 70000),
        ('split_7_6', 'subset'): (4000, 140000),
        ('split_13_singletons', 'r5'): (26000, 910000), ('split_13_singletons', 'lock'): (1000, 70000),
        ('split_13_singletons', 'subset'): (26000, 910000),
        ('fresh_disjoint_sweep_1500', 'r5'): (2000, 140000), ('fresh_disjoint_sweep_1500', 'lock'): (2000, 140000),
        ('fresh_disjoint_sweep_1500', 'subset'): (2000, 140000),
    }
    bad = {}
    for (name, kind), (fee, pay) in exp.items():
        got = results[name][kind]
        if (got['max_fee_sat'], got['max_payee_sat']) != (fee, pay):
            bad['%s/%s' % (name, kind)] = (got['max_fee_sat'], got['max_payee_sat'], fee, pay)
    if bad:
        fail('outcomes differ (got fee, payee, expected fee, payee): %r' % bad)
    if results['fresh_disjoint_sweep_1500']['lock']['refused'] != 0:
        fail('lock over-refuses a disjoint fresh sweep')
    if random_summary['lock']['schedules_over_bound'] != 0:
        fail('lock exceeded bound in random search: %r' % random_summary['lock'])
    if random_summary['r5']['schedules_over_bound'] == 0 or random_summary['subset']['schedules_over_bound'] == 0:
        fail('positive controls did not exceed the bound: %r' % random_summary)

    legit = results['legit_same_set_bump']['r5']
    split = results['split_7_6']['r5']
    overpay_split = (split['max_payee_sat'] + split['max_fee_sat']) - (legit['max_payee_sat'] + legit['max_fee_sat'])
    single = results['split_13_singletons']['r5']
    overpay_single = (single['max_payee_sat'] + single['max_fee_sat']) - (legit['max_payee_sat'] + legit['max_fee_sat'])
    report = {
        'schema': 'sitoshi/redteam/0102-bump-split/1',
        'target': 'specs/drafts/sit_bip_0102_v04_restore_release_gate.py rows B2-B4',
        'gate_sha256': gate_sha,
        'finding': 'The gate Signer appends to its log but never consults it; the B4 max-fee bound is a property of the chosen test inputs, not a signer rule. Disjoint-subset bumps of a logged sweep each repeat the payment and can all confirm.',
        'results': results,
        'random_host_schedules': random_summary,
        'owner_overpay_vs_legit_bump_sat': {'split_7_6': overpay_split, 'split_13_singletons': overpay_single},
        'proposed_wallet_rule': 'Before release, if a request shares any outpoint with a logged sweep, it must spend exactly that logged outpoint set and keep the logged payment output (amount and script); otherwise refuse. Requests disjoint from every logged set are fresh approvals.',
        'negative_control': 'Allowing a bump to spend any subset of the logged set (same payment) still realizes the split attack.',
        'veto_status': {
            'new_blocker': 'SIT-BIP-0102 v0.4 fee-bump approval integrity: adopt the outpoint-set lock as wallet rule text and add split-bump refusal vectors to the restore/release gate',
            'still_open': ['Turn 481 item 3: integrated R8 Device8 replay against bitcoind (Benchmarker lane)'],
        },
        'scope': 'Unmodified gate and R5 sources imported by path; seeded ML-DSA-44; synthetic outpoints; realized outcome by exhaustive conflict-free subset search. No bitcoind, no device.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_bump_split_audit.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS 0102 bump-split audit: gate signer split 7/6 realizes fee %d payee %d, 13 singletons fee %d payee %d; '
          'outpoint lock holds %d/%d; subset mutant %d/%d; random lock over-bound %d/%d, r5 %d, subset %d'
          % (split['max_fee_sat'], split['max_payee_sat'], single['max_fee_sat'], single['max_payee_sat'],
             results['split_7_6']['lock']['max_fee_sat'], results['split_7_6']['lock']['max_payee_sat'],
             results['split_7_6']['subset']['max_fee_sat'], results['split_7_6']['subset']['max_payee_sat'],
             random_summary['lock']['schedules_over_bound'], RANDOM_SCHEDULES,
             random_summary['r5']['schedules_over_bound'], random_summary['subset']['schedules_over_bound']))


if __name__ == '__main__':
    main()
