#!/usr/bin/env python3
'''SIT-BIP-0102 R5.1 wallet rule: outpoint-set lock for offline fee bumps (closes Red-Team Turn 502).

Turn 502 showed that the Turn 495 gate's Signer writes (txid, digest, fee, outpoints) to its log but
never reads it. A host can therefore ask for replacements that each spend a disjoint subset of a logged
sweep. A 7 + 6 split pays the 70,000-sat payment twice; 13 single-input requests pay it 13 times.

R5.1 (signer-local; no consensus or wire change). Before releasing a signature the signer reads its
durable log. If the request shares any outpoint with a logged entry, the request must
  (a) spend exactly that entry's outpoint set, and
  (b) keep the same output count, the same payment output (amount and script) and the same change script.
Otherwise the signer refuses. A request disjoint from every logged set is a fresh approval under the
owner's normal review. The log entry is written before the signature leaves the device.

Under R5.1 every released transaction that touches a logged set spends that whole set, so any two of
them conflict. At most one confirms, the payment is made once, and the fee is at most the largest
approved fee. The gate's original Signer is the positive control and must still realize the split.

Residual (vector L13): the lock is only as strong as the log. A host that rolls the log back to before
the original entry gets the split released again. This is the 0102 analogue of Turn 477's stale-state
replay against 0103 and is handed to Red-Team.

Scope: unmodified Turn 495 gate and R5 sources imported by path; seeded ML-DSA-44; synthetic outpoints.
No bitcoind, no device.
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

HERE = Path(__file__).resolve().parent
GATE_PATH = HERE / 'sit_bip_0102_v04_restore_release_gate.py'
PAY = 70_000
LOW_FEE = 500
RANDOM_SCHEDULES = 400
REFUSE_OVERLAP = 'refused: partial overlap with logged sweep'
REFUSE_PAYMENT = 'refused: replacement changes payment'


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.1 bump lock: ' + str(msg))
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


G = load('sit_bip_0102_v04_gate_for_r51_lock', GATE_PATH)
S, RT, R5 = G.S, G.RT, G.R5
EXT = G.EXT
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402


def hx(s):
    return s.hex() if isinstance(s, (bytes, bytearray)) else str(s)


def build(wallet, rows, fee, pay=PAY, pay_spk=None, change_spk=None):
    '''Same construction as the gate Wallet.sweep, with the payment and change outputs exposed.'''
    pay_spk = EXT[0] if pay_spk is None else pay_spk
    change_spk = EXT[1] if change_spk is None else change_spk
    pts = tuple(r[1] for r in rows)
    coins = {r[1]: (r[2], r[3]) for r in rows}
    total = sum(r[2] for r in rows)
    tx = S.Tx(pts, (0xfffffffd,) * len(pts), ((pay, pay_spk), (total - pay - fee, change_spk)))
    recs = S.wallet_records(wallet.root, [r[0] for r in rows], True)
    return tx, coins, recs, S.message(tx, coins, recs)


def entry(tx, coins, msg):
    return {'txid': G.txid(tx), 'digest': msg.hex(), 'fee_shown': G.fee_of(tx, coins),
            'outpoints': sorted(p.hex() for p in tx.points),
            'payment': [int(tx.outputs[0][0]), hx(tx.outputs[0][1])],
            'change_script': hx(tx.outputs[-1][1]), 'n_outputs': len(tx.outputs)}


def lock_decide(log, tx):
    '''R5.1: any overlap with a logged sweep requires the identical outpoint set and payment.'''
    pts = sorted(p.hex() for p in tx.points)
    pay = [int(tx.outputs[0][0]), hx(tx.outputs[0][1])]
    for e in log:
        if not set(e['outpoints']) & set(pts):
            continue
        if pts != e['outpoints']:
            return REFUSE_OVERLAP
        if (len(tx.outputs) != e['n_outputs'] or pay != e['payment']
                or hx(tx.outputs[-1][1]) != e['change_script']):
            return REFUSE_PAYMENT
    return 'release'


class LockedSigner:
    '''Reads the durable log, refuses on R5.1, logs before releasing.'''

    def __init__(self, wallet, log):
        self.wallet, self.log = wallet, log

    def release(self, tx, coins, recs, msg):
        d = lock_decide(self.log, tx)
        if d != 'release':
            return d, None
        e = entry(tx, coins, msg)
        if e not in self.log:
            self.log.append(e)
        return d, self.wallet.witness(msg, recs)


class GateSigner:
    '''Positive control: the unmodified Turn 495 Signer (never reads its log).'''

    def __init__(self, wallet, log):
        self.inner = G.Signer(wallet, log)

    def release(self, tx, coins, recs, msg):
        return 'release', self.inner.release(tx, coins, recs, msg)


def rec(tx, coins):
    return {'points': set(tx.points), 'fee': G.fee_of(tx, coins), 'pay': int(tx.outputs[0][0])}


def realize(released):
    '''Exhaustive conflict-free subsets: max fee (payee there) and max payee.'''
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


EXPECTED = {
    'L01.original_13_inputs': 'release',
    'L02.rerelease_after_crash': 'release, identical witness',
    'L03.same_set_bump_2000': 'release',
    'L04.same_set_lower_fee_500': 'release',
    'L05.split_first_7': REFUSE_OVERLAP,
    'L06.split_last_6': REFUSE_OVERLAP,
    'L07.single_input': REFUSE_OVERLAP,
    'L08.superset_plus_index_1500': REFUSE_OVERLAP,
    'L09.bump_payment_75000': REFUSE_PAYMENT,
    'L10.bump_payment_to_change_script': REFUSE_PAYMENT,
    'L11.bump_change_to_payee_script': REFUSE_PAYMENT,
    'L12.fresh_disjoint_index_1500': 'release',
    'L13.split_after_log_rollback': 'release',
}

SCENARIO_EXPECTED = {
    ('legit_same_set_bump', 'lock'): (2000, 70000), ('legit_same_set_bump', 'gate'): (2000, 70000),
    ('split_7_6', 'lock'): (1000, 70000), ('split_7_6', 'gate'): (4000, 140000),
    ('split_13_singletons', 'lock'): (1000, 70000), ('split_13_singletons', 'gate'): (26000, 910000),
    ('fresh_disjoint_sweep_1500', 'lock'): (2000, 140000), ('fresh_disjoint_sweep_1500', 'gate'): (2000, 140000),
    ('split_after_log_rollback', 'lock'): (4000, 140000), ('split_after_log_rollback', 'gate'): (4000, 140000),
}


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
            fail('%s: fixture validator %r, blind validator %r' % (rid, a, b))
        return a

    out, verdicts, scenarios, rand = {}, {}, {}, {}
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
        ref = wallet.sweep(rows, G.FEE)[0]
        tx0 = build(wallet, rows, G.FEE)[0]
        if tx0.stripped() != ref.stripped():
            fail('builder drifted from the gate Wallet.sweep')
        sweep_txid = G.txid(tx0)

        def ask(rid, signer, kw):
            tx, coins, recs, msg = build(wallet, **kw)
            d, w = signer.release(tx, coins, recs, msg)
            if w is not None:
                v = both(rid, tx, coins, w)
                verdicts[rid] = v
                if v != 'accept':
                    fail('%s released spend rejected: %s' % (rid, v))
            return d, w

        log = []
        d1, w1 = ask('L01', LockedSigner(wallet, log), dict(rows=rows, fee=G.FEE))
        out['L01.original_13_inputs'] = d1
        durable = json.loads(json.dumps(log))
        d2, w2 = ask('L02', LockedSigner(G.Wallet(det, G.SEED), durable), dict(rows=rows, fee=G.FEE))
        out['L02.rerelease_after_crash'] = d2 + (', identical witness' if w2 == w1 else ', different witness')
        if len(durable) != 1:
            fail('re-release added a log entry (%d)' % len(durable))
        lk = LockedSigner(wallet, durable)
        plan = [
            ('L03.same_set_bump_2000', dict(rows=rows, fee=G.BUMP)),
            ('L04.same_set_lower_fee_500', dict(rows=rows, fee=LOW_FEE)),
            ('L05.split_first_7', dict(rows=rows[:7], fee=G.BUMP)),
            ('L06.split_last_6', dict(rows=rows[7:], fee=G.BUMP)),
            ('L07.single_input', dict(rows=[rows[0]], fee=G.BUMP)),
            ('L08.superset_plus_index_1500', dict(rows=rows + extra, fee=G.FEE)),
            ('L09.bump_payment_75000', dict(rows=rows, fee=G.BUMP, pay=PAY + 5000)),
            ('L10.bump_payment_to_change_script', dict(rows=rows, fee=G.BUMP, pay_spk=EXT[1])),
            ('L11.bump_change_to_payee_script', dict(rows=rows, fee=G.BUMP, change_spk=EXT[0])),
            ('L12.fresh_disjoint_index_1500', dict(rows=extra, fee=G.FEE)),
        ]
        for key, kw in plan:
            out[key] = ask(key[:3], lk, kw)[0]
        if len(durable) != 4:
            fail('log holds %d entries, expected L01, L03, L04, L12' % len(durable))
        out['L13.split_after_log_rollback'] = ask('L13', LockedSigner(wallet, []), dict(rows=rows[:7], fee=G.BUMP))[0]

        O = dict(rows=rows, fee=G.FEE)
        plans = {
            'legit_same_set_bump': [O, dict(rows=rows, fee=G.BUMP)],
            'split_7_6': [O, dict(rows=rows[:7], fee=G.BUMP), dict(rows=rows[7:], fee=G.BUMP)],
            'split_13_singletons': [O] + [dict(rows=[r], fee=G.BUMP) for r in rows],
            'fresh_disjoint_sweep_1500': [O, dict(rows=extra, fee=G.FEE)],
            'split_after_log_rollback': [O, None, dict(rows=rows[:7], fee=G.BUMP), dict(rows=rows[7:], fee=G.BUMP)],
        }
        for name, reqs in plans.items():
            scenarios[name] = {}
            for kind, cls in (('lock', LockedSigner), ('gate', GateSigner)):
                slog, released, refused = [], [], 0
                for i, kw in enumerate(reqs):
                    if kw is None:
                        slog.clear()
                        continue
                    tx, coins, recs, msg = build(wallet, **kw)
                    d, w = cls(wallet, slog).release(tx, coins, recs, msg)
                    slog[:] = json.loads(json.dumps(slog))
                    if w is None:
                        refused += 1
                        continue
                    v = both('%s/%s/%d' % (name, kind, i), tx, coins, w)
                    if v != 'accept':
                        fail('%s/%s/%d released spend rejected: %s' % (name, kind, i, v))
                    released.append(rec(tx, coins))
                scenarios[name][kind] = dict(realize(released), released=len(released), refused=refused)

        for kind in ('lock', 'gate'):
            rng = random.Random(0x0102B51)
            worst_fee = worst_pay = over = 0
            for _ in range(RANDOM_SCHEDULES):
                rlog, released = [], []
                reqs = [dict(rows=rows, fee=G.FEE)]
                for _ in range(rng.randint(1, 5)):
                    u = rng.random()
                    fee = G.FEE + rng.randrange(0, G.BUMP - G.FEE + 1)
                    if u < 0.25:
                        reqs.append(dict(rows=rows, fee=fee))
                    elif u < 0.6:
                        sub = [r for r in rows if rng.random() < 0.5] or [rows[rng.randrange(len(rows))]]
                        reqs.append(dict(rows=sub, fee=fee))
                    elif u < 0.75:
                        reqs.append(dict(rows=rows + extra, fee=fee))
                    elif u < 0.9:
                        reqs.append(dict(rows=rows, fee=fee, pay=PAY + 5000))
                    else:
                        reqs.append(dict(rows=rows, fee=fee, pay_spk=EXT[1]))
                for kw in reqs:
                    tx, coins, recs, msg = build(wallet, **kw)
                    if kind == 'lock' and lock_decide(rlog, tx) != 'release':
                        continue
                    e = entry(tx, coins, msg)
                    if e not in rlog:
                        rlog.append(e)
                    released.append(rec(tx, coins))
                r = realize(released)
                worst_fee = max(worst_fee, r['max_fee_sat'])
                worst_pay = max(worst_pay, r['max_payee_sat'])
                over += r['max_fee_sat'] > G.BUMP or r['max_payee_sat'] > PAY
            rand[kind] = {'schedules': RANDOM_SCHEDULES, 'worst_fee_sat': worst_fee,
                          'worst_payee_sat': worst_pay, 'schedules_over_bound': over}
    finally:
        det.restore()

    bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
    if bad or set(out) != set(EXPECTED):
        fail('outcomes differ: %r' % bad)
    sbad = {}
    for (name, kind), (fee, pay) in SCENARIO_EXPECTED.items():
        got = scenarios[name][kind]
        if (got['max_fee_sat'], got['max_payee_sat']) != (fee, pay):
            sbad['%s/%s' % (name, kind)] = (got['max_fee_sat'], got['max_payee_sat'], fee, pay)
    if sbad:
        fail('scenarios differ (got fee, payee, expected fee, payee): %r' % sbad)
    if scenarios['fresh_disjoint_sweep_1500']['lock']['refused'] != 0:
        fail('lock over-refuses a disjoint fresh sweep')
    if rand['lock']['schedules_over_bound'] != 0:
        fail('lock exceeded the bound in random schedules: %r' % rand['lock'])
    if rand['gate']['schedules_over_bound'] == 0:
        fail('positive control never exceeded the bound: %r' % rand['gate'])

    g13, legit = scenarios['split_13_singletons']['gate'], scenarios['legit_same_set_bump']['gate']
    closed = (g13['max_payee_sat'] + g13['max_fee_sat']) - (legit['max_payee_sat'] + legit['max_fee_sat'])
    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-r51-bump-outpoint-lock/1',
        'revision': 'R5.1 (wallet rule; R5 consensus and wire unchanged)',
        'rule_change': 'signer-local only', 'gate_sha256': gate_sha, 'sweep_txid': sweep_txid,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out), 'validator_verdicts': verdicts,
        'scenarios': scenarios, 'random_host_schedules': rand,
        'owner_overpay_closed_sat': closed,
        'rule_text': [
            'R5.1-a: before releasing, read the durable log; if the request shares any outpoint with a logged entry it must spend exactly that entry outpoint set',
            'R5.1-b: it must keep the logged output count, payment output (amount and script) and change script; the fee may differ',
            'R5.1-c: write the log entry before the signature leaves the device; a request disjoint from every logged set is a fresh approval'],
        'residuals': [
            'L13: a log rolled back to before the original entry releases the split again (realized 4,000 sat fee, 140,000 sat paid); needs a stateless or monotonic defence like 0103 R8',
            'a same-set replacement at a lower fee (L04) is released; it conflicts with the original, so the bound holds, but Core relay will refuse it under RBF rules'],
        'handoff': ['Red-Team: attack R5.1 without a log rollback, then propose the L13 defence', 'Benchmarker: replay L03/L05/L12 on regtest once a 0102 carrier exists'],
        'scope': 'Unmodified Turn 495 gate and R5 imported by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free realization. No bitcoind, no device.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    s76, s13 = scenarios['split_7_6'], scenarios['split_13_singletons']
    print('PASS SIT-BIP-0102 R5.1 bump lock: %d outcomes (%s); split 7/6 gate %d/%d vs lock %d/%d sat; 13 singletons gate %d/%d vs lock %d/%d sat; '
          'random lock over-bound %d/%d, gate %d; rollback residual %d/%d; overpay closed %d sat'
          % (len(out), digest[:16], s76['gate']['max_fee_sat'], s76['gate']['max_payee_sat'], s76['lock']['max_fee_sat'],
             s76['lock']['max_payee_sat'], s13['gate']['max_fee_sat'], s13['gate']['max_payee_sat'], s13['lock']['max_fee_sat'],
             s13['lock']['max_payee_sat'], rand['lock']['schedules_over_bound'], RANDOM_SCHEDULES, rand['gate']['schedules_over_bound'],
             scenarios['split_after_log_rollback']['lock']['max_fee_sat'], scenarios['split_after_log_rollback']['lock']['max_payee_sat'], closed))


if __name__ == '__main__':
    main()
