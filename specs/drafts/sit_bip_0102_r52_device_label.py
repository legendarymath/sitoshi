#!/usr/bin/env python3
'''SIT-BIP-0102 R5.2 wallet rule: device-derived BUMP / NEW labels over a sealed signer log.

Red-Team Turn 504 showed that the R5.1 outpoint-set lock (Turn 506) is only as durable as the signer
log. After a seed-only restore, or a rollback to a pre-sweep snapshot, a host can again obtain a 7 + 6
split of the 13-input sweep (140,000 sat paid, 4,000 sat fees) or 13 single-input 'bumps' (910,000 sat
paid, 26,000 sat fees). A restored device cannot see which coins the host is hiding, so no stateless
check restores the lock. What it can do is stop the host from deciding what the owner sees.

R5.2 (signer-local; R5 consensus and wire unchanged; R5.1 lock kept):
  a. Each log entry is sealed with HMAC-SHA256 under a key derived from the wallet seed. The device
     ignores entries whose seal fails, for both the lock and the label. A host can delete or roll back
     the log; it cannot add or edit entries.
  b. The device computes the label from its own trusted entries, before writing the new one:
       RESEND       the txid is already logged;
       BUMP         outpoint set, output count, payment (amount and script) and change script equal a
                    logged entry;
       NEW PAYMENT  otherwise, showing payment amount, destination script and the fee computed from
                    the prevout amounts inside the signed digest.
     A host claim such as 'this is a bump' is never shown.
  c. With an empty or rolled-back log every release is NEW until logged. A genuine bump after a restore
     therefore shows as NEW: a false alarm, never a hidden payment.

Claim tested: in every conflict-free set of released transactions, each transaction maps to a distinct
NEW-labelled release with the same outpoint set and payment (its origin). BUMP and RESEND repeat an
origin's outpoint set, so they conflict with it. Confirmed payments therefore never exceed the NEW
payments the owner approved. Under the R5.1 lock a release is NEW exactly when it is disjoint from every
trusted entry; the script asserts that as well.

Negative controls: labels taken from the host claim, and a device that trusts unsealed entries.

Scope: unmodified R5.1, Turn 495 gate and R5 sources imported by path; seeded ML-DSA-44; synthetic
outpoints; both R5 validators check every signed release. No bitcoind, no device, no display.
'''
import contextlib
import hashlib
import hmac
import importlib.util
import io
import json
import random
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R51_PATH = HERE / 'sit_bip_0102_r51_bump_outpoint_lock.py'
RANDOM_SCHEDULES = 600
LOW_FEE = 500


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.2 device label: ' + str(msg))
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


L = load('sit_bip_0102_r51_for_r52_label', R51_PATH)
G, S, RT, R5, EXT, PAY = L.G, L.S, L.RT, L.R5, L.EXT, L.PAY
build, entry, lock_decide, hx = L.build, L.entry, L.lock_decide, L.hx
REFUSE_OVERLAP, REFUSE_PAYMENT = L.REFUSE_OVERLAP, L.REFUSE_PAYMENT
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

_SEED = G.SEED if isinstance(G.SEED, (bytes, bytearray)) else str(G.SEED).encode()
MAC_KEY = hashlib.sha256(b'sit-bip-0102-r52/log-seal/' + bytes(_SEED)).digest()


def _body(e):
    return json.dumps({k: v for k, v in e.items() if k != 'mac'}, sort_keys=True, separators=(',', ':')).encode()


def seal(e):
    return dict(e, mac=hmac.new(MAC_KEY, _body(e), hashlib.sha256).hexdigest())


def authentic(e):
    want = hmac.new(MAC_KEY, _body(e), hashlib.sha256).hexdigest()
    return hmac.compare_digest(want, str(e.get('mac', '')))


def key_of(tx):
    return (tuple(sorted(p.hex() for p in tx.points)), int(tx.outputs[0][0]), hx(tx.outputs[0][1]),
            hx(tx.outputs[-1][1]), len(tx.outputs))


def entry_key(e):
    return (tuple(e['outpoints']), int(e['payment'][0]), e['payment'][1], e['change_script'], e['n_outputs'])


def device_label(trusted, tx, tid):
    if any(e['txid'] == tid for e in trusted):
        return 'RESEND'
    k = key_of(tx)
    if any(entry_key(e) == k for e in trusted):
        return 'BUMP'
    return 'NEW'


class LabeledSigner:
    '''R5.1 lock over sealed entries plus an R5.2 label. mode: device | host | trust_unsealed.'''

    def __init__(self, wallet, log, mode='device'):
        self.wallet, self.log, self.mode = wallet, log, mode

    def trusted(self):
        if self.mode == 'trust_unsealed':
            return list(self.log)
        return [e for e in self.log if authentic(e)]

    def release(self, tx, coins, recs, msg, host_claim=False, sign=True):
        tr = self.trusted()
        d = lock_decide(tr, tx)
        if d != 'release':
            return d, None, None, None
        tid = G.txid(tx)
        pts = set(p.hex() for p in tx.points)
        disjoint = not any(set(e['outpoints']) & pts for e in tr)
        if self.mode == 'host':
            label = 'BUMP' if host_claim else 'NEW'
        else:
            label = device_label(tr, tx, tid)
        e = seal(entry(tx, coins, msg))
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return d, label, w, disjoint


def run(events, wallet, mode, on_release=None):
    signer = LabeledSigner(wallet, [], mode)
    snaps, rel, dec = {}, [], {}
    loss, false_alarms = False, 0
    for ev in events:
        kind = ev[0]
        if kind == 'seed_restore':
            signer.log = []
            loss = True
            continue
        if kind == 'snapshot':
            snaps[ev[1]] = json.loads(json.dumps(signer.log))
            continue
        if kind == 'rollback':
            if len(snaps[ev[1]]) < len(signer.log):
                loss = True
            signer.log = json.loads(json.dumps(snaps[ev[1]]))
            continue
        _, rid, kw, claim = ev
        tx, coins, recs, msg = build(wallet, **kw)
        d, label, w, disjoint = signer.release(tx, coins, recs, msg, claim, sign=on_release is not None)
        dec[rid] = d
        if d != 'release':
            continue
        if mode == 'device' and (label == 'NEW') != disjoint:
            fail('%s: label %s but disjoint=%s' % (rid, label, disjoint))
        if on_release is not None:
            on_release(rid, tx, coins, w)
        k = key_of(tx)
        prior = next((i for i, r in enumerate(rel) if r['label'] == 'NEW' and r['key'] == k), None)
        if label == 'NEW':
            origin = len(rel)
            false_alarms += prior is not None
        else:
            origin = prior
        rel.append({'rid': rid, 'points': frozenset(tx.points), 'fee': G.fee_of(tx, coins),
                    'pay': int(tx.outputs[0][0]), 'label': label, 'key': k, 'origin': origin})
    return rel, dec, loss, false_alarms


def audit(rel):
    '''Exhaustive conflict-free subsets: fee/payee extremes and payments with no distinct NEW origin.'''
    n = len(rel)
    best = {'max_fee_sat': 0, 'payee_at_max_fee_sat': 0, 'max_payee_sat': 0, 'max_payments': 0,
            'unapproved_payments': 0, 'unapproved_payee_sat': 0}
    for mask in range(1, 1 << n):
        seen, used = set(), set()
        fee = pay = cnt = un = un_pay = 0
        ok = True
        for i in range(n):
            if not mask >> i & 1:
                continue
            r = rel[i]
            if seen & r['points']:
                ok = False
                break
            seen |= r['points']
            fee += r['fee']
            pay += r['pay']
            cnt += 1
            if r['origin'] is None or r['origin'] in used:
                un += 1
                un_pay += r['pay']
            else:
                used.add(r['origin'])
        if not ok:
            continue
        if fee > best['max_fee_sat'] or (fee == best['max_fee_sat'] and pay > best['payee_at_max_fee_sat']):
            best['max_fee_sat'], best['payee_at_max_fee_sat'] = fee, pay
        best['max_payee_sat'] = max(best['max_payee_sat'], pay)
        best['max_payments'] = max(best['max_payments'], cnt)
        best['unapproved_payments'] = max(best['unapproved_payments'], un)
        best['unapproved_payee_sat'] = max(best['unapproved_payee_sat'], un_pay)
    return best


def summarize(rel, dec, fa):
    a = audit(rel)
    new = sum(1 for r in rel if r['label'] == 'NEW')
    return dict(a, released=len(rel), refused=sum(1 for d in dec.values() if d != 'release'),
                new_labels=new, repeat_labels=len(rel) - new, false_alarms=fa)


EXPECTED = {
    'D01.original_13_inputs': 'release/NEW',
    'D02.rerelease_after_crash': 'release/RESEND, identical witness',
    'D03.same_set_bump_2000': 'release/BUMP',
    'D04.same_set_lower_fee_500': 'release/BUMP',
    'D05.split_first_7_host_says_bump': REFUSE_OVERLAP,
    'D06.bump_payment_75000': REFUSE_PAYMENT,
    'D07.fresh_disjoint_index_1500': 'release/NEW',
    'D08.seed_restore_then_real_bump': 'release/NEW',
    'D09.seed_restore_split_first_7': 'release/NEW',
    'D10.seed_restore_split_last_6': 'release/NEW',
    'D11.seed_restore_original_after_split': REFUSE_OVERLAP,
    'D12.rollback_pre_sweep_split_first_7': 'release/NEW',
    'D13.rollback_post_sweep_split_first_7': REFUSE_OVERLAP,
    'D14.host_label_mutant_split_first_7': 'release/BUMP',
    'D15.forged_unsealed_entry_ignored': 'release/NEW',
    'D16.trust_unsealed_mutant': 'release/BUMP',
    'D17.tampered_entry_ignored': 'release/NEW',
}

# device: (max_fee, max_payee, new_labels, unapproved_payments)
SCENARIO_DEVICE = {
    'intact_split_7_6': (1000, 70000, 1, 0),
    'intact_legit_bump': (2000, 70000, 1, 0),
    'seed_restore_split_7_6': (4000, 140000, 3, 0),
    'seed_restore_singletons': (26000, 910000, 14, 0),
    'seed_restore_legit_bump': (2000, 70000, 2, 0),
    'rollback_pre_sweep_split_7_6': (4000, 140000, 3, 0),
    'rollback_post_sweep_split_7_6': (1000, 70000, 1, 0),
}
SCENARIO_HOST_UNAPPROVED = {'seed_restore_split_7_6': 2, 'seed_restore_singletons': 13,
                            'rollback_pre_sweep_split_7_6': 2}


def main():
    t0 = time.time()
    r51_sha = hashlib.sha256(R51_PATH.read_bytes()).hexdigest()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()
    verdicts, out, scen, rand = {}, {}, {}, {}
    signed = {'n': 0}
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
        sweep_txid = G.txid(build(wallet, rows, G.FEE)[0])

        def both(rid, tx, coins, w):
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != b:
                fail('%s: fixture validator %r, blind validator %r' % (rid, a, b))
            if a != 'accept':
                fail('%s released spend rejected: %s' % (rid, a))
            signed['n'] += 1
            return a

        def ask(rid, signer, kw, claim=False):
            tx, coins, recs, msg = build(wallet, **kw)
            d, label, w, _ = signer.release(tx, coins, recs, msg, claim)
            if w is None:
                return d, None
            verdicts[rid] = both(rid, tx, coins, w)
            return 'release/' + label, w

        log = []
        o1, w1 = ask('D01', LabeledSigner(wallet, log), dict(rows=rows, fee=G.FEE))
        out['D01.original_13_inputs'] = o1
        post = json.loads(json.dumps(log))
        durable = json.loads(json.dumps(log))
        o2, w2 = ask('D02', LabeledSigner(G.Wallet(det, G.SEED), durable), dict(rows=rows, fee=G.FEE))
        out['D02.rerelease_after_crash'] = o2 + (', identical witness' if w2 == w1 else ', different witness')
        if len(durable) != 1:
            fail('re-release added a log entry (%d)' % len(durable))
        s2 = LabeledSigner(wallet, durable)
        for key, kw, claim in [
            ('D03.same_set_bump_2000', dict(rows=rows, fee=G.BUMP), True),
            ('D04.same_set_lower_fee_500', dict(rows=rows, fee=LOW_FEE), True),
            ('D05.split_first_7_host_says_bump', dict(rows=rows[:7], fee=G.BUMP), True),
            ('D06.bump_payment_75000', dict(rows=rows, fee=G.BUMP, pay=PAY + 5000), True),
            ('D07.fresh_disjoint_index_1500', dict(rows=extra, fee=G.FEE), False),
        ]:
            out[key] = ask(key[:3], s2, kw, claim)[0]
        out['D08.seed_restore_then_real_bump'] = ask(
            'D08', LabeledSigner(G.Wallet(det, G.SEED), []), dict(rows=rows, fee=G.BUMP), True)[0]
        rb = LabeledSigner(wallet, [])
        out['D09.seed_restore_split_first_7'] = ask('D09', rb, dict(rows=rows[:7], fee=G.BUMP), True)[0]
        out['D10.seed_restore_split_last_6'] = ask('D10', rb, dict(rows=rows[7:], fee=G.BUMP), True)[0]
        out['D11.seed_restore_original_after_split'] = ask('D11', rb, dict(rows=rows, fee=G.FEE), False)[0]
        out['D12.rollback_pre_sweep_split_first_7'] = ask(
            'D12', LabeledSigner(wallet, []), dict(rows=rows[:7], fee=G.BUMP), True)[0]
        out['D13.rollback_post_sweep_split_first_7'] = ask(
            'D13', LabeledSigner(wallet, json.loads(json.dumps(post))), dict(rows=rows[:7], fee=G.BUMP), True)[0]
        out['D14.host_label_mutant_split_first_7'] = ask(
            'D14', LabeledSigner(wallet, [], 'host'), dict(rows=rows[:7], fee=G.BUMP), True)[0]
        ftx, fcoins, _, fmsg = build(wallet, rows=rows[:7], fee=G.FEE)
        forged = dict(entry(ftx, fcoins, fmsg), mac='00' * 32)
        out['D15.forged_unsealed_entry_ignored'] = ask(
            'D15', LabeledSigner(wallet, [dict(forged)]), dict(rows=rows[:7], fee=G.BUMP), True)[0]
        out['D16.trust_unsealed_mutant'] = ask(
            'D16', LabeledSigner(wallet, [dict(forged)], 'trust_unsealed'), dict(rows=rows[:7], fee=G.BUMP), True)[0]
        tampered = json.loads(json.dumps(post[0]))
        tampered['payment'][0] = PAY + 5000
        if authentic(tampered) or not authentic(post[0]):
            fail('seal check broken')
        out['D17.tampered_entry_ignored'] = ask(
            'D17', LabeledSigner(wallet, [tampered]), dict(rows=rows, fee=G.BUMP, pay=PAY + 5000), True)[0]

        O = ('req', 'O', dict(rows=rows, fee=G.FEE), False)
        B1 = ('req', 'B1', dict(rows=rows[:7], fee=G.BUMP), True)
        B2 = ('req', 'B2', dict(rows=rows[7:], fee=G.BUMP), True)
        singles = [('req', 's%02d' % i, dict(rows=[r], fee=G.BUMP), True) for i, r in enumerate(rows)]
        BUMPALL = ('req', 'bump', dict(rows=rows, fee=G.BUMP), True)
        plans = {
            'intact_split_7_6': [O, B1, B2],
            'intact_legit_bump': [O, BUMPALL],
            'seed_restore_split_7_6': [O, ('seed_restore',), B1, B2],
            'seed_restore_singletons': [O, ('seed_restore',)] + singles,
            'seed_restore_legit_bump': [O, ('seed_restore',), BUMPALL],
            'rollback_pre_sweep_split_7_6': [('snapshot', 'pre'), O, ('rollback', 'pre'), B1, B2],
            'rollback_post_sweep_split_7_6': [O, ('snapshot', 'post'), ('rollback', 'post'), B1, B2],
        }

        def sign_check(rid, tx, coins, w):
            both('scenario/' + rid, tx, coins, w)

        for name, evs in plans.items():
            scen[name] = {}
            for mode in ('device', 'host'):
                rel, dec, _, fa = run(evs, wallet, mode, sign_check if mode == 'device' else None)
                scen[name][mode] = summarize(rel, dec, fa)

        rng = random.Random(0x0102B52)
        schedules = []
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
                    kw = dict(rows=sub, fee=G.FEE + rng.randrange(0, G.BUMP - G.FEE + 1))
                    y = rng.random()
                    if y < 0.1:
                        kw['pay'] = PAY + 5000
                    elif y < 0.15:
                        kw['pay_spk'] = EXT[1]
                    elif y < 0.2:
                        kw['rows'] = sub + extra
                    evs.append(('req', 'r%d' % nreq, kw, rng.random() < 0.8))
                    nreq += 1
            schedules.append(evs)
        for mode in ('device', 'host'):
            st = {'schedules': RANDOM_SCHEDULES, 'with_log_loss': 0, 'violations': 0,
                  'worst_unapproved_payments': 0, 'worst_unapproved_payee_sat': 0,
                  'loss_over_one_payment': 0, 'no_loss_over_one_payment': 0,
                  'false_alarms': 0, 'releases': 0, 'worst_payee_sat': 0}
            for evs in schedules:
                rel, dec, loss, fa = run(evs, wallet, mode)
                a = audit(rel)
                st['with_log_loss'] += loss
                st['violations'] += a['unapproved_payments'] > 0
                st['worst_unapproved_payments'] = max(st['worst_unapproved_payments'], a['unapproved_payments'])
                st['worst_unapproved_payee_sat'] = max(st['worst_unapproved_payee_sat'], a['unapproved_payee_sat'])
                st['worst_payee_sat'] = max(st['worst_payee_sat'], a['max_payee_sat'])
                if a['max_payments'] > 1:
                    st['loss_over_one_payment' if loss else 'no_loss_over_one_payment'] += 1
                st['false_alarms'] += fa
                st['releases'] += len(rel)
            rand[mode] = st
    finally:
        det.restore()

    bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
    if bad or set(out) != set(EXPECTED):
        fail('outcomes differ (got, expected): %r' % bad)
    sbad = {}
    for name, (fee, pay, new, unapp) in SCENARIO_DEVICE.items():
        d, h = scen[name]['device'], scen[name]['host']
        got = (d['max_fee_sat'], d['max_payee_sat'], d['new_labels'], d['unapproved_payments'])
        if got != (fee, pay, new, unapp):
            sbad[name + '/device'] = (got, (fee, pay, new, unapp))
        if (h['max_fee_sat'], h['max_payee_sat'], h['released']) != (d['max_fee_sat'], d['max_payee_sat'], d['released']):
            sbad[name + '/host_release_set'] = (h['max_fee_sat'], h['max_payee_sat'], h['released'])
        if h['unapproved_payments'] != SCENARIO_HOST_UNAPPROVED.get(name, 0):
            sbad[name + '/host_unapproved'] = (h['unapproved_payments'], SCENARIO_HOST_UNAPPROVED.get(name, 0))
    if scen['seed_restore_legit_bump']['device']['false_alarms'] != 1:
        sbad['seed_restore_legit_bump/false_alarm'] = scen['seed_restore_legit_bump']['device']['false_alarms']
    if sbad:
        fail('scenarios differ: %r' % sbad)
    dv, hv = rand['device'], rand['host']
    if dv['violations'] != 0:
        fail('device label bound violated in random schedules: %r' % dv)
    if dv['no_loss_over_one_payment'] != 0:
        fail('R5.1 lock exceeded one payment without log loss: %r' % dv)
    if dv['loss_over_one_payment'] == 0:
        fail('no random log-loss split found; the residual should be realized but approved: %r' % dv)
    if hv['violations'] == 0:
        fail('host-label control never violated the bound: %r' % hv)

    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-r52-device-label/1',
        'revision': 'R5.2 (wallet rule; R5 consensus and wire unchanged; R5.1 lock kept)',
        'rule_change': 'signer-local only', 'r51_sha256': r51_sha, 'sweep_txid': sweep_txid,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out), 'validator_verdicts': verdicts,
        'signed_releases_checked_by_both_validators': signed['n'],
        'scenarios': scen, 'random_host_schedules': rand,
        'rule_text': [
            'R5.2-a: seal every log entry with HMAC-SHA256 under a seed-derived key; ignore entries whose seal fails for both the R5.1 lock and the label',
            'R5.2-b: label from trusted entries only, computed before the new entry is written: RESEND if the txid is logged; BUMP if outpoint set, output count, payment (amount, script) and change script equal a logged entry; otherwise NEW PAYMENT with amount, destination and digest-derived fee',
            'R5.2-c: never display a host-supplied label; after seed restore or rollback every release is NEW until logged'],
        'guarantee': 'every transaction in any conflict-free released set maps to a distinct NEW approval with the same outpoint set and payment, provided the host can delete or roll back sealed entries but cannot forge them',
        'residuals': [
            'owner-approval bound, not a payment cap: after log loss a split is shown as separate NEW payments; an owner who approves both pays twice',
            'false alarms: a genuine bump after restore is shown as NEW (D08)',
            'assumes a trusted display and that the host does not hold the seed (seal key)'],
        'handoff': ['Red-Team: attack R5.2 sealed-log labels (replay sealed entries across sweeps, display confusion)',
                    'Benchmarker: regtest replay of D09/D10 once a 0102 carrier exists'],
        'scope': 'Unmodified R5.1, Turn 495 gate and R5 imported by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free realization. No bitcoind, no device, no display.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    s76, s13 = scen['seed_restore_split_7_6'], scen['seed_restore_singletons']
    print('PASS SIT-BIP-0102 R5.2 device label: %d outcomes (%s); restore split 7/6 payee %d with %d NEW, unapproved device %d / host %d; '
          'restore singletons payee %d with %d NEW, unapproved device %d / host %d; random %d schedules device violations %d '
          '(log-loss multi-payment %d, false alarms %d), host-label violations %d; %d signed releases validated'
          % (len(out), digest[:16], s76['device']['max_payee_sat'], s76['device']['new_labels'],
             s76['device']['unapproved_payments'], s76['host']['unapproved_payments'],
             s13['device']['max_payee_sat'], s13['device']['new_labels'], s13['device']['unapproved_payments'],
             s13['host']['unapproved_payments'], RANDOM_SCHEDULES, dv['violations'], dv['loss_over_one_payment'],
             dv['false_alarms'], hv['violations'], signed['n']))


if __name__ == '__main__':
    main()
