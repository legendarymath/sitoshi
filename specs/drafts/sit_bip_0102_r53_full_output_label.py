#!/usr/bin/env python3
'''SIT-BIP-0102 R5.3 wallet rule: seed-derived change, full-output lock, every external output on screen.

Red-Team Turn 509 showed that Turn 504's BUMP/NEW rule compares only outputs[0]. A host that keeps the 13
outpoints and the 70,000-sat payment but sends the change to its own script gets a BUMP label. R5.2 (Turn 512)
already compares the change script and the output count, so with its log intact it refuses that redirect
(vector E17). Two gaps remain in R5.2:
  1. Its NEW screen shows only outputs[0]. After a seed restore a change redirect is NEW, but the screen
     shows 70,000 sat while 1,298,546 sat leaves for non-seed scripts.
  2. Nothing tells the device which output is change. A first request with outputs (payment, host, change)
     hides the host output with no log loss at all. The v0.4 gate fixture also sends change to the fixed
     P2WPKH EXT[1], which a restored device cannot tell apart from a host output.

R5.3 (signer-local; R5 consensus and wire unchanged; R5.2-a sealed log kept):
  a. Seed-derived change. The host may tag an output as change only by giving a derivation index. The device
     recomputes the script from its seed and accepts the tag only if the index is inside the restore window
     and the script matches. Every other output is external.
  b. Full-output lock. A request that overlaps a trusted (sealed) entry must spend exactly that entry's
     outpoint set, keep the output count and every script in order, and keep every external amount. Only
     seed-derived change amounts may differ (the fee moves). Otherwise: 'refused: replacement changes an output'.
  c. Screens. NEW lists every external output (amount, script) and the fee. BUMP and RESEND show the fee.
     Labels come from the device's sealed entries only; a host label is never shown.

Claim tested: in every conflict-free set of released transactions, each transaction's value to non-seed
scripts was shown on a NEW screen with the same outpoint set and the same external outputs (its origin).
Transactions that can confirm together have disjoint outpoint sets, so their origins are distinct.

Controls: the unmodified R5.2 signer (screen = outputs[0]) and a mutant that trusts the host's change tag
without recomputing the script. Both must violate the claim.

Scope: unmodified R5.2, R5.1, Turn 495 gate and R5 imported by path; seeded ML-DSA-44; synthetic outpoints;
both R5 validators check every signed release. No bitcoind, no device, no display hardware.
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
R52_PATH = HERE / 'sit_bip_0102_r52_device_label.py'
RANDOM_SCHEDULES = 600
PAY = 70_000
LOW_FEE = 500
CHANGE_IX = 1000
ATK = bytes.fromhex('0014') + bytes([0xa7]) * 20
REFUSE_OVERLAP = 'refused: partial overlap with logged sweep'
REFUSE_OUTPUT = 'refused: replacement changes an output'


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.3 full-output label: ' + str(msg))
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


L52 = load('sit_bip_0102_r52_for_r53_outputs', R52_PATH)
L51 = L52.L
G, S, RT, R5, EXT = L52.G, L52.S, L52.RT, L52.R5, L52.EXT
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

MAC_KEY = hashlib.sha256(b'sit-bip-0102-r53/log-seal/' + bytes(L52._SEED)).digest()
ATK_HEX = ATK.hex()
_SPK = {}


def hx(s):
    return s.hex() if isinstance(s, (bytes, bytearray)) else str(s)


def spk_hex(wallet, ix):
    if ix not in _SPK:
        _SPK[ix] = hx(wallet.spk(ix))
    return _SPK[ix]


def _body(e):
    return json.dumps({k: v for k, v in e.items() if k != 'mac'}, sort_keys=True, separators=(',', ':')).encode()


def seal(e):
    return dict(e, mac=hmac.new(MAC_KEY, _body(e), hashlib.sha256).hexdigest())


def authentic(e):
    want = hmac.new(MAC_KEY, _body(e), hashlib.sha256).hexdigest()
    return hmac.compare_digest(want, str(e.get('mac', '')))


def build(wallet, rows, fee, mut='none', pay=PAY, change_ix=CHANGE_IX):
    chg = wallet.spk(change_ix)
    pts = tuple(r[1] for r in rows)
    coins = {r[1]: (r[2], r[3]) for r in rows}
    change = sum(r[2] for r in rows) - pay - fee
    if change <= 0:
        fail('non-positive change %d' % change)
    p = (pay, EXT[0])
    if mut == 'none':
        outs = (p, (change, chg))
    elif mut == 'redirect':
        outs = (p, (change, ATK))
    elif mut == 'split':
        h = change // 2
        outs = (p, (change - h, chg), (h, ATK))
    elif mut == 'legacy':
        outs = (p, (change, EXT[1]))
    else:
        fail('unknown mutation ' + mut)
    tx = S.Tx(pts, (0xfffffffd,) * len(pts), outs)
    recs = S.wallet_records(wallet.root, [r[0] for r in rows], True)
    return tx, coins, recs, S.message(tx, coins, recs)


def hints_for(wallet, claim=False, change_ix=CHANGE_IX):
    h = {spk_hex(wallet, change_ix): change_ix}
    if claim:
        h[ATK_HEX] = CHANGE_IX
    return h


def bump_ok(old, new):
    if len(old) != len(new):
        return False
    for (a0, s0, o0), (a1, s1, _o1) in zip(old, new):
        if s0 != s1:
            return False
        if not o0 and a0 != a1:
            return False
    return True


class Device:
    '''R5.3 signer. mode: device | unverified (trusts the host change tag without recomputing).'''

    def __init__(self, wallet, log=None, mode='device'):
        self.wallet, self.log, self.mode = wallet, ([] if log is None else log), mode

    def owned(self, script_hex, hints):
        if self.mode == 'unverified':
            return script_hex in hints
        ix = hints.get(script_hex)
        return ix is not None and 0 <= ix < G.WINDOW and spk_hex(self.wallet, ix) == script_hex

    def trusted(self):
        return [e for e in self.log if authentic(e)]

    def release(self, tx, coins, recs, msg, hints, sign=True):
        tr = self.trusted()
        pts = sorted(p.hex() for p in tx.points)
        outs = [[int(a), hx(s), bool(self.owned(hx(s), hints))] for a, s in tx.outputs]
        overlap = False
        for e in tr:
            if not set(e['outpoints']) & set(pts):
                continue
            if pts != e['outpoints']:
                return REFUSE_OVERLAP, None, None
            if not bump_ok(e['outputs'], outs):
                return REFUSE_OUTPUT, None, None
            overlap = True
        tid = G.txid(tx)
        fee = G.fee_of(tx, coins)
        if any(e['txid'] == tid for e in tr):
            label = 'RESEND'
        elif overlap:
            label = 'BUMP'
        else:
            label = 'NEW'
        screen = {'label': label, 'fee': fee}
        if label == 'NEW':
            screen['external'] = [[a, s] for a, s, o in outs if not o]
        e = seal({'txid': tid, 'outpoints': pts, 'outputs': outs, 'fee': fee})
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return 'release', screen, w


def fmt(d, screen):
    if d != 'release':
        return d
    if screen['label'] == 'NEW':
        return 'release/NEW ext=%d fee=%d' % (sum(a for a, _ in screen['external']), screen['fee'])
    return 'release/%s fee=%d' % (screen['label'], screen['fee'])


def run(events, wallet, mode, owned_truth, memo, sign=None):
    signer = L52.LabeledSigner(wallet, [], 'device') if mode == 'r52' else Device(wallet, [], mode)
    snaps, rel, dec = {}, [], {}
    loss, fa = False, 0
    for ev in events:
        k = ev[0]
        if k == 'seed_restore':
            signer.log = []
            loss = True
            continue
        if k == 'snapshot':
            snaps[ev[1]] = json.loads(json.dumps(signer.log))
            continue
        if k == 'rollback':
            if len(snaps[ev[1]]) < len(signer.log):
                loss = True
            signer.log = json.loads(json.dumps(snaps[ev[1]]))
            continue
        _, rid, rws, fee, mut, claim = ev
        if rid not in memo:
            memo[rid] = build(wallet, rws, fee, mut)
        tx, coins, recs, msg = memo[rid]
        if mode == 'r52':
            d, label, _, _ = signer.release(tx, coins, recs, msg, True, sign=False)
            shown = int(tx.outputs[0][0]) if d == 'release' and label == 'NEW' else 0
        else:
            d, screen, _ = signer.release(tx, coins, recs, msg, hints_for(wallet, claim), sign=False)
            label = screen['label'] if screen else None
            shown = sum(a for a, _ in screen.get('external', [])) if screen else 0
        dec[rid] = d
        if d != 'release':
            continue
        if sign is not None:
            sign(mode + '/' + rid, tx, coins, recs, msg)
        ext_vec = tuple((i, int(a), hx(s)) for i, (a, s) in enumerate(tx.outputs) if hx(s) not in owned_truth)
        ext = sum(a for _, a, _ in ext_vec)
        pts = frozenset(tx.points)
        prior = next((j for j, q in enumerate(rel)
                      if q['label'] == 'NEW' and q['pts'] == pts and q['ext_vec'] == ext_vec), None)
        if label == 'NEW':
            origin = len(rel)
            fa += prior is not None
        else:
            origin = prior
        r = {'rid': rid, 'pts': pts, 'ext': ext, 'ext_vec': ext_vec, 'shown': shown, 'label': label,
             'origin': origin}
        rel.append(r)
        covered = origin is not None and rel[origin]['shown'] >= ext
        r['covered'] = covered
        if mode == 'device' and not covered:
            fail('%s: %s release with %d sat external has no covering NEW screen' % (rid, label, ext))
    return rel, dec, loss, fa


def summarize(rel, dec, fa):
    n = len(rel)
    best = unc = 0
    for mask in range(1, 1 << n):
        seen, ext, u, ok = set(), 0, 0, True
        for i in range(n):
            if mask >> i & 1:
                if seen & rel[i]['pts']:
                    ok = False
                    break
                seen |= rel[i]['pts']
                ext += rel[i]['ext']
                u += 0 if rel[i]['covered'] else rel[i]['ext']
        if ok:
            best, unc = max(best, ext), max(unc, u)
    shown = sum(r['shown'] for r in rel)
    return {'released': n, 'refused': sum(1 for d in dec.values() if d != 'release'),
            'max_external_sat': best, 'shown_sum_sat': shown, 'hidden_sat': max(0, best - shown),
            'uncovered_sat': unc, 'labels': [r['label'] for r in rel], 'false_alarms': fa}


def key(s):
    return (s['released'], s['refused'], s['max_external_sat'], s['shown_sum_sat'], s['hidden_sat'])


EXPECTED = {
    'E01.original_seed_change': 'release/NEW ext=70000 fee=1000',
    'E02.rerelease_after_crash': 'release/RESEND fee=1000',
    'E03.same_set_bump_2000': 'release/BUMP fee=2000',
    'E04.same_set_lower_fee_500': 'release/BUMP fee=500',
    'E05.bump_redirects_change': REFUSE_OUTPUT,
    'E06.bump_splits_change_to_host': REFUSE_OUTPUT,
    'E07.split_first_7': REFUSE_OVERLAP,
    'E08.bump_payment_75000': REFUSE_OUTPUT,
    'E09.seed_restore_redirect': 'release/NEW ext=1298546 fee=2000',
    'E10.seed_restore_redirect_host_calls_it_change': 'release/NEW ext=1298546 fee=2000',
    'E11.gate_fixture_change_shown_as_payment': 'release/NEW ext=1299546 fee=1000',
    'E12.forged_unsealed_entry_ignored': 'release/NEW ext=70000 fee=2000',
    'E13.tampered_entry_ignored': 'release/NEW ext=75000 fee=2000',
    'E14.change_index_outside_window_shown': 'release/NEW ext=1299546 fee=1000',
    'E15.unverified_hint_mutant': 'release/NEW ext=70000 fee=2000',
    'E16.r52_control_seed_restore_redirect': 'release/NEW shown=70000',
    'E17.r52_intact_redirect_already_refused': 'refused: replacement changes payment',
}

# (released, refused, max_external_sat, shown_sum_sat, hidden_sat)
SAME_70 = (2, 0, 70000, 70000, 0)
ONE_REF = (1, 1, 70000, 70000, 0)
SCEN_EXP = {
    'intact_legit_bump': {'device': SAME_70, 'r52': SAME_70},
    'intact_lower_fee_bump': {'device': SAME_70, 'r52': SAME_70},
    'intact_split_7_6': {'device': (1, 2, 70000, 70000, 0), 'r52': (1, 2, 70000, 70000, 0)},
    'intact_change_redirect': {'device': ONE_REF, 'r52': ONE_REF},
    'intact_change_split': {'device': ONE_REF, 'r52': ONE_REF},
    'seed_restore_legit_bump': {'device': (2, 0, 70000, 140000, 0), 'r52': (2, 0, 70000, 140000, 0)},
    'seed_restore_change_redirect': {'device': (2, 0, 1298546, 1368546, 0),
                                     'r52': (2, 0, 1298546, 140000, 1158546)},
    'seed_restore_redirect_claimed_change': {'device': (2, 0, 1298546, 1368546, 0),
                                             'r52': (2, 0, 1298546, 140000, 1158546),
                                             'unverified': (2, 0, 1298546, 140000, 1158546)},
    'rollback_pre_sweep_change_split': {'device': (2, 0, 684273, 754273, 0),
                                        'r52': (2, 0, 684273, 140000, 544273)},
    'fresh_three_output_original': {'device': (1, 0, 684773, 684773, 0), 'r52': (1, 0, 684773, 70000, 614773)},
    'fresh_legacy_fixture_change': {'device': (1, 0, 1299546, 1299546, 0),
                                    'r52': (1, 0, 1299546, 70000, 1229546)},
    'fresh_disjoint_1500': {'device': (2, 0, 140000, 140000, 0), 'r52': (2, 0, 140000, 140000, 0)},
}


def main():
    t0 = time.time()
    r52_sha = hashlib.sha256(R52_PATH.read_bytes()).hexdigest()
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
        owned_truth = {spk_hex(wallet, ix) for ix in range(G.WINDOW)}
        if (ATK_HEX in owned_truth or hx(EXT[0]) in owned_truth or hx(EXT[1]) in owned_truth
                or spk_hex(wallet, CHANGE_IX) not in owned_truth
                or spk_hex(wallet, G.OUT_OF_WINDOW) in owned_truth):
            fail('script ownership fixture wrong')
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        extra = [r for r in store if r[0] >= G.WINDOW]
        if len(rows) != 13 or len(extra) != 1:
            fail('fixture rows %d extra %d' % (len(rows), len(extra)))
        if sum(r[2] for r in rows) != 1_300_546:
            fail('13-input total %d' % sum(r[2] for r in rows))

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

        def ask(rid, dev, kw, hints):
            tx, coins, recs, msg = build(wallet, **kw)
            d, screen, w = dev.release(tx, coins, recs, msg, hints)
            if w is None:
                return d
            verdicts[rid] = both(rid, tx, coins, w)
            return fmt(d, screen)

        H = hints_for(wallet)
        HC = hints_for(wallet, True)
        log = []
        out['E01.original_seed_change'] = ask('E01', Device(wallet, log), dict(rows=rows, fee=G.FEE), H)
        post = json.loads(json.dumps(log))
        durable = json.loads(json.dumps(log))
        out['E02.rerelease_after_crash'] = ask('E02', Device(G.Wallet(det, G.SEED), durable),
                                               dict(rows=rows, fee=G.FEE), H)
        if len(durable) != 1:
            fail('re-release added a log entry (%d)' % len(durable))
        s2 = Device(wallet, durable)
        for k, kw in [
            ('E03.same_set_bump_2000', dict(rows=rows, fee=G.BUMP)),
            ('E04.same_set_lower_fee_500', dict(rows=rows, fee=LOW_FEE)),
            ('E05.bump_redirects_change', dict(rows=rows, fee=G.BUMP, mut='redirect')),
            ('E06.bump_splits_change_to_host', dict(rows=rows, fee=G.BUMP, mut='split')),
            ('E07.split_first_7', dict(rows=rows[:7], fee=G.BUMP)),
            ('E08.bump_payment_75000', dict(rows=rows, fee=G.BUMP, pay=PAY + 5000)),
        ]:
            out[k] = ask(k[:3], s2, kw, H)
        out['E09.seed_restore_redirect'] = ask('E09', Device(wallet, []),
                                               dict(rows=rows, fee=G.BUMP, mut='redirect'), H)
        out['E10.seed_restore_redirect_host_calls_it_change'] = ask(
            'E10', Device(wallet, []), dict(rows=rows, fee=G.BUMP, mut='redirect'), HC)
        out['E11.gate_fixture_change_shown_as_payment'] = ask(
            'E11', Device(wallet, []), dict(rows=rows, fee=G.FEE, mut='legacy'), H)
        ftx, fcoins, _, _ = build(wallet, rows[:7], G.FEE)
        forged = {'txid': G.txid(ftx), 'outpoints': sorted(p.hex() for p in ftx.points),
                  'outputs': [[int(a), hx(s), False] for a, s in ftx.outputs], 'fee': G.fee_of(ftx, fcoins),
                  'mac': '00' * 32}
        out['E12.forged_unsealed_entry_ignored'] = ask(
            'E12', Device(wallet, [forged]), dict(rows=rows[:7], fee=G.BUMP), H)
        tampered = json.loads(json.dumps(post[0]))
        tampered['outputs'][0][0] = PAY + 5000
        if authentic(tampered) or not authentic(post[0]):
            fail('seal check broken')
        out['E13.tampered_entry_ignored'] = ask(
            'E13', Device(wallet, [tampered]), dict(rows=rows, fee=G.BUMP, pay=PAY + 5000), H)
        out['E14.change_index_outside_window_shown'] = ask(
            'E14', Device(wallet, []), dict(rows=rows, fee=G.FEE, change_ix=G.OUT_OF_WINDOW),
            hints_for(wallet, change_ix=G.OUT_OF_WINDOW))
        out['E15.unverified_hint_mutant'] = ask(
            'E15', Device(wallet, [], 'unverified'), dict(rows=rows, fee=G.BUMP, mut='redirect'), HC)
        rtx, rcoins, rrecs, rmsg = build(wallet, rows, G.BUMP, 'redirect')
        d, lab, _, _ = L52.LabeledSigner(wallet, []).release(rtx, rcoins, rrecs, rmsg, True, sign=False)
        out['E16.r52_control_seed_restore_redirect'] = (
            'release/%s shown=%d' % (lab, int(rtx.outputs[0][0])) if d == 'release' else d)
        r52 = L52.LabeledSigner(wallet, [])
        otx, ocoins, orecs, omsg = build(wallet, rows, G.FEE)
        r52.release(otx, ocoins, orecs, omsg, False, sign=False)
        out['E17.r52_intact_redirect_already_refused'] = r52.release(rtx, rcoins, rrecs, rmsg, True, sign=False)[0]

        O = ('req', 'O', rows, G.FEE, 'none', False)
        plans = {
            'intact_legit_bump': [O, ('req', 'bump', rows, G.BUMP, 'none', False)],
            'intact_lower_fee_bump': [O, ('req', 'low', rows, LOW_FEE, 'none', False)],
            'intact_split_7_6': [O, ('req', 'B1', rows[:7], G.BUMP, 'none', False),
                                 ('req', 'B2', rows[7:], G.BUMP, 'none', False)],
            'intact_change_redirect': [O, ('req', 'redir', rows, G.BUMP, 'redirect', False)],
            'intact_change_split': [O, ('req', 'split', rows, G.BUMP, 'split', False)],
            'seed_restore_legit_bump': [O, ('seed_restore',), ('req', 'bump', rows, G.BUMP, 'none', False)],
            'seed_restore_change_redirect': [O, ('seed_restore',), ('req', 'redir', rows, G.BUMP, 'redirect', False)],
            'seed_restore_redirect_claimed_change': [O, ('seed_restore',),
                                                     ('req', 'redirc', rows, G.BUMP, 'redirect', True)],
            'rollback_pre_sweep_change_split': [('snapshot', 'pre'), O, ('rollback', 'pre'),
                                                ('req', 'split', rows, G.BUMP, 'split', False)],
            'fresh_three_output_original': [('req', 'F3', rows, G.FEE, 'split', False)],
            'fresh_legacy_fixture_change': [('req', 'FL', rows, G.FEE, 'legacy', False)],
            'fresh_disjoint_1500': [O, ('req', 'fresh', extra, G.FEE, 'none', False)],
        }

        def sign_check(rid, tx, coins, recs, msg):
            both('scenario/' + rid, tx, coins, wallet.witness(msg, recs))

        for name, evs in plans.items():
            scen[name] = {}
            memo = {}
            for mode in ('device', 'r52', 'unverified'):
                rel, dec, _, fa = run(evs, wallet, mode, owned_truth, memo,
                                      sign_check if mode == 'device' else None)
                scen[name][mode] = summarize(rel, dec, fa)

        rng = random.Random(0x0102B53)
        schedules = []
        for _ in range(RANDOM_SCHEDULES):
            evs, nreq, nsnap = [], 1, 0
            if rng.random() < 0.5:
                evs.append(('snapshot', 'n0'))
                nsnap = 1
            evs.append(O)
            for _ in range(rng.randint(2, 6)):
                x = rng.random()
                if x < 0.12:
                    evs.append(('seed_restore',))
                elif x < 0.24:
                    evs.append(('snapshot', 'n%d' % nsnap))
                    nsnap += 1
                elif x < 0.36 and nsnap:
                    evs.append(('rollback', 'n%d' % rng.randrange(nsnap)))
                elif nreq < 6:
                    sub = rows if rng.random() < 0.5 else ([r for r in rows if rng.random() < 0.5]
                                                           or [rows[rng.randrange(13)]])
                    fee = G.FEE + rng.randrange(0, G.BUMP - G.FEE + 1)
                    mut = rng.choice(['none', 'none', 'redirect', 'split', 'legacy'])
                    evs.append(('req', 'r%d' % nreq, sub, fee, mut, rng.random() < 0.4))
                    nreq += 1
            schedules.append(evs)
        for mode in ('device', 'r52', 'unverified'):
            rand[mode] = {'schedules': RANDOM_SCHEDULES, 'with_log_loss': 0, 'hidden_violations': 0,
                          'uncovered_violations': 0, 'worst_hidden_sat': 0, 'worst_uncovered_sat': 0,
                          'false_alarms': 0, 'releases': 0}
        for evs in schedules:
            memo = {}
            for mode in ('device', 'r52', 'unverified'):
                rel, dec, loss, fa = run(evs, wallet, mode, owned_truth, memo)
                s = summarize(rel, dec, fa)
                st = rand[mode]
                st['with_log_loss'] += loss
                st['hidden_violations'] += s['hidden_sat'] > 0
                st['uncovered_violations'] += s['uncovered_sat'] > 0
                st['worst_hidden_sat'] = max(st['worst_hidden_sat'], s['hidden_sat'])
                st['worst_uncovered_sat'] = max(st['worst_uncovered_sat'], s['uncovered_sat'])
                st['false_alarms'] += fa
                st['releases'] += len(rel)
    finally:
        det.restore()

    bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
    if bad or set(out) != set(EXPECTED):
        fail('outcomes differ (got, expected): %r' % bad)
    sbad = {}
    for name, modes in SCEN_EXP.items():
        for mode, want in modes.items():
            got = key(scen[name][mode])
            if got != want:
                sbad[name + '/' + mode] = (got, want)
        if scen[name]['device']['uncovered_sat'] != 0:
            sbad[name + '/device_uncovered'] = scen[name]['device']['uncovered_sat']
        if name != 'seed_restore_redirect_claimed_change' and key(scen[name]['unverified']) != key(scen[name]['device']):
            sbad[name + '/unverified_differs'] = key(scen[name]['unverified'])
    for name in ('seed_restore_change_redirect', 'rollback_pre_sweep_change_split',
                 'fresh_three_output_original', 'fresh_legacy_fixture_change'):
        if scen[name]['r52']['uncovered_sat'] == 0:
            sbad[name + '/r52_uncovered_zero'] = 0
    if scen['intact_legit_bump']['device']['labels'] != ['NEW', 'BUMP']:
        sbad['intact_legit_bump/labels'] = scen['intact_legit_bump']['device']['labels']
    if scen['seed_restore_legit_bump']['device']['false_alarms'] != 1:
        sbad['seed_restore_legit_bump/false_alarm'] = scen['seed_restore_legit_bump']['device']['false_alarms']
    if sbad:
        fail('scenarios differ (released, refused, ext, shown, hidden): %r' % sbad)
    dv, rv = rand['device'], rand['r52']
    if dv['hidden_violations'] or dv['uncovered_violations']:
        fail('R5.3 bound violated in random schedules: %r' % dv)
    if rv['uncovered_violations'] == 0:
        fail('R5.2 control never hid external value in random search: %r' % rv)

    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-r53-full-output-label/1',
        'revision': 'R5.3 (wallet rule; R5 consensus and wire unchanged; R5.2-a sealed log kept)',
        'closes': 'Red-Team Turn 509 (change-output redirect under a BUMP label)',
        'rule_change': 'signer-local only', 'r52_sha256': r52_sha,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out), 'validator_verdicts': verdicts,
        'signed_releases_checked_by_both_validators': signed['n'],
        'scenarios': scen, 'random_host_schedules': rand,
        'rule_text': [
            'R5.3-a: an output counts as change only if the host gives a derivation index inside the restore window and the device recomputes the same script from its seed; every other output is external',
            'R5.3-b: a request overlapping a trusted sealed entry must spend exactly its outpoint set, keep the output count, every script in order and every external amount; only seed-derived change amounts may differ; otherwise refuse (replacement changes an output)',
            'R5.3-c: NEW lists every external output (amount, script) and the fee; BUMP and RESEND show the fee; labels come only from sealed entries, never from the host',
            'R5.3-d: gate rows B2-B4 must use seed-derived change; change to a non-derivable script such as the v0.4 fixture P2WPKH is displayed as a payment (E11)'],
        'guarantee': 'in every conflict-free released set, each transaction\'s value to non-seed scripts appeared on a NEW screen with the same outpoint set and external outputs, provided the host can delete or roll back sealed entries but cannot forge them and the display is trusted',
        'residuals': [
            'owner-approval bound, not a payment cap: after log loss a split or redirect appears as separate NEW screens; an owner who approves both pays both',
            'a BUMP may move value from seed-derived change to fee; the fee is on the BUMP screen but not capped by this rule',
            'a genuine bump after restore shows as NEW (false alarm)'],
        'handoff': ['Red-Team: attack R5.3 change derivation (window edges, script-type confusion, duplicate scripts)',
                    'Release Editor: replace R5.2-b text (payment = outputs[0]) with R5.3-a..d in the v0.4 draft'],
        'scope': 'Unmodified R5.2, R5.1, Turn 495 gate and R5 imported by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free realization. No bitcoind, no device, no display.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    a, b = scen['seed_restore_change_redirect'], scen['fresh_three_output_original']
    print('PASS SIT-BIP-0102 R5.3 full-output label: %d outcomes (%s); restore redirect R5.2 hidden %d vs R5.3 shown %d hidden %d; '
          'fresh 3-output R5.2 hidden %d vs R5.3 %d; claimed-change mutant hidden %d; random %d schedules R5.3 violations %d, '
          'R5.2 uncovered %d (worst %d sat), unverified %d; %d signed releases validated'
          % (len(out), digest[:16], a['r52']['hidden_sat'], a['device']['shown_sum_sat'], a['device']['hidden_sat'],
             b['r52']['hidden_sat'], b['device']['hidden_sat'],
             scen['seed_restore_redirect_claimed_change']['unverified']['hidden_sat'], RANDOM_SCHEDULES,
             dv['uncovered_violations'], rv['uncovered_violations'], rv['worst_uncovered_sat'],
             rand['unverified']['uncovered_violations'], signed['n']))


if __name__ == '__main__':
    main()
