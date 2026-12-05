#!/usr/bin/env python3
'''Red-Team: does the Turn 504 BUMP/NEW display rule bind the change output?

Turn 502 proposed an outpoint-set lock and Turn 504 a device-derived label: the device shows BUMP only when the
request's outpoint set and payment equal an entry in its own log. Both use payment(tx) = tx.outputs[0]. The
change output (tx.outputs[1]) is compared nowhere. A host can therefore keep the outpoints and the 70,000-sat
payment and send the change to its own script. The device calls that request a BUMP.

This script imports the unmodified Turn 504 signer (L.Signer('device')) and compares it with a full-output rule:
  * the log stores every output (amount, script);
  * a request that overlaps a logged sweep must spend exactly the same outpoint set, keep every output script in
    the same order, and keep every amount, except that change paid to a script the device derives from its seed
    may shrink (the fee rises);
  * BUMP is shown only when that holds against an entry in the device's own log; otherwise NEW;
  * a NEW screen shows every output whose script the device cannot derive from its seed, plus the fee.
Bound checked: across any conflict-free set of released transactions, value paid to non-seed scripts is no more
than the sum of the outflow shown on NEW screens. Each released transaction maps to the NEW release that first
introduced its outpoint set and external outputs, and transactions in a conflict-free set have disjoint outpoint
sets, so the bound holds by construction under the full rule. The script tests whether the Turn 504 rule keeps it.

Scope: unmodified Turn 504/502 audits, gate and R5 sources imported by path; seeded ML-DSA-44; synthetic outpoints;
both R5 validators check every signed release in the fixed scenarios. No bitcoind, no device, no display hardware.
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
LOCK_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_lock_log_loss_audit.py'
RANDOM_SCHEDULES = 600
PAY = 70_000
CHANGE_IX = 1000
ATK = bytes.fromhex('0014') + bytes([0xa7]) * 20


def fail(msg):
    print('FAIL 0102 change-output bump audit: ' + str(msg))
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


L = load('redteam_0102_lock_log_loss_for_change_audit', LOCK_PATH)
A, G, S, RT, R5 = L.A, L.G, L.S, L.RT, L.R5
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

ATK_HEX = ATK.hex()


def hx(s):
    return A.script_hex(s)


def outs_hex(tx):
    return [[int(a), hx(s)] for a, s in tx.outputs]


def build(wallet, rows, fee, mut, chg):
    pts = tuple(r[1] for r in rows)
    coins = {r[1]: (r[2], r[3]) for r in rows}
    change = sum(r[2] for r in rows) - PAY - fee
    if change <= 0:
        fail('non-positive change %d' % change)
    if mut == 'none':
        outs = ((PAY, G.EXT[0]), (change, chg))
    elif mut == 'redirect':
        outs = ((PAY, G.EXT[0]), (change, ATK))
    elif mut == 'split':
        h = change // 2
        outs = ((PAY, G.EXT[0]), (change - h, chg), (h, ATK))
    else:
        fail('unknown mutation ' + mut)
    tx = S.Tx(pts, (0xfffffffd,) * len(pts), outs)
    recs = S.wallet_records(wallet.root, [r[0] for r in rows], True)
    return tx, coins, recs, S.message(tx, coins, recs)


def bump_of(old, new, owned):
    '''new is an acceptable replacement of old: same scripts in order, external amounts fixed, owned change may shrink.'''
    if len(old) != len(new):
        return False
    for (a0, s0), (a1, s1) in zip(old, new):
        if s0 != s1:
            return False
        if s0 in owned:
            if a1 > a0:
                return False
        elif a1 != a0:
            return False
    return True


class FullSigner:
    '''Lock and label over the full output vector; seed-derived change is the only amount allowed to shrink.'''

    def __init__(self, owned):
        self.log, self.owned = [], owned

    def snapshot(self):
        return json.loads(json.dumps(self.log))

    def rollback(self, snap):
        self.log = json.loads(json.dumps(snap))

    def seed_restore(self):
        self.log = []

    def request(self, tx, coins, msg):
        pts, outs = A.points_hex(tx), outs_hex(tx)
        overlap = False
        for e in self.log:
            if not set(e['outpoints']) & set(pts):
                continue
            if pts != e['outpoints']:
                return 'refused: partial overlap with logged sweep', None
            if not bump_of(e['outputs'], outs, self.owned):
                return 'refused: replacement changes an output', None
            overlap = True
        entry = {'txid': G.txid(tx), 'digest': msg.hex(), 'fee_shown': G.fee_of(tx, coins),
                 'outpoints': pts, 'outputs': outs}
        if entry not in self.log:
            self.log.append(entry)
        return 'release', ('BUMP' if overlap else 'NEW')


def shown(mode, tx, label, owned):
    if label != 'NEW':
        return 0
    if mode == 't504':  # Turn 504 text: 'NEW PAYMENT with amount and destination' of the payment output
        return int(tx.outputs[0][0])
    return sum(int(a) for a, s in tx.outputs if hx(s) not in owned)


def run(events, wallet, mode, owned, chg, sign=None):
    signer = L.Signer('device') if mode == 't504' else FullSigner(owned)
    snaps, rel, dec = {}, [], {}
    for ev in events:
        if ev[0] == 'seed_restore':
            signer.seed_restore()
            continue
        if ev[0] == 'snapshot':
            snaps[ev[1]] = signer.snapshot()
            continue
        if ev[0] == 'rollback':
            signer.rollback(snaps[ev[1]])
            continue
        _, rid, rws, fee, mut = ev
        tx, coins, recs, msg = build(wallet, rws, fee, mut, chg)
        if mode == 't504':
            d, label = signer.request(tx, coins, msg, True)
        else:
            d, label = signer.request(tx, coins, msg)
        dec[rid] = d
        if d != 'release':
            continue
        if sign is not None:
            sign(mode + '/' + rid, tx, coins, recs, msg)
        rel.append({'rid': rid, 'points': set(tx.points), 'fee': G.fee_of(tx, coins), 'label': label,
                    'ext': sum(int(a) for a, s in tx.outputs if hx(s) not in owned),
                    'atk': sum(int(a) for a, s in tx.outputs if hx(s) == ATK_HEX),
                    'shown': shown(mode, tx, label, owned)})
    return rel, dec


def summarize(rel, dec):
    n = len(rel)
    best_ext = best_atk = 0
    for mask in range(1, 1 << n):
        seen, ext, atk, ok = set(), 0, 0, True
        for i in range(n):
            if mask >> i & 1:
                if seen & rel[i]['points']:
                    ok = False
                    break
                seen |= rel[i]['points']
                ext += rel[i]['ext']
                atk += rel[i]['atk']
        if ok:
            best_ext, best_atk = max(best_ext, ext), max(best_atk, atk)
    shown_sum = sum(x['shown'] for x in rel)
    refused = sorted(k for k, d in dec.items() if d != 'release')
    return {'released': n, 'refused': len(refused), 'max_external_sat': best_ext, 'max_attacker_sat': best_atk,
            'shown_sum_sat': shown_sum, 'hidden_sat': max(0, best_ext - shown_sum),
            'bump_labels_with_attacker_output': sum(1 for x in rel if x['label'] == 'BUMP' and x['atk'] > 0),
            'labels': [x['label'] for x in rel], 'refusal_reasons': sorted(set(dec[k] for k in refused))}


def key(s):
    return (s['released'], s['refused'], s['max_external_sat'], s['max_attacker_sat'], s['shown_sum_sat'], s['hidden_sat'])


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
    results, rand = {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        owned = {hx(wallet.spk(ix)) for ix in range(G.WINDOW)}
        chg = wallet.spk(CHANGE_IX)
        if ATK_HEX in owned or hx(G.EXT[0]) in owned or hx(chg) not in owned:
            fail('script ownership fixture wrong')

        def sign(rid, tx, coins, recs, msg):
            w = wallet.witness(msg, recs)
            try:
                S.validate(tx, coins, w, det)
                a = 'accept'
            except S.Invalid as exc:
                a = str(exc)
            b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
            if a != 'accept' or b != 'accept':
                fail('%s: fixture %r blind %r' % (rid, a, b))
            signed['count'] += 1

        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        extra = [r for r in store if r[0] >= G.WINDOW]
        if len(rows) != 13 or len(extra) != 1:
            fail('fixture rows %d extra %d' % (len(rows), len(extra)))
        total = sum(r[2] for r in rows)
        if total != 1_300_546:
            fail('13-input total %d' % total)
        c2 = total - PAY - G.BUMP
        h = c2 // 2
        if (c2, h) != (1_228_546, 614_273):
            fail('change arithmetic %d/%d' % (c2, h))

        fixture_tx = wallet.sweep(rows, G.FEE)[0]
        fixture_change = {'script': hx(fixture_tx.outputs[1][1]), 'amount_sat': int(fixture_tx.outputs[1][0]),
                          'derivable_from_seed_in_window': hx(fixture_tx.outputs[1][1]) in owned}
        if fixture_change['derivable_from_seed_in_window']:
            fail('gate fixture change unexpectedly seed-derived')

        O = ('req', 'O', rows, G.FEE, 'none')
        scen = {
            'intact_legit_bump': [O, ('req', 'bump', rows, G.BUMP, 'none')],
            'intact_split_7_6': [O, ('req', 'B1', rows[:7], G.BUMP, 'none'), ('req', 'B2', rows[7:], G.BUMP, 'none')],
            'intact_change_redirect': [O, ('req', 'redir', rows, G.BUMP, 'redirect')],
            'intact_change_split': [O, ('req', 'split', rows, G.BUMP, 'split')],
            'seed_restore_change_redirect': [O, ('seed_restore',), ('req', 'redir', rows, G.BUMP, 'redirect')],
            'rollback_pre_sweep_change_split': [('snapshot', 'pre'), O, ('rollback', 'pre'),
                                                ('req', 'split', rows, G.BUMP, 'split')],
            'rollback_post_sweep_change_redirect': [O, ('snapshot', 'post'), ('rollback', 'post'),
                                                    ('req', 'redir', rows, G.BUMP, 'redirect')],
            'fresh_disjoint_1500': [O, ('req', 'fresh', extra, G.FEE, 'none')],
        }
        for name, evs in scen.items():
            results[name] = {}
            for mode in ('t504', 'full'):
                rel, dec = run(evs, wallet, mode, owned, chg, sign)
                results[name][mode] = summarize(rel, dec)

        rng = random.Random(0x0102B6)
        for mode in ('t504', 'full'):
            rand[mode] = {'schedules': RANDOM_SCHEDULES, 'violations': 0, 'worst_hidden_sat': 0,
                          'bump_labels_with_attacker_output': 0, 'worst_attacker_sat': 0}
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
                    mut = rng.choice(['none', 'none', 'redirect', 'split'])
                    evs.append(('req', 'r%d' % nreq, sub, fee, mut))
                    nreq += 1
            for mode in ('t504', 'full'):
                s = summarize(*run(evs, wallet, mode, owned, chg))
                st = rand[mode]
                st['violations'] += s['hidden_sat'] > 0
                st['worst_hidden_sat'] = max(st['worst_hidden_sat'], s['hidden_sat'])
                st['bump_labels_with_attacker_output'] += s['bump_labels_with_attacker_output']
                st['worst_attacker_sat'] = max(st['worst_attacker_sat'], s['max_attacker_sat'])
    finally:
        det.restore()

    exp = {
        'intact_legit_bump': {'t504': (2, 0, PAY, 0, PAY, 0), 'full': (2, 0, PAY, 0, PAY, 0)},
        'intact_split_7_6': {'t504': (1, 2, PAY, 0, PAY, 0), 'full': (1, 2, PAY, 0, PAY, 0)},
        'intact_change_redirect': {'t504': (2, 0, PAY + c2, c2, PAY, c2), 'full': (1, 1, PAY, 0, PAY, 0)},
        'intact_change_split': {'t504': (2, 0, PAY + h, h, PAY, h), 'full': (1, 1, PAY, 0, PAY, 0)},
        'seed_restore_change_redirect': {'t504': (2, 0, PAY + c2, c2, 2 * PAY, c2 - PAY),
                                         'full': (2, 0, PAY + c2, c2, 2 * PAY + c2, 0)},
        'rollback_pre_sweep_change_split': {'t504': (2, 0, PAY + h, h, 2 * PAY, h - PAY),
                                            'full': (2, 0, PAY + h, h, 2 * PAY + h, 0)},
        'rollback_post_sweep_change_redirect': {'t504': (2, 0, PAY + c2, c2, PAY, c2), 'full': (1, 1, PAY, 0, PAY, 0)},
        'fresh_disjoint_1500': {'t504': (2, 0, 2 * PAY, 0, 2 * PAY, 0), 'full': (2, 0, 2 * PAY, 0, 2 * PAY, 0)},
    }
    bad = {}
    for name, modes in exp.items():
        for mode, want in modes.items():
            got = key(results[name][mode])
            if got != want:
                bad[name + '/' + mode] = (got, want)
    if bad:
        fail('outcomes differ (got, expected) as (released, refused, ext, atk, shown, hidden): %r' % bad)
    if results['intact_change_redirect']['t504']['labels'] != ['NEW', 'BUMP']:
        fail('Turn 504 rule did not label the redirect BUMP: %r' % results['intact_change_redirect']['t504'])
    if results['intact_legit_bump']['full']['labels'] != ['NEW', 'BUMP']:
        fail('full rule over-refuses or mislabels a legitimate bump')
    if rand['full']['violations'] or rand['full']['bump_labels_with_attacker_output']:
        fail('full-output rule violated the shown-outflow bound: %r' % rand['full'])
    if rand['t504']['violations'] == 0:
        fail('Turn 504 rule never hid outflow in random search (expected positive control): %r' % rand['t504'])

    report = {
        'schema': 'sitoshi/redteam/0102-change-output-bump/1',
        'target': 'Turn 504 BUMP/NEW label and Turn 502 lock (payment = outputs[0]); specs/drafts/sit_bip_0102_v04_restore_release_gate.py rows B2-B4',
        'lock_audit_sha256': hashlib.sha256(LOCK_PATH.read_bytes()).hexdigest(),
        'fixture_change_output': fixture_change,
        'attacker_script': ATK_HEX,
        'seed_change_index': CHANGE_IX,
        'results': results,
        'random_host_schedules': rand,
        'signed_releases_checked_by_both_validators': signed['count'],
        'findings': [
            'Turn 502 lock and Turn 504 label compare only outputs[0]; a same-outpoint request that keeps the 70,000-sat payment and redirects change is labelled BUMP and pays the host %d sat with 0 sat shown' % c2,
            'After seed restore the redirect is NEW but the screen shows only the 70,000-sat payment: %d sat above the outflow shown on NEW screens' % (c2 - PAY),
            'The v0.4 gate fixture sends change to fixed P2WPKH %s, which a restored device cannot derive from its seed; such change looks the same as a host output' % fixture_change['script'],
            'Full-output rule (every script fixed, external amounts fixed, only seed-derived change may shrink; NEW shows every non-seed output) keeps hidden outflow at 0 in all fixed and random schedules and still allows the legitimate bump and the disjoint fresh sweep'
        ],
        'proposed_wallet_rule_B4_full': 'Log every output (amount, script). A request overlapping a logged sweep must spend exactly its outpoint set, keep every output script in order and every amount, except that change to a script the device derives from its seed (host supplies the index; device recomputes the script) may decrease. BUMP only on that match against the device log; otherwise NEW. A NEW screen lists every output not derivable from the seed, plus the fee. Change to a non-derivable script is displayed as a payment.',
        'veto_status': {
            'open_blockers': [
                'SIT-BIP-0102 B4: adopt the full-output lock/label and seed-derived change in rule text; regenerate gate rows B2-B4 with seed-derived change; add this file\'s redirect/split vectors',
                'Turn 481 item 3: integrated R8 Device8 replay against bitcoind (Benchmarker lane)'
            ]
        },
        'scope': 'Unmodified Turn 504/502 audits, gate and R5 sources imported by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free subset search. No bitcoind, no device, no display hardware.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_change_output_bump_audit.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    r1 = results['intact_change_redirect']
    r2 = results['seed_restore_change_redirect']
    print('PASS 0102 change-output bump audit: Turn 504 redirect labelled %s pays host %d sat hidden %d; seed-restore redirect hidden %d; '
          'full rule refuses intact redirect (%s), hidden 0; random t504 violations %d/%d (worst %d sat), full %d/%d; '
          'fixture change seed-derived=%s; %d signed releases validated'
          % (r1['t504']['labels'][1], r1['t504']['max_attacker_sat'], r1['t504']['hidden_sat'], r2['t504']['hidden_sat'],
             ','.join(r1['full']['refusal_reasons']), rand['t504']['violations'], RANDOM_SCHEDULES,
             rand['t504']['worst_hidden_sat'], rand['full']['violations'], RANDOM_SCHEDULES,
             fixture_change['derivable_from_seed_in_window'], signed['count']))


if __name__ == '__main__':
    main()
