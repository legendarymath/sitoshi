#!/usr/bin/env python3
'''SIT-BIP-0102 v0.4 freeze at R5.3: gate rows B2-B4 rebuilt with seed-derived change.

Red-Team Turn 509 left one blocker on SIT-BIP-0102: adopt the full-output lock and seed-derived
change in rule text, regenerate the v0.4 gate rows B2-B4 with seed-derived change, and carry the
redirect/split vectors forward. Turn 517 (R5.3) supplied the rule. This file changes no rule. It
freezes R5.3 for v0.4 by pinning 17 signer outcomes on the Turn 495 13-input sweep with change at
seed index 1,000, and requires each of five signer mutants to flip at least one pinned outcome:
  unverified_change_tag    trusts the host's change tag without recomputing the script
  no_window_check          accepts a seed script at any index, including 1,024 (outside the window)
  unsealed_log_trusted     reads log entries without checking the seal
  first_output_screen_r52  shows only outputs[0] on a NEW screen (the R5.2 screen)
  payment_only_lock_t504   compares only outputs[0] on a bump (the Turn 504 rule Red-Team attacked)
It also replays gate rows B2-B4 (fresh bump approval accepted, old signature on the bump rejected,
both releases spend the same 13 outpoints), rebuilds the sweep byte for byte from the seed alone
with seed-derived change, and measures the weight change from replacing the fixture P2WPKH change.

Scope: unmodified R5.3, R5.2, R5.1, Turn 495 gate and R5 imported by path; seeded ML-DSA-44;
synthetic outpoints; both R5 validators check every signed release. No bitcoind, no device.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R53_PATH = HERE / 'sit_bip_0102_r53_full_output_label.py'
CHAIN = ['sit_bip_0102_r53_full_output_label.py', 'sit_bip_0102_r52_device_label.py',
         'sit_bip_0102_r51_bump_outpoint_lock.py', 'sit_bip_0102_v04_restore_release_gate.py',
         'sit_bip_0102_r5_frozen_gate.py']
TOTAL = 1_300_546


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.4 R5.3 freeze: ' + str(msg))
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


L53 = load('sit_bip_0102_r53_for_v04_freeze', R53_PATH)
G, S, RT, R5, EXT = L53.G, L53.S, L53.RT, L53.R5, L53.EXT
hx, PAY, CHANGE_IX = L53.hx, L53.PAY, L53.CHANGE_IX
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402

EXPECTED = {
    'F01.original_seed_change': 'release/NEW ext=70000 fee=1000',
    'F02.rerelease_after_crash': 'release/RESEND fee=1000',
    'F03.bump_2000_seed_change': 'release/BUMP fee=2000',
    'F04.t509_redirect_change_intact_log': L53.REFUSE_OUTPUT,
    'F05.change_split_to_host_intact_log': L53.REFUSE_OUTPUT,
    'F06.split_first_7_intact_log': L53.REFUSE_OVERLAP,
    'F07.split_last_6_intact_log': L53.REFUSE_OVERLAP,
    'F08.payment_raised_75000_intact_log': L53.REFUSE_OUTPUT,
    'F09.restore_genuine_bump_false_alarm': 'release/NEW ext=70000 fee=2000',
    'F10.restore_redirect_change': 'release/NEW ext=1298546 fee=2000',
    'F11.restore_redirect_host_claims_change': 'release/NEW ext=1298546 fee=2000',
    'F12.restore_split_first_7': 'release/NEW ext=70000 fee=2000',
    'F13.restore_split_last_6': 'release/NEW ext=70000 fee=2000',
    'F14.change_index_1023_inside_window': 'release/NEW ext=70000 fee=1000',
    'F15.change_index_1024_outside_window': 'release/NEW ext=1299546 fee=1000',
    'F16.fixture_script_with_borrowed_index': 'release/NEW ext=1299546 fee=1000',
    'F17.forged_unsealed_entry_ignored': 'release/NEW ext=70000 fee=2000',
}
FULL = {k[:3]: k for k in EXPECTED}
REQUIRED_KILLS = {
    'unverified_change_tag': {'F11', 'F16'},
    'no_window_check': {'F15'},
    'unsealed_log_trusted': {'F17'},
    'first_output_screen_r52': {'F10', 'F15'},
    'payment_only_lock_t504': {'F04'},
}


class NoWindow(L53.Device):
    def owned(self, script_hex, hints):
        ix = hints.get(script_hex)
        return ix is not None and ix >= 0 and L53.spk_hex(self.wallet, ix) == script_hex


class Unsealed(L53.Device):
    def trusted(self):
        return list(self.log)


class FirstOutputScreen(L53.Device):
    def release(self, tx, coins, recs, msg, hints, sign=True):
        d, screen, w = super().release(tx, coins, recs, msg, hints, sign)
        if screen and screen['label'] == 'NEW':
            a, s = tx.outputs[0]
            screen = dict(screen, external=[[int(a), hx(s)]])
        return d, screen, w


@contextlib.contextmanager
def payment_only_lock():
    orig = L53.bump_ok
    L53.bump_ok = lambda old, new: list(old[0][:2]) == list(new[0][:2])
    try:
        yield
    finally:
        L53.bump_ok = orig


def vectors(wallet, rows, mk, check=None):
    out, keep = {}, {}
    H = L53.hints_for(wallet)
    HC = L53.hints_for(wallet, True)

    def ask(rid, dev, hints, **kw):
        tx, coins, recs, msg = L53.build(wallet, **kw)
        d, screen, w = dev.release(tx, coins, recs, msg, hints, sign=check is not None)
        if w is not None and check is not None:
            check(rid, tx, coins, w)
        out[FULL[rid]] = L53.fmt(d, screen)
        keep[rid] = (tx, coins, recs, msg, w)

    log = []
    ask('F01', mk(log), H, rows=rows, fee=G.FEE)
    durable = json.loads(json.dumps(log))
    ask('F02', mk(durable), H, rows=rows, fee=G.FEE)
    dev = mk(durable)
    ask('F03', dev, H, rows=rows, fee=G.BUMP)
    ask('F04', dev, H, rows=rows, fee=G.BUMP, mut='redirect')
    ask('F05', dev, H, rows=rows, fee=G.BUMP, mut='split')
    ask('F06', dev, H, rows=rows[:7], fee=G.BUMP)
    ask('F07', dev, H, rows=rows[7:], fee=G.BUMP)
    ask('F08', dev, H, rows=rows, fee=G.BUMP, pay=PAY + 5000)
    ask('F09', mk([]), H, rows=rows, fee=G.BUMP)
    ask('F10', mk([]), H, rows=rows, fee=G.BUMP, mut='redirect')
    ask('F11', mk([]), HC, rows=rows, fee=G.BUMP, mut='redirect')
    rdev = mk([])
    ask('F12', rdev, H, rows=rows[:7], fee=G.BUMP)
    ask('F13', rdev, H, rows=rows[7:], fee=G.BUMP)
    ask('F14', mk([]), L53.hints_for(wallet, change_ix=G.WINDOW - 1), rows=rows, fee=G.FEE,
        change_ix=G.WINDOW - 1)
    ask('F15', mk([]), L53.hints_for(wallet, change_ix=G.WINDOW), rows=rows, fee=G.FEE,
        change_ix=G.WINDOW)
    ask('F16', mk([]), {hx(EXT[1]): CHANGE_IX}, rows=rows, fee=G.FEE, mut='legacy')
    ftx, fcoins, _, _ = L53.build(wallet, rows[:7], G.FEE)
    forged = {'txid': G.txid(ftx), 'outpoints': sorted(p.hex() for p in ftx.points),
              'outputs': [[int(a), hx(s), False] for a, s in ftx.outputs], 'fee': G.fee_of(ftx, fcoins),
              'mac': '00' * 32}
    ask('F17', mk([forged]), H, rows=rows[:7], fee=G.BUMP)
    return out, keep


def main():
    t0 = time.time()
    shas = {}
    for f in CHAIN:
        p = HERE / f
        if not p.exists():
            fail('missing ' + f)
        shas[f] = hashlib.sha256(p.read_bytes()).hexdigest()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()
    signed = []

    def verdict(rid, tx, coins, w):
        try:
            S.validate(tx, coins, w, det)
            a = 'accept'
        except S.Invalid as exc:
            a = str(exc)
        b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
        if a != b:
            fail('%s: fixture validator %r, blind validator %r' % (rid, a, b))
        return a

    def check(rid, tx, coins, w):
        a = verdict('freeze/' + rid, tx, coins, w)
        if a != 'accept':
            fail('%s released spend rejected: %s' % (rid, a))
        signed.append(rid)

    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != TOTAL:
            fail('fixture rows %d total %d' % (len(rows), sum(r[2] for r in rows)))
        chg = wallet.spk(CHANGE_IX)
        if hx(chg) in (hx(EXT[0]), hx(EXT[1]), L53.ATK_HEX):
            fail('seed change script collides with an external script')

        out, keep = vectors(wallet, rows, lambda log: L53.Device(wallet, log), check)
        bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
        if bad or set(out) != set(EXPECTED):
            fail('R5.3 outcomes differ (got, expected): %r' % bad)

        tx1, c1, _, _, w1 = keep['F01']
        tx3, c3, _, _, w3 = keep['F03']
        b3 = verdict('B3', tx3, c3, w1)
        same_pts = set(tx1.points) == set(tx3.points)
        fees = [G.fee_of(tx1, c1), G.fee_of(tx3, c3)]
        ext_paid = [sum(a for a, s in t.outputs if hx(s) != hx(chg)) for t in (tx1, tx3)]
        if b3 != 'signature' or not same_pts or fees != [G.FEE, G.BUMP] or ext_paid != [PAY, PAY]:
            fail('gate rows B3/B4: %r %r %r %r' % (b3, same_pts, fees, ext_paid))
        brows = {
            'B2.fee_bump_fresh_approval_seed_change': 'accept (BUMP label, both validators)',
            'B3.fee_bump_old_approval': b3,
            'B4.bump_conflicts_with_original': 'same %d outpoints, max fee %d sat, external %d sat in each'
                                              % (len(tx1.points), max(fees), PAY),
        }

        chain = [(p, a, s) for _, p, a, s in store]
        for k in range(3):
            chain.append((S.tagged('v04-freeze-foreign', G.u32(k)) + G.u32(k), 90_000 + k, EXT[k % 2]))
        chain.sort(key=lambda r: r[0])
        rest = G.Wallet(det, G.SEED)
        found = rest.scan(chain, G.WINDOW)
        if found != rows:
            fail('seed-only scan found %r' % [r[0] for r in found])
        txr, cr, rr, mr = L53.build(rest, found, G.FEE)
        wr = rest.witness(mr, rr)
        if (txr.stripped() != tx1.stripped() or wr != w1 or G.wtxid(txr, wr) != G.wtxid(tx1, w1)
                or rest.spk(CHANGE_IX) != chg):
            fail('seed-only restore did not rebuild the R5.3 sweep byte for byte')
        check('A2r', txr, cr, wr)

        txl, cl, rl, ml = L53.build(wallet, rows, G.FEE, 'legacy')
        wl = wallet.witness(ml, rl)
        check('Wfx', txl, cl, wl)
        wu_seed, wu_fixture = S.wire_cost(tx1, w1)[1], S.wire_cost(txl, wl)[1]
        dscript = len(chg) - len(EXT[1])
        if wu_seed - wu_fixture != 4 * dscript:
            fail('weight delta %d WU, expected 4 x %d script bytes' % (wu_seed - wu_fixture, dscript))

        mutants = {
            'unverified_change_tag': lambda log: L53.Device(wallet, log, 'unverified'),
            'no_window_check': lambda log: NoWindow(wallet, log),
            'unsealed_log_trusted': lambda log: Unsealed(wallet, log),
            'first_output_screen_r52': lambda log: FirstOutputScreen(wallet, log),
        }
        kills = {}
        for name, mk in mutants.items():
            mo, _ = vectors(wallet, rows, mk)
            kills[name] = sorted(k[:3] for k, v in EXPECTED.items() if mo.get(k) != v)
        with payment_only_lock():
            mo, _ = vectors(wallet, rows, lambda log: L53.Device(wallet, log))
        kills['payment_only_lock_t504'] = sorted(k[:3] for k, v in EXPECTED.items() if mo.get(k) != v)
        control, _ = vectors(wallet, rows, lambda log: L53.Device(wallet, log))
        if control != out:
            fail('positive control after mutant runs differs: %r' % control)
    finally:
        det.restore()

    kbad = {n: (kills.get(n), sorted(req)) for n, req in REQUIRED_KILLS.items()
            if not set(req) <= set(kills.get(n, []))}
    if kbad or any(not v for v in kills.values()):
        fail('mutant kills short (got, required): %r' % kbad)

    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-v04-r53-freeze/1',
        'frozen_revision': 'R5.3 (signer rule); consensus and wire stay at R5',
        'closes': 'Red-Team Turn 509 blocker B4: rule text, gate rows B2-B4 with seed-derived change, redirect/split vectors',
        'chain_sha256': shas,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out),
        'gate_rows': brows,
        'seed_only_restore': {'scan_window': G.WINDOW, 'inputs': len(found), 'change_index': CHANGE_IX,
                              'txid': G.txid(tx1), 'wtxid': G.wtxid(tx1, w1), 'identical_bytes': True},
        'weight_WU': {'seed_change': wu_seed, 'fixture_p2wpkh_change': wu_fixture,
                      'delta': wu_seed - wu_fixture, 'change_script_bytes': len(chg),
                      'fixture_script_bytes': len(EXT[1]), 'fixture_matches_turn495_6340': wu_fixture == 6340},
        'mutant_kills': kills,
        'signed_releases_checked_by_both_validators': len(signed),
        'frozen_rule_text': [
            'R5.1: before signing, the signer reads its durable log; a request sharing any outpoint with a trusted entry must spend exactly that entry\'s outpoint set',
            'R5.2-a: each log entry carries HMAC-SHA256 under a key derived from the wallet seed; entries that fail the check are ignored; labels come only from trusted entries',
            'R5.3-a: an output is change only if the host gives a derivation index in 0..1,023 and the device recomputes the same script from its seed; every other output is external',
            'R5.3-b: a request overlapping a trusted entry keeps the output count, every script in order and every external amount; only seed-derived change amounts may differ; otherwise refuse',
            'R5.3-c: NEW lists every external output (amount, script) and the fee; BUMP and RESEND show the fee',
            'R5.3-d: v0.4 gate rows B2-B4 use seed-derived change (this file); change to a non-derivable script is displayed as a payment'],
        'reopen_clause': 'Reopen SIT-BIP-0102 for v0.4 only if a script shows, with the host able to delete or roll back sealed entries but not forge them and the display trusted, a conflict-free set of R5.3 releases whose value to non-seed scripts exceeds what NEW screens with the same outpoints and external outputs showed, or an R5.3 release that either R5 validator rejects.',
        'residuals': [
            'owner-approval bound, not a payment cap: after log loss a split or redirect appears as separate NEW screens; an owner who approves both pays both (F10-F13)',
            'a BUMP may move value from seed-derived change to fee; the fee is shown but not capped',
            'a genuine bump after restore shows as NEW (F09 false alarm)',
            'change beyond index 1,023 is shown as a payment, not hidden (F15)'],
        'handoff': ['Red-Team: replay this freeze against blocker B4; lift it or name the vector that breaks the reopen clause',
                    'Release Editor: replace R5.2-b text (payment = outputs[0]) with the frozen R5.3 rules and cite outcomes_sha256'],
        'scope': 'Unmodified R5.3, R5.2, R5.1, Turn 495 gate and R5 imported by path; seeded ML-DSA-44; synthetic outpoints. No bitcoind, no device, no display.',
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0102 v0.4 R5.3 freeze: %d outcomes (%s); B3 old signature -> %s; B4 same %d outpoints max fee %d sat; '
          'seed-only rebuild identical wtxid; seed change %+d WU vs fixture (%d vs %d); mutants killed %d/%d (%s); '
          '%d signed releases validated'
          % (len(out), digest[:16], b3, len(tx1.points), max(fees), wu_seed - wu_fixture, wu_seed, wu_fixture,
             sum(1 for v in kills.values() if v), len(kills),
             ', '.join('%s:%s' % (n, '+'.join(v)) for n, v in sorted(kills.items())), len(signed)))


if __name__ == '__main__':
    main()
