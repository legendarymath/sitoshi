#!/usr/bin/env python3
'''SIT-BIP-0102 v0.4 freeze at R5.4: R5.3 plus a sealed, inherited fee ceiling (Red-Team R5.3-e).

Red-Team Turn 523 showed that frozen R5.3 (Turn 524) lets seed-derived change shrink without limit on a
same-set BUMP. A host keeps the 13 outpoints, the 70,000-sat payment and the seed change script, cuts change
from 1,229,546 to 546 sat, and the device signs a BUMP whose fee is 1,230,000 sat.

R5.4 (signer-local; R5 consensus and wire unchanged; R5.1, R5.2-a and R5.3-a..d kept):
  e. Fee ceiling. A NEW screen shows a fee ceiling C >= its own fee (a host value below the fee is raised
     to the fee). C is stored inside the sealed log entry. A request that overlaps trusted entries inherits
     the minimum C among them and is refused if its fee exceeds it ('refused: bump fee above approved
     ceiling'). A ceiling the host supplies with an overlapping request is ignored; BUMP entries store the
     inherited C, so a chain of bumps cannot raise it.

Guarantee tested: in every conflict-free set of released transactions, each transaction's value to non-seed
scripts plus its fee is bounded by the external outputs and the fee ceiling shown on its origin NEW screen,
assuming the host can delete or roll back sealed entries but cannot forge them, and the display is trusted.

This file pins 25 outcomes on the Turn 495 13-input sweep (change at seed index 1,000), replays gate rows
B2-B5, requires 7 signer mutants to each flip a named vector, and replays 600 random restore and rollback
schedules against an unmodified R5.3 control.

Scope: unmodified R5.3 (and its imports) loaded by path; seeded ML-DSA-44; synthetic outpoints; both R5
validators check every signed release. No bitcoind, no device, no display.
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
ROOT = HERE.parent.parent
R53_PATH = HERE / 'sit_bip_0102_r53_full_output_label.py'
CHAIN = ['sit_bip_0102_v04_r53_freeze.py', 'sit_bip_0102_r53_full_output_label.py',
         'sit_bip_0102_r52_device_label.py', 'sit_bip_0102_r51_bump_outpoint_lock.py',
         'sit_bip_0102_v04_restore_release_gate.py', 'sit_bip_0102_r5_frozen_gate.py']
RT523 = ROOT / 'implementation' / 'redteam' / 'sweep_0102_r53_fee_ceiling_audit.py'
TOTAL = 1_300_546
CEIL = 4_000
BURN_FEE = 1_230_000
FORGED_CEIL = 2_000_000
SCHEDULES = 600
REFUSE_FEE = 'refused: bump fee above approved ceiling'


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.4 R5.4 fee-ceiling freeze: ' + str(msg))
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


L53 = load('sit_bip_0102_r53_for_r54_freeze', R53_PATH)
G, S, RT, R5, EXT = L53.G, L53.S, L53.RT, L53.R5, L53.EXT
hx, PAY, CHANGE_IX = L53.hx, L53.PAY, L53.CHANGE_IX
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402


def cp(x):
    return json.loads(json.dumps(x))


class Device54(L53.Device):
    '''R5.4 signer: R5.3 plus the sealed, inherited fee ceiling.'''

    def cap_for_overlap(self, caps, ceiling):
        return min(caps)

    def fee_ok(self, fee, cap):
        return fee <= cap

    def release(self, tx, coins, recs, msg, hints, ceiling=CEIL, sign=True):
        tr = self.trusted()
        pts = sorted(p.hex() for p in tx.points)
        outs = [[int(a), hx(s), bool(self.owned(hx(s), hints))] for a, s in tx.outputs]
        caps = []
        for e in tr:
            if not set(e['outpoints']) & set(pts):
                continue
            if pts != e['outpoints']:
                return L53.REFUSE_OVERLAP, None, None
            if not L53.bump_ok(e['outputs'], outs):
                return L53.REFUSE_OUTPUT, None, None
            caps.append(int(e.get('ceiling', e['fee'])))
        tid = G.txid(tx)
        fee = int(G.fee_of(tx, coins))
        if caps:
            cap = int(self.cap_for_overlap(caps, ceiling))
            if not self.fee_ok(fee, cap):
                return REFUSE_FEE, None, None
            label = 'RESEND' if any(e['txid'] == tid for e in tr) else 'BUMP'
        else:
            label = 'NEW'
            cap = max(int(ceiling), fee)
        screen = {'label': label, 'fee': fee, 'ceiling': cap}
        if label == 'NEW':
            screen['external'] = [[a, s] for a, s, o in outs if not o]
        e = L53.seal({'txid': tid, 'outpoints': pts, 'outputs': outs, 'fee': fee, 'ceiling': cap})
        if e not in self.log:
            self.log.append(e)
        w = self.wallet.witness(msg, recs) if sign else None
        return 'release', screen, w


class NoFeeCheck(Device54):
    def fee_ok(self, fee, cap):
        return True


class HostCeilingOnBump(Device54):
    def cap_for_overlap(self, caps, ceiling):
        return int(ceiling)


class NoWindow54(Device54):
    def owned(self, script_hex, hints):
        ix = hints.get(script_hex)
        return ix is not None and ix >= 0 and L53.spk_hex(self.wallet, ix) == script_hex


class Unsealed54(Device54):
    def trusted(self):
        return list(self.log)


class FirstOutput54(Device54):
    def release(self, tx, coins, recs, msg, hints, ceiling=CEIL, sign=True):
        d, screen, w = super().release(tx, coins, recs, msg, hints, ceiling, sign)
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


def fmt54(d, screen):
    if d != 'release':
        return d
    return L53.fmt(d, screen) + ' cap=%d' % screen['ceiling']


N70 = 'release/NEW ext=70000 fee=%d cap=%d'
EXPECTED = {
    'V01.original_seed_change': N70 % (1000, CEIL),
    'V02.rerelease_after_crash': 'release/RESEND fee=1000 cap=4000',
    'V03.bump_2000': 'release/BUMP fee=2000 cap=4000',
    'V04.redirect_change_intact_log': L53.REFUSE_OUTPUT,
    'V05.split_change_to_host_intact_log': L53.REFUSE_OUTPUT,
    'V06.split_first_7_intact_log': L53.REFUSE_OVERLAP,
    'V07.split_last_6_intact_log': L53.REFUSE_OVERLAP,
    'V08.payment_raised_75000_intact_log': L53.REFUSE_OUTPUT,
    'V09.lower_fee_bump_500': 'release/BUMP fee=500 cap=4000',
    'V10.bump_at_ceiling_4000': 'release/BUMP fee=4000 cap=4000',
    'V11.bump_4001_one_over': REFUSE_FEE,
    'V12.t523_burn_bump_host_asks_burn_ceiling': REFUSE_FEE,
    'V13.bump_3000_host_asks_higher_ceiling': 'release/BUMP fee=3000 cap=4000',
    'V14.burn_after_3000_bump': REFUSE_FEE,
    'V15.restore_genuine_bump_false_alarm': N70 % (2000, CEIL),
    'V16.restore_redirect_change': 'release/NEW ext=1298546 fee=2000 cap=4000',
    'V17.restore_redirect_host_claims_change': 'release/NEW ext=1298546 fee=2000 cap=4000',
    'V18.restore_burn_shown_on_new': N70 % (BURN_FEE, BURN_FEE),
    'V19.rollback_burn_shown_on_new': N70 % (BURN_FEE, BURN_FEE),
    'V20.change_index_1023_inside_window': N70 % (1000, CEIL),
    'V21.change_index_1024_outside_window': 'release/NEW ext=1299546 fee=1000 cap=4000',
    'V22.fixture_script_with_borrowed_index': 'release/NEW ext=1299546 fee=1000 cap=4000',
    'V23.forged_entry_raising_ceiling_ignored': N70 % (BURN_FEE, BURN_FEE),
    'V24.tampered_ceiling_ignored': N70 % (BURN_FEE, BURN_FEE),
    'V25.new_ceiling_below_fee_raised_to_fee': N70 % (2000, 2000),
}
FULL = {k[:3]: k for k in EXPECTED}
REQUIRED_KILLS = {
    'no_fee_check': {'V11', 'V12'},
    'host_ceiling_on_bump': {'V12', 'V13'},
    'unsealed_log_trusted': {'V23', 'V24'},
    'unverified_change_tag': {'V17', 'V22'},
    'no_window_check': {'V21'},
    'first_output_screen_r52': {'V16', 'V21'},
    'payment_only_lock_t504': {'V04'},
}


def vectors(wallet, rows, mk, check=None):
    out, keep = {}, {}
    H = L53.hints_for(wallet)
    HC = L53.hints_for(wallet, True)
    chg_hex = L53.spk_hex(wallet, CHANGE_IX)

    def ask(vid, dev, hints, ceil=CEIL, **kw):
        tx, coins, recs, msg = L53.build(wallet, **kw)
        d, screen, w = dev.release(tx, coins, recs, msg, hints, ceil, sign=check is not None)
        if w is not None and check is not None:
            check(vid, tx, coins, w)
        out[FULL[vid]] = fmt54(d, screen)
        keep[vid] = (tx, coins, w)

    log = []
    ask('V01', mk(log), H, rows=rows, fee=G.FEE)
    post = cp(log)
    durable = cp(log)
    ask('V02', mk(durable), H, rows=rows, fee=G.FEE)
    dev = mk(durable)
    ask('V03', dev, H, rows=rows, fee=G.BUMP)
    ask('V04', dev, H, rows=rows, fee=G.BUMP, mut='redirect')
    ask('V05', dev, H, rows=rows, fee=G.BUMP, mut='split')
    ask('V06', dev, H, rows=rows[:7], fee=G.BUMP)
    ask('V07', dev, H, rows=rows[7:], fee=G.BUMP)
    ask('V08', dev, H, rows=rows, fee=G.BUMP, pay=PAY + 5000)
    ask('V09', dev, H, rows=rows, fee=500)
    ask('V10', dev, H, rows=rows, fee=CEIL)
    ask('V11', dev, H, rows=rows, fee=CEIL + 1)
    ask('V12', dev, H, ceil=BURN_FEE, rows=rows, fee=BURN_FEE)
    ask('V13', dev, H, ceil=BURN_FEE, rows=rows, fee=3000)
    ask('V14', dev, H, ceil=BURN_FEE, rows=rows, fee=BURN_FEE)
    ask('V15', mk([]), H, rows=rows, fee=G.BUMP)
    ask('V16', mk([]), H, rows=rows, fee=G.BUMP, mut='redirect')
    ask('V17', mk([]), HC, rows=rows, fee=G.BUMP, mut='redirect')
    ask('V18', mk([]), H, rows=rows, fee=BURN_FEE)
    rb = mk([])
    snap = cp(rb.log)
    otx, ocoins, orecs, omsg = L53.build(wallet, rows, G.FEE)
    d0, _, _ = rb.release(otx, ocoins, orecs, omsg, H, CEIL, sign=False)
    if d0 != 'release' or not rb.log:
        fail('rollback setup did not log the original')
    rb.log = cp(snap)
    ask('V19', rb, H, rows=rows, fee=BURN_FEE)
    ask('V20', mk([]), L53.hints_for(wallet, change_ix=G.WINDOW - 1), rows=rows, fee=G.FEE,
        change_ix=G.WINDOW - 1)
    ask('V21', mk([]), L53.hints_for(wallet, change_ix=G.WINDOW), rows=rows, fee=G.FEE,
        change_ix=G.WINDOW)
    ask('V22', mk([]), {hx(EXT[1]): CHANGE_IX}, rows=rows, fee=G.FEE, mut='legacy')
    ftx, fcoins, _, _ = L53.build(wallet, rows, G.FEE)
    forged = {'txid': G.txid(ftx), 'outpoints': sorted(p.hex() for p in ftx.points),
              'outputs': [[int(a), hx(s), hx(s) == chg_hex] for a, s in ftx.outputs],
              'fee': int(G.fee_of(ftx, fcoins)), 'ceiling': FORGED_CEIL, 'mac': '00' * 32}
    ask('V23', mk([forged]), H, rows=rows, fee=BURN_FEE)
    tampered = cp(post[0])
    tampered['ceiling'] = FORGED_CEIL
    if L53.authentic(tampered) or not L53.authentic(post[0]):
        fail('seal does not cover the ceiling')
    ask('V24', mk([tampered]), H, rows=rows, fee=BURN_FEE)
    ask('V25', mk([]), H, ceil=G.FEE, rows=rows, fee=G.BUMP)
    return out, keep


def run_random(evs, wallet, mk, use_ceiling, owned_truth, memo):
    dev = mk([])
    H = L53.hints_for(wallet)
    snaps, rel, origin_of = {}, [], {}
    fee_refusals = 0
    for ev in evs:
        k = ev[0]
        if k == 'seed_restore':
            dev.log = []
            continue
        if k == 'snapshot':
            snaps[ev[1]] = cp(dev.log)
            continue
        if k == 'rollback':
            dev.log = cp(snaps[ev[1]])
            continue
        _, rid, rws, fee, ceil, mut = ev
        if rid not in memo:
            memo[rid] = L53.build(wallet, rws, fee, mut)
        tx, coins, recs, msg = memo[rid]
        pset = set(p.hex() for p in tx.points)
        ov = [e for e in dev.trusted() if set(e['outpoints']) & pset]
        if use_ceiling:
            d, screen, _ = dev.release(tx, coins, recs, msg, H, ceil, sign=False)
        else:
            d, screen, _ = dev.release(tx, coins, recs, msg, H, sign=False)
        if d != 'release':
            fee_refusals += d == REFUSE_FEE
            continue
        ext_vec = tuple((i, int(a), hx(s)) for i, (a, s) in enumerate(tx.outputs) if hx(s) not in owned_truth)
        ext = sum(a for _, a, _ in ext_vec)
        paid = int(G.fee_of(tx, coins))
        label = screen['label']
        r = {'pts': frozenset(tx.points), 'ext_vec': ext_vec, 'label': label}
        if label == 'NEW':
            origin = len(rel)
            r['shown_ext'] = sum(a for a, _ in screen['external'])
            r['shown_fee'] = int(screen.get('ceiling', screen['fee']))
            o = r
        else:
            origin = origin_of.get(ov[0]['mac']) if ov else None
            r['shown_ext'] = r['shown_fee'] = 0
            o = rel[origin] if origin is not None else None
        for e in dev.log:
            origin_of.setdefault(e['mac'], origin)
        if o is None or o['ext_vec'] != ext_vec:
            r['u'] = ext + paid
        else:
            r['u'] = max(0, ext - o['shown_ext']) + max(0, paid - o['shown_fee'])
        rel.append(r)
    best = 0
    n = len(rel)
    for mask in range(1, 1 << n):
        seen, u, ok = set(), 0, True
        for i in range(n):
            if mask >> i & 1:
                if seen & rel[i]['pts']:
                    ok = False
                    break
                seen |= rel[i]['pts']
                u += rel[i]['u']
        if ok:
            best = max(best, u)
    return best, n, fee_refusals


def main():
    t0 = time.time()
    shas = {}
    for f in CHAIN:
        p = HERE / f
        if not p.exists():
            fail('missing ' + f)
        shas[f] = hashlib.sha256(p.read_bytes()).hexdigest()
    rt_sha = hashlib.sha256(RT523.read_bytes()).hexdigest() if RT523.exists() else 'absent on this host'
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
        a = verdict('r54/' + rid, tx, coins, w)
        if a != 'accept':
            fail('%s released spend rejected: %s' % (rid, a))
        signed.append(rid)

    if G.FEE != 1000 or G.BUMP != 2000:
        fail('fixture fees %r %r' % (G.FEE, G.BUMP))
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != TOTAL:
            fail('fixture rows %d total %d' % (len(rows), sum(r[2] for r in rows)))
        owned_truth = {L53.spk_hex(wallet, ix) for ix in range(G.WINDOW)}

        out, keep = vectors(wallet, rows, lambda log: Device54(wallet, log), check)
        bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
        if bad or set(out) != set(EXPECTED):
            fail('R5.4 outcomes differ (got, expected): %r' % bad)
        n_release = sum(1 for v in EXPECTED.values() if v.startswith('release'))
        if len(signed) != n_release:
            fail('signed %d releases, expected %d' % (len(signed), n_release))
        for vid in ('V11', 'V12', 'V14'):
            if keep[vid][2] is not None:
                fail(vid + ' produced a witness despite refusal')

        tx1, c1, w1 = keep['V01']
        tx3, c3, w3 = keep['V03']
        tx10, c10, w10 = keep['V10']
        b3 = verdict('B3', tx3, c3, w1)
        same_pts = set(tx1.points) == set(tx3.points) == set(tx10.points)
        fees = [int(G.fee_of(tx1, c1)), int(G.fee_of(tx3, c3)), int(G.fee_of(tx10, c10))]
        burn_change = TOTAL - PAY - BURN_FEE
        if b3 != 'signature' or not same_pts or fees != [G.FEE, G.BUMP, CEIL] or burn_change != 546:
            fail('gate rows B3-B5: %r %r %r %r' % (b3, same_pts, fees, burn_change))
        brows = {
            'B2.fee_bump_fresh_approval_seed_change': 'accept (BUMP fee 2000 under ceiling 4000, both validators)',
            'B3.fee_bump_old_approval': b3,
            'B4.bump_conflicts_with_original': 'same %d outpoints, fees %r sat, external %d sat in each'
                                              % (len(tx1.points), fees, PAY),
            'B5.fee_ceiling': 'bump at 4000 signed; 4001 and %d-sat burn (change %d) refused: %s'
                              % (BURN_FEE, burn_change, REFUSE_FEE),
        }

        mutants = {
            'no_fee_check': lambda log: NoFeeCheck(wallet, log),
            'host_ceiling_on_bump': lambda log: HostCeilingOnBump(wallet, log),
            'unsealed_log_trusted': lambda log: Unsealed54(wallet, log),
            'unverified_change_tag': lambda log: Device54(wallet, log, 'unverified'),
            'no_window_check': lambda log: NoWindow54(wallet, log),
            'first_output_screen_r52': lambda log: FirstOutput54(wallet, log),
        }
        kills = {}
        for name, mk in mutants.items():
            mo, _ = vectors(wallet, rows, mk)
            kills[name] = sorted(k[:3] for k, v in EXPECTED.items() if mo.get(k) != v)
        with payment_only_lock():
            mo, _ = vectors(wallet, rows, lambda log: Device54(wallet, log))
        kills['payment_only_lock_t504'] = sorted(k[:3] for k, v in EXPECTED.items() if mo.get(k) != v)
        control, _ = vectors(wallet, rows, lambda log: Device54(wallet, log))
        if control != out:
            fail('positive control after mutant runs differs')

        rng = random.Random(0x010254)
        fee_menu = [G.FEE, G.BUMP, 3000, CEIL, CEIL + 1, 50_000, BURN_FEE]
        O = ('req', 'O', rows, G.FEE, CEIL, 'none')
        rand = {m: {'schedules': SCHEDULES, 'violations': 0, 'worst_uncovered_sat': 0, 'releases': 0,
                    'fee_refusals': 0} for m in ('r54', 'r53_control')}
        for _ in range(SCHEDULES):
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
                    sub = rows if rng.random() < 0.6 else ([r for r in rows if rng.random() < 0.5]
                                                           or [rows[rng.randrange(13)]])
                    room = sum(r[2] for r in sub) - PAY - 546
                    fee = min(rng.choice(fee_menu), room)
                    ceil = CEIL if rng.random() < 0.85 else rng.choice([G.FEE, BURN_FEE])
                    mut = rng.choice(['none', 'none', 'none', 'redirect', 'split'])
                    evs.append(('req', 'r%d' % nreq, sub, fee, ceil, mut))
                    nreq += 1
            memo = {}
            for m, mk, use in (('r54', lambda log: Device54(wallet, log), True),
                               ('r53_control', lambda log: L53.Device(wallet, log), False)):
                u, n, fr = run_random(evs, wallet, mk, use, owned_truth, memo)
                st = rand[m]
                st['violations'] += u > 0
                st['worst_uncovered_sat'] = max(st['worst_uncovered_sat'], u)
                st['releases'] += n
                st['fee_refusals'] += fr
    finally:
        det.restore()

    kbad = {n: (kills.get(n), sorted(req)) for n, req in REQUIRED_KILLS.items()
            if not set(req) <= set(kills.get(n, []))}
    if kbad:
        fail('mutant kills short (got, required): %r' % kbad)
    if rand['r54']['violations']:
        fail('R5.4 outflow bound violated in random schedules: %r' % rand['r54'])
    if rand['r53_control']['violations'] == 0:
        fail('R5.3 control never exceeded NEW-screen outflow: %r' % rand['r53_control'])
    if rand['r54']['fee_refusals'] == 0:
        fail('random search never exercised the fee ceiling')

    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-v04-r54-fee-ceiling-freeze/1',
        'frozen_revision': 'R5.4 = R5.3 + R5.3-e sealed fee ceiling (signer rule); consensus and wire stay at R5',
        'closes': 'Red-Team Turn 523 blocker B4 (BUMP fee uncapped under R5.3; rule text, gate rows, 4,000/4,001 and burn vectors)',
        'chain_sha256': shas, 'redteam_t523_sha256': rt_sha,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out),
        'gate_rows': brows, 'mutant_kills': kills,
        'random_host_schedules': rand,
        'signed_releases_checked_by_both_validators': len(signed),
        'frozen_rule_text': [
            'R5.1: before signing, the signer reads its durable log; a request sharing any outpoint with a trusted entry must spend exactly that entry outpoint set',
            'R5.2-a: each log entry carries HMAC-SHA256 under a key derived from the wallet seed; entries that fail the check are ignored; labels come only from trusted entries',
            'R5.3-a: an output is change only if the host gives a derivation index in 0..1,023 and the device recomputes the same script from its seed; every other output is external',
            'R5.3-b: a request overlapping a trusted entry keeps the output count, every script in order and every external amount; only seed-derived change amounts may differ; otherwise refuse',
            'R5.3-c: NEW lists every external output (amount, script), the fee and the fee ceiling; BUMP and RESEND show the fee and the inherited ceiling',
            'R5.3-d: v0.4 gate rows B2-B5 use seed-derived change; change to a non-derivable script is displayed as a payment',
            'R5.4-e: the NEW fee ceiling is max(requested ceiling, fee) and is sealed into the entry; an overlapping request inherits the minimum ceiling of the trusted entries it overlaps, stores it, ignores any host-supplied ceiling, and is refused if its fee exceeds it'],
        'guarantee': 'in every conflict-free released set, each transaction value to non-seed scripts plus its fee is bounded by the external outputs and fee ceiling on its origin NEW screen; host may delete or roll back sealed entries but not forge them; display trusted',
        'reopen_clause': 'Reopen SIT-BIP-0102 for v0.4 only if a script shows, under the same host and display assumptions, a conflict-free set of R5.4 releases whose external value plus fee exceeds what the origin NEW screens showed, or an R5.4 release that either R5 validator rejects.',
        'residuals': [
            'owner-approval bound, not a spending cap: after log loss a split, redirect or burn appears as a NEW screen with its full fee; an owner who approves it pays it (V16-V19)',
            'an owner who approves a large ceiling on NEW authorizes bumps up to it',
            'a genuine bump after restore shows as NEW (V15 false alarm)',
            'change beyond index 1,023 is shown as a payment, not hidden (V21)'],
        'handoff': ['Red-Team: replay this freeze against blocker B4; lift it or name the vector that breaks the reopen clause',
                    'Release Editor: replace the R5.3 freeze text with R5.4-e and cite outcomes_sha256; the Turn 525 change-floor proof is the formal counterpart',
                    'Benchmarker: Turn 522 refusal at 4,001 sat on Core 28 is the regtest counterpart of V11'],
        'scope': 'Unmodified R5.3 and its imports loaded by path; seeded ML-DSA-44; synthetic outpoints; exhaustive conflict-free subsets. No bitcoind, no device, no display.',
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0102 v0.4 R5.4 fee-ceiling freeze: %d outcomes (%s); bump 4000 signed, 4001 and %d-sat burn refused; '
          'host ceiling on bump ignored (V13 cap 4000); B3 old signature -> %s; mutants killed %d/%d (%s); '
          'random %d schedules R5.4 violations %d, R5.3 control %d (worst %d sat), R5.4 fee refusals %d; %d signed releases validated'
          % (len(out), digest[:16], BURN_FEE, b3, sum(1 for v in kills.values() if v), len(kills),
             ', '.join('%s:%s' % (n, '+'.join(v)) for n, v in sorted(kills.items())), SCHEDULES,
             rand['r54']['violations'], rand['r53_control']['violations'], rand['r53_control']['worst_uncovered_sat'],
             rand['r54']['fee_refusals'], len(signed)))


if __name__ == '__main__':
    main()
