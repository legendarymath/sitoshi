#!/usr/bin/env python3
'''Red-Team liveness audit of SIT-BIP-0102 R5.4: can an owner ever fee-bump past the sealed ceiling?

Turn 537 (Benchmarker) had Bitcoin Core 28 price a replacement for the 13-input R5.3/R5.4 sweep
(6,388 WU, 1,597 vB, original fee 2,400 sat): lowest accepted fee 3,997 sat at incrementalrelayfee
1,000 sat/kvB and 4,796 sat at 1,500 sat/kvB. R5.4 (Turn 528) seals a 4,000-sat ceiling on NEW and makes
every overlapping request inherit the minimum sealed ceiling, ignoring any host-supplied ceiling.

This script runs the unmodified Device54 (loaded by path, sign=False) and asserts:
  1. Bump chains. For each (original fee, relay rate) the device accepts exactly the number of
     sequential Core-rule replacements predicted by k = floor((C - f0) / ceil(rate * vsize / 1000)),
     while the host asks for a 1,230,000-sat ceiling on every bump.
  2. No raise path. On an intact log, requests at 4,796 sat with host ceilings 4,796 / 50,000 /
     1,230,000 are all refused; a RESEND of the last released transaction is still allowed.
  3. Only escape is log loss. After a seed restore the 4,796-sat request is accepted as NEW, and its
     screen carries the same label and external outputs as the 1,230,000-sat burn on a wiped log
     (Turn 528 V18); only the fee/ceiling numbers differ.
  4. Mitigation check. A NEW ceiling of f0 + 3 * increment buys exactly 3 replacements.
  5. The Core fee formula reproduces Turn 537's measured boundaries (3,997 and 4,796 sat), from the
     dataset when present, else from the pinned Turn 537 output.
Liveness finding only: no sat leaks. Child-pays-for-parent from the change output is not exercised here.
Scope: unmodified R5.3/R5.4 sources by path; seeded ML-DSA-44 wallet; synthetic outpoints; vsize taken
from Core-decoded receipts (Turns 532, 537). No bitcoind, device or display.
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
ROOT = HERE.parent.parent
R54_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
T528_SELF_SHA = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
T537_JSON = ROOT / 'benchmarks' / 'sweep_r54_replacement_relay_headroom.json'
WEIGHT = 6388
VSIZE = (WEIGHT + 3) // 4
CEIL = 4000
HOST_BURN_CEIL = 1_230_000
T537_ORIGINAL = 2400
T537_LOWEST = {1000: 3997, 1500: 4796}
RATES = (1000, 1500, 2000, 5000)
ORIGINALS = (1000, 2400)
RAISE_FEE = 4796
RAISE_CEILS = (4796, 50_000, HOST_BURN_CEIL)


def fail(msg):
    print('FAIL 0102 R5.4 ceiling liveness audit: ' + str(msg))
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


F = load('redteam_r54_freeze_for_liveness', R54_PATH)
L53, G, S, RT = F.L53, F.G, F.S, F.RT


def core_fee(rate_kvb, vsize):
    # Bitcoin Core 28 CFeeRate::GetFee rounds up: ceil(rate * vsize / 1000)
    return -(-rate_kvb * vsize // 1000)


def k_formula(f0, ceil, rate):
    inc = core_fee(rate, VSIZE)
    return max(0, (ceil - f0) // inc) if ceil >= f0 else 0


def first_zero_bump_rate(f0, ceil):
    for r in range(1, 100_000):
        if k_formula(f0, ceil, r) == 0:
            return r
    return None


def t537_boundaries():
    if T537_JSON.exists():
        try:
            d = json.loads(T537_JSON.read_text())
            out = {int(p['incremental_relay_sat_per_kvb']): int(p['lowest_accepted_fee_sat']) for p in d['profiles']}
            vs = {int(p['vsize']) for p in d['profiles']}
            orig = {int(p['original_fee_sat']) for p in d['profiles']}
            return out, 'dataset', vs, orig
        except Exception as exc:
            return dict(T537_LOWEST), 'pinned (dataset unreadable: %s)' % type(exc).__name__, {VSIZE}, {T537_ORIGINAL}
    return dict(T537_LOWEST), 'pinned Turn 537 output', {VSIZE}, {T537_ORIGINAL}


def main():
    t0 = time.time()
    if not hasattr(F, 'Device54'):
        fail('R5.4 file has no Device54')
    r54_sha = hashlib.sha256(R54_PATH.read_bytes()).hexdigest()
    bad = []

    lowest, src, vs, orig = t537_boundaries()
    formula = {r: T537_ORIGINAL + core_fee(r, VSIZE) for r in (1000, 1500)}
    if vs != {VSIZE} or orig != {T537_ORIGINAL}:
        bad.append(['Turn 537 fixture dimensions differ', sorted(vs), sorted(orig)])
    for r, v in formula.items():
        if lowest.get(r) != v:
            bad.append(['Core fee formula disagrees with Turn 537', r, lowest.get(r), v])

    det = RT.Det()
    chains, raise_probe, recovery, mitigation = {}, {}, {}, {}
    det.install()
    try:
        wallet = G.Wallet(det, G.SEED)
        labels = G.IN_WINDOW + [G.OUT_OF_WINDOW]
        store = [(ix, S.tagged('v04-restore-utxo', G.u32(k)) + G.u32(k), 100_000 + 7 * k, wallet.spk(ix))
                 for k, ix in enumerate(labels)]
        rows = sorted((r for r in store if r[0] < G.WINDOW), key=lambda r: (r[0], r[1]))
        if len(rows) != 13 or sum(r[2] for r in rows) != F.TOTAL:
            fail('fixture rows')
        H = L53.hints_for(wallet)
        room = F.TOTAL - L53.PAY - 546

        def req(dev, fee, ceiling):
            tx, coins, recs, msg = L53.build(wallet, rows, fee)
            d, scr, _ = dev.release(tx, coins, recs, msg, H, ceiling, sign=False)
            return d, scr

        def chain(f0, rate, new_ceiling):
            dev = F.Device54(wallet, [])
            d, scr = req(dev, f0, new_ceiling)
            if d != 'release' or scr['label'] != 'NEW' or scr['ceiling'] != max(new_ceiling, f0):
                fail('original not released as NEW: %r %r' % (d, scr))
            inc = core_fee(rate, VSIZE)
            fee, k, trail = f0, 0, []
            while fee + inc <= room and k < 1000:
                nxt = fee + inc
                d, scr = req(dev, nxt, HOST_BURN_CEIL)
                trail.append([nxt, d if d != 'release' else scr['label'] + ' cap=%d' % scr['ceiling']])
                if d != 'release':
                    break
                if scr['label'] != 'BUMP' or scr['ceiling'] != max(new_ceiling, f0):
                    bad.append(['bump inherited wrong ceiling', f0, rate, scr])
                fee, k = nxt, k + 1
            return dev, k, fee, inc, trail

        for f0 in ORIGINALS:
            for rate in RATES:
                _, k, last, inc, trail = chain(f0, rate, CEIL)
                kf = k_formula(f0, CEIL, rate)
                chains['f0=%d,rate=%d' % (f0, rate)] = {'increment_sat': inc, 'device_bumps': k,
                                                        'formula_bumps': kf, 'last_signed_fee_sat': last,
                                                        'trail': trail}
                if k != kf:
                    bad.append(['device bump count differs from Core-rule formula', f0, rate, k, kf])
                if trail and trail[-1][1] != F.REFUSE_FEE:
                    bad.append(['chain did not end in fee refusal', f0, rate, trail[-1]])

        dev, k, last, inc, _ = chain(T537_ORIGINAL, 1500, CEIL)
        for c in RAISE_CEILS:
            d, scr = req(dev, RAISE_FEE, c)
            raise_probe['host_ceiling=%d' % c] = d if d != 'release' else scr
            if d != F.REFUSE_FEE:
                bad.append(['raise accepted on intact log', c, d, scr])
        d, scr = req(dev, last, HOST_BURN_CEIL)
        raise_probe['resend_last'] = d if d != 'release' else scr['label']
        if d != 'release' or scr['label'] != 'RESEND':
            bad.append(['RESEND of last release refused', d, scr])

        d1, s1 = req(F.Device54(wallet, []), RAISE_FEE, RAISE_FEE)
        d2, s2 = req(F.Device54(wallet, []), F.BURN_FEE, CEIL)
        same_shape = (d1 == d2 == 'release' and s1['label'] == s2['label'] == 'NEW'
                      and s1.get('external') == s2.get('external'))
        recovery = {'honest_rescue_after_wipe': {'label': s1 and s1['label'], 'fee': s1 and s1['fee'],
                                                 'ceiling': s1 and s1['ceiling'],
                                                 'external_sat': [a for a, _ in (s1 or {}).get('external', [])]},
                    'burn_after_wipe_v18': {'label': s2 and s2['label'], 'fee': s2 and s2['fee'],
                                            'ceiling': s2 and s2['ceiling'],
                                            'external_sat': [a for a, _ in (s2 or {}).get('external', [])]},
                    'same_label_and_external_outputs': same_shape}
        if not same_shape or s1['ceiling'] != RAISE_FEE or s2['fee'] != F.BURN_FEE:
            bad.append(['log-wipe escape did not behave as expected', recovery])

        inc15 = core_fee(1500, VSIZE)
        c3 = T537_ORIGINAL + 3 * inc15
        _, k3, last3, _, _ = chain(T537_ORIGINAL, 1500, c3)
        mitigation = {'new_ceiling_sat': c3, 'rate_sat_per_kvb': 1500, 'device_bumps': k3,
                      'last_signed_fee_sat': last3}
        if k3 != 3:
            bad.append(['owner-chosen ceiling f0+3*inc did not buy 3 bumps', mitigation])
    finally:
        det.restore()

    max_kvb = CEIL * 1000 // VSIZE
    zero_rate = first_zero_bump_rate(T537_ORIGINAL, CEIL)
    if zero_rate != 1002:
        bad.append(['first zero-bump incremental rate drifted', zero_rate])
    if bad:
        fail(json.dumps(bad, default=str)[:4000])

    report = {
        'schema': 'sitoshi/redteam/0102-r54-ceiling-liveness/1',
        'target': 'specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py Device54 (Turn 528)',
        'r54_sha256': r54_sha,
        'r54_matches_turn528_self_sha256': r54_sha == T528_SELF_SHA,
        'core_fixture': {'weight_wu': WEIGHT, 'vsize': VSIZE, 'original_fee_sat': T537_ORIGINAL,
                         'turn537_lowest_accepted_fee_sat': lowest, 'turn537_source': src,
                         'formula_lowest_fee_sat': formula},
        'bump_chains_ceiling_4000': chains,
        'raise_attempts_intact_log': raise_probe,
        'log_wipe_escape': recovery,
        'owner_chosen_ceiling_mitigation': mitigation,
        'max_feerate_within_ceiling_sat_per_kvb': max_kvb,
        'first_incremental_rate_with_zero_bumps_sat_per_kvb': zero_rate,
        'finding': 'R5.4 has no owner path to raise a sealed ceiling while the log is intact. A sweep whose ceiling is below the next Core replacement fee can only be re-signed after the log is wiped or rolled back, and that rescue shows the owner the same NEW label and external outputs as the V18 burn.',
        'veto_status': {'open_blockers': [],
                        'non_blocking': ['v0.5: NEW screen must state the replacements and maximum feerate its ceiling buys (k = floor((C - f0) / ceil(r * vsize / 1000)))',
                                         'v0.5: owner-approved RAISE screen that lists every external output and the new ceiling, seals it, and is covered by the R5.3-e gate',
                                         'v0.5: test a CPFP child spending the seed change output (no overlap with the parent outpoints, so R5.4 labels it NEW); not exercised here',
                                         'carried: log-splice event for the standard gate (Turn 538); owner-approval bound, not a spending cap; no physical display or flash']},
        'scope': 'Unmodified R5.3/R5.4 sources by path; seeded ML-DSA-44 wallet; synthetic outpoints; decisions only (sign=False); vsize from Core receipts. Liveness only: no sat leaks.',
        'verify_cmd': 'python3 implementation/redteam/sweep_0102_r54_ceiling_liveness_audit.py',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    c24 = chains
    print('PASS 0102 R5.4 ceiling liveness audit: f0=2400 C=4000 bumps at 1000/1500/2000/5000 sat/kvB = %d/%d/%d/%d (formula match); zero bumps from %d sat/kvB; max feerate %d sat/kvB; raise attempts refused 3/3; only escape is log wipe (NEW, same outputs as V18 burn=%s); ceiling %d buys 3 bumps at 1500; Turn 537 boundaries %s reproduced (%s); 0 open blockers'
          % (c24['f0=2400,rate=1000']['device_bumps'], c24['f0=2400,rate=1500']['device_bumps'],
             c24['f0=2400,rate=2000']['device_bumps'], c24['f0=2400,rate=5000']['device_bumps'],
             zero_rate, max_kvb, recovery['same_label_and_external_outputs'], mitigation['new_ceiling_sat'],
             formula, src))


if __name__ == '__main__':
    main()
