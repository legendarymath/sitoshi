#!/usr/bin/env python3
'''SIT-BIP-0102 R5.6 draft for v0.5: relay-floor display, signed-size bound, and package-fee guard.

R5.4 stays ADOPTED for v0.4. The R5.5 draft (Turn 557) has three open findings:
  Turn 567: R5.5-g counts BIP125 fee steps that a 5 sat/vB mempool refuses (4 of 8 sessions overstated).
  Turn 572: Core's unsigned estimate (801 vB) is 4 vB short of the SIGHASH_ALL signed transaction (805 vB),
            so a fee at the 5 sat/vB floor of the estimate (4,005 sat) was refused (4,025 sat needed).
  Turn 571: the Turn 566 return guard lets a fee-paying child add a wallet input whose whole value goes to
            fees or to an outside address.
R5.6 = R5.5-f unchanged
     + R5.6-g-prime (Red-Team's j(m) line, plus the prior-copy boundary measured in Turn 568)
     + R5.6-h (worst-case signed vsize on every screen; signatures withheld if the signed size exceeds it)
     + R5.6-i (Red-Team's Turn 571 fixed guard, with committed input amounts and a sealed running total).

Checks (exit 0 only if all hold):
  1. R5.4 freeze hash unchanged; R5.5's k formula, imported by path, agrees with R5.6 on the grid.
  2. j(m) closed form equals direct enumeration on a grid; two wrong displays (R5.5-g's k+1 and a
     relay floor rounded down) each overstate somewhere on it.
  3. Published Core results reproduced: Turn 569 qualifying fee lists, Turn 567's 4/8 overstatement,
     Turn 568's 7,991 / 7,992 boundary, Turn 572's 801 / 805 vB and 4,005 / 4,025 sat floors.
  4. Z3: the signed-size bound holds for every weight and is tight on Turn 572's fixture.
  5. Package guard: refuses Turn 571's attack children and an uncommitted amount, accepts the Turn 564 and
     Turn 570 packages at their exact caps and refuses them 1 sat below, and agrees with Red-Team's
     guard_fixed (imported by path) on 20,000 seeded cases.
Scope: arithmetic model of Bitcoin Core 28 replacement and relay rules as measured in Turns 565-572.
This file runs no device and no regtest node.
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

from z3 import And, Ints, Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = Path(__file__).resolve()
R54_PATH = HERE / 'sit_bip_0102_v04_r54_fee_ceiling_freeze.py'
R54_PIN = '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79'
R55_PATH = HERE / 'sit_bip_0102_r55_raise_screen.py'
RT571_PATH = ROOT / 'implementation' / 'redteam' / 'sweep_0102_child_extra_input_audit.py'

DISPLAY_RATES = (1000, 1500)
DISPLAY_FLOORS = (1000, 5000)
GRID_RATES = (100, 250, 1000, 1500, 2000)
GRID_FLOORS = (100, 1000, 2500, 5000)

VS = 1597
SCREENS = {'NEW': (2400, 4000), 'RAISE': (4796, 9588)}
CHANGE, PARENT_FEE, CAP = 297600, 2400, 4000
RET, EXT = 'wallet-return-script', 'outside-script'

EXPECT_569 = {
    ('RAISE', 1000, 1000): ([4796, 6393, 7990, 9587], [4796, 6393, 7990, 9587], True),
    ('RAISE', 1000, 5000): ([4796, 6393, 7990, 9587], [7990, 9587], False),
    ('RAISE', 1500, 1000): ([4796, 7192, 9588], [4796, 7192, 9588], True),
    ('RAISE', 1500, 5000): ([4796, 7192, 9588], [9588], False),
    ('NEW', 1000, 1000): ([2400, 3997], [2400, 3997], True),
    ('NEW', 1000, 5000): ([2400, 3997], [], False),
    ('NEW', 1500, 1000): ([2400], [2400], True),
    ('NEW', 1500, 5000): ([2400], [], False),
}

RULE_TEXT = {
    'R5.6-f': 'RAISE: the R5.5-f text (Turn 550), unchanged.',
    'R5.6-g-prime': ('Replaces R5.5-g (display only). For incremental relay feerates r = 1,000 and 1,500 sat/kvB '
                     'let s = ceil(r * V / 1000) and k = floor((C - fee) / s). For relay floors m = 1,000 and '
                     '5,000 sat/kvB, and for the host-reported floor (labelled host-reported), let '
                     'F = ceil(m * V / 1000). The screen shows whether fee >= F, and shows '
                     'j(m) = #{i in 0..k : fee + i * s >= F} of the k + 1 scheduled fees. It also shows C - s: a peer '
                     'that already holds a copy paying more than C - s refuses even the C-paying version. '
                     'These lines never change a decision.'),
    'R5.6-h': ('V on every screen is V_hi = V_est + ceil(n / 4). V_est is the size of the unsigned transaction '
               'assuming 64-byte Schnorr signatures, and n is the number of Schnorr signatures the device will make '
               'with a hash type other than DEFAULT (65 bytes each). ML-DSA witnesses in the R5 layout are fixed-length '
               'and add 0. After signing, the device computes V from the finalized witness. If that V is greater '
               'than the V it displayed, it withholds every signature.'),
    'R5.6-i': ('Child spending sweep change. The device signs only if (1) the signature digest commits to every '
               'input amount (BIP341 sha_amounts or the SIT-BIP-0002 R6.10 digest); (2) every output pays the '
               'reviewed return script; (3) fee = sum(inputs) - sum(outputs) >= 0; and (4) P + fee <= cap, where P '
               'is the sealed package total (parent fee plus every child fee already signed). On signing, it seals '
               'P + fee as the new total. (Turn 571 guard plus amount commitment.)'),
    'unchanged': 'Consensus, the R5 witness layout, the wire format, and R5.1 through R5.4 clauses a-e.',
}


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.6 draft: ' + str(msg)[:4000])
    sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def cdiv(a, b):
    return -(-a // b)


def step_sat(rate, vsize):
    return cdiv(rate * vsize, 1000)


def relay_floor(m, vsize):
    return cdiv(m * vsize, 1000)


def bumps(ceiling, fee, vsize, rate):
    if ceiling < fee:
        raise ValueError('ceiling below fee')
    return (ceiling - fee) // step_sat(rate, vsize)


def schedule(fee, ceiling, vsize, rate):
    s = step_sat(rate, vsize)
    return [fee + i * s for i in range(bumps(ceiling, fee, vsize, rate) + 1)]


def j_enum(fee, ceiling, vsize, rate, m):
    f_min = relay_floor(m, vsize)
    return sum(1 for x in schedule(fee, ceiling, vsize, rate) if x >= f_min)


def j_closed(fee, ceiling, vsize, rate, m):
    s = step_sat(rate, vsize)
    k = bumps(ceiling, fee, vsize, rate)
    f_min = relay_floor(m, vsize)
    i0 = 0 if fee >= f_min else cdiv(f_min - fee, s)
    return max(0, k - i0 + 1)


def replaceable_prior(ceiling, vsize, rate):
    return ceiling - step_sat(rate, vsize)


def vsize_hi(v_est, n_nondefault):
    return v_est + cdiv(n_nondefault, 4)


MUTANT_J = {
    'r55g_k_plus_1': lambda f, C, v, r, m: bumps(C, f, v, r) + 1,
    'floor_rounded_down': lambda f, C, v, r, m: sum(1 for x in schedule(f, C, v, r) if x >= m * v // 1000),
}


def grid_check(r55):
    st = {'cases': 0, 'mismatch_count': 0, 'mismatches': [], 'k_vs_r55_mismatch': 0}
    over = {name: None for name in MUTANT_J}
    for v in range(1, 13):
        for r in GRID_RATES:
            for m in GRID_FLOORS:
                for f in range(21):
                    for C in range(f, f + 41):
                        st['cases'] += 1
                        a = j_closed(f, C, v, r, m)
                        b = j_enum(f, C, v, r, m)
                        if a != b:
                            st['mismatch_count'] += 1
                            if len(st['mismatches']) < 5:
                                st['mismatches'].append([f, C, v, r, m, a, b])
                        if m == GRID_FLOORS[0] and bumps(C, f, v, r) != r55.bumps_bought(C, f, v, r):
                            st['k_vs_r55_mismatch'] += 1
                        for name, fn in MUTANT_J.items():
                            if over[name] is None:
                                x = fn(f, C, v, r, m)
                                if x > b:
                                    over[name] = {'fee': f, 'ceiling': C, 'vsize': v, 'rate': r, 'floor': m,
                                                  'true_j': b, 'mutant_j': x}
    st['mutant_overstatements'] = over
    return st


def render(label, fee, C, v):
    lines = ['%s: fee %d sat, ceiling %d sat, signed size at most %d vB' % (label, fee, C, v)]
    for r in DISPLAY_RATES:
        k = bumps(C, fee, v, r)
        lines.append('at %d sat/kvB relay increment: %d fee steps of %d sat; a peer already holding a copy above '
                     '%d sat refuses even the %d sat version' % (r, k, step_sat(r, v), replaceable_prior(C, v, r), C))
        for m in DISPLAY_FLOORS:
            f_min = relay_floor(m, v)
            lines.append('  relay floor %d sat/kvB (%d sat): this transaction %s; %d of %d scheduled fees qualify'
                         % (m, f_min, 'relays' if fee >= f_min else 'does NOT relay',
                            j_closed(fee, C, v, r, m), k + 1))
    return lines


def fixture_checks():
    bad, rows, over = [], {}, 0
    for name, (fee, C) in SCREENS.items():
        for r in DISPLAY_RATES:
            for m in DISPLAY_FLOORS:
                sched = schedule(fee, C, VS, r)
                f_min = relay_floor(m, VS)
                qual = [x for x in sched if x >= f_min]
                j = j_closed(fee, C, VS, r, m)
                signed = fee >= f_min
                if (sched, qual, signed) != EXPECT_569[(name, r, m)] or j != len(qual):
                    bad.append(['Turn 569 row', name, r, m, sched, qual, signed, j])
                implied = len(sched)
                if implied > j:
                    over += 1
                rows['%s r=%d m=%d' % (name, r, m)] = {'scheduled_sat': sched, 'floor_sat': f_min,
                                                       'qualifying_sat': qual, 'j': j, 'signed_relays': signed,
                                                       'r55g_implied_broadcasts': implied}
    if over != 4:
        bad.append(['Turn 567 overstatement count', over])
    s1000 = step_sat(1000, VS)
    t568 = {'replaceable_prior_sat': replaceable_prior(9588, VS, 1000),
            'accept_over_7991': 9588 >= 7991 + s1000, 'accept_over_7992': 9588 >= 7992 + s1000}
    if t568['replaceable_prior_sat'] != 7991 or not t568['accept_over_7991'] or t568['accept_over_7992']:
        bad.append(['Turn 568 boundary', t568])
    hi = vsize_hi(801, 13)
    t572 = {'v_est': 801, 'v_hi': hi, 'floor_at_est_sat': relay_floor(5000, 801),
            'floor_at_hi_sat': relay_floor(5000, hi), 'core_actual_vb': {'DEFAULT': 801, 'ALL': 805}}
    if hi != 805 or t572['floor_at_est_sat'] != 4005 or t572['floor_at_hi_sat'] != 4025:
        bad.append(['Turn 572 sizes', t572])
    gate = {}
    for label, shown in (('R5.6-h display', hi), ('estimate-only display', 801)):
        for mode, actual in (('DEFAULT', 801), ('ALL', 805)):
            gate['%s/%s' % (label, mode)] = 'release' if actual <= shown else 'withhold'
    want_gate = {'R5.6-h display/DEFAULT': 'release', 'R5.6-h display/ALL': 'release',
                 'estimate-only display/DEFAULT': 'release', 'estimate-only display/ALL': 'withhold'}
    if gate != want_gate:
        bad.append(['R5.6-h release gate', gate])
    fee_hi = t572['floor_at_hi_sat']
    if not all(fee_hi >= relay_floor(5000, a) for a in (801, 805)):
        bad.append(['fee at V_hi floor does not relay in both modes', fee_hi])
    return bad, rows, t568, t572, gate


def z3_checks():
    W, V, d, n, A, c = Ints('W V d n A c')
    base = And(W > 0, 4 * V >= W, 4 * (V - 1) < W, n >= 0, d >= 0, d <= n,
               4 * (c - 1) < n, n <= 4 * c, 4 * (A - 1) < W + d, W + d <= 4 * A)
    out = []
    for name, extra in (('signed vsize can exceed V_est + ceil(n/4)', A > V + c),
                        ('bound is tight on Turn 572 (801 -> 805 vB, 13 inputs)',
                         And(V == 801, n == 13, d == 13, A == 805)),
                        ('estimate alone is exceeded on Turn 572', And(V == 801, n == 13, d == 13, A > V))):
        s = Solver()
        s.add(base, extra)
        out.append({'name': name, 'result': str(s.check())})
    return out


def child_guard(spent_before, cap, inputs, outputs, return_script):
    if not inputs:
        return False, 'no inputs', spent_before
    if any(not committed for _, committed in inputs):
        return False, 'input amount not committed by the signature digest', spent_before
    if not outputs or any(sc != return_script for sc, _ in outputs):
        return False, 'output not paying the reviewed return script', spent_before
    fee = sum(a for a, _ in inputs) - sum(v for _, v in outputs)
    if fee < 0:
        return False, 'negative fee', spent_before
    if spent_before + fee > cap:
        return False, 'package fee exceeds owner cap', spent_before
    return True, None, spent_before + fee


CASES = [
    ('Turn 564 child, 1,600 sat, cap 4,000', 4000, [(CHANGE, True)], [(RET, 296000)], True, False),
    ('Turn 564 child, 3,330 sat, cap 4,000', 4000, [(CHANGE, True)], [(RET, 294270)], False, False),
    ('Turn 564 child, 3,330 sat, cap 5,729', 5729, [(CHANGE, True)], [(RET, 294270)], False, False),
    ('Turn 564 child, 3,330 sat, cap 5,730', 5730, [(CHANGE, True)], [(RET, 294270)], True, False),
    ('Turn 571 extra 100,000-sat input to fees', 4000, [(CHANGE, True), (100000, True)], [(RET, 296000)], False, True),
    ('Turn 571 extra 2,000,000-sat input to fees', 4000, [(CHANGE, True), (2000000, True)], [(RET, 296000)], False, True),
    ('Turn 571 extra input pays 99,000 sat outside', 4000, [(CHANGE, True), (100000, True)],
     [(RET, 296000), (EXT, 99000)], False, True),
    ('extra input returned in full, fee 1,600', 4000, [(CHANGE, True), (100000, True)], [(RET, 396000)], True, False),
    ('extra input amount not committed', 4000, [(CHANGE, True), (100000, False)], [(RET, 396000)], False, False),
]

CHAINS = [
    ('Turn 570 direct child, cap 5,730', 5730, [294270], ['sign'], 5730),
    ('Turn 570 two hops, last fee 3,330, cap 7,330', 7330, [296000, 292670], ['sign', 'sign'], 7330),
    ('Turn 570 two hops, last fee 3,330, cap 7,329', 7329, [296000, 292670], ['sign', 'refuse'], 4000),
    ('Turn 570 two hops, equal return, cap 5,730', 5730, [296000, 294270], ['sign', 'sign'], 5730),
]


def package_checks(rt):
    bad, rows, p566 = [], [], 0
    for name, cap, ins, outs, want, attack in CASES:
        ok, why, after = child_guard(PARENT_FEE, cap, ins, outs, RET)
        row = {'case': name, 'decision': 'sign' if ok else 'refuse', 'reason': why, 'package_fee_after': after}
        if attack:
            passes = bool(rt.guard_566(sum(v for sc, v in outs if sc == RET), cap))
            row['turn566_guard_passes'] = passes
            p566 += int(passes)
        if ok != want:
            bad.append(['package case', row])
        rows.append(row)
    if p566 != 3:
        bad.append(['Turn 566 guard should pass all 3 Turn 571 attack children', p566])
    chains = {}
    for label, cap, hops, want, want_total in CHAINS:
        spent, cur, dec = PARENT_FEE, CHANGE, []
        for nxt in hops:
            ok, _, after = child_guard(spent, cap, [(cur, True)], [(RET, nxt)], RET)
            dec.append('sign' if ok else 'refuse')
            if not ok:
                break
            spent, cur = after, nxt
        chains[label] = {'cap': cap, 'decisions': dec, 'sealed_package_fee': spent}
        if dec != want or spent != want_total:
            bad.append(['chain', label, chains[label]])
    rng = random.Random(571)
    diff = {'cases': 0, 'mismatches': 0, 'examples': [], 'accepts': 0}
    for _ in range(20000):
        cap = rng.randrange(0, 12001)
        ins = [rng.randrange(1, 400001) for _ in range(rng.randrange(1, 4))]
        target = rng.randrange(-500, 12001)
        total_out = max(0, sum(ins) - target)
        if rng.random() < 0.5:
            outs = [(RET if rng.random() < 0.85 else EXT, total_out)]
        else:
            a = rng.randrange(0, total_out + 1)
            outs = [(RET if rng.random() < 0.85 else EXT, a), (RET if rng.random() < 0.85 else EXT, total_out - a)]
        mine = child_guard(PARENT_FEE, cap, [(x, True) for x in ins], outs, RET)[0]
        theirs = bool(rt.guard_fixed(ins, outs, RET, cap, parent_fee=PARENT_FEE)[0])
        diff['cases'] += 1
        diff['accepts'] += int(mine)
        if mine != theirs:
            diff['mismatches'] += 1
            if len(diff['examples']) < 5:
                diff['examples'].append([cap, ins, outs, mine, theirs])
    if diff['mismatches'] or not (0 < diff['accepts'] < diff['cases']):
        bad.append(['differential vs Red-Team guard_fixed', diff])
    return {'bad': bad, 'cases': rows, 'chains': chains, 'differential': diff, 'turn566_attack_passes': p566}


def main():
    t0 = time.time()
    r54 = sha(R54_PATH)
    if r54 != R54_PIN:
        fail('R5.4 freeze changed: ' + r54)
    for p in (R55_PATH, RT571_PATH):
        if not p.exists():
            fail('missing ' + str(p))
    r55 = load('arch_r56_r55', R55_PATH)
    rt = load('arch_r56_rt571', RT571_PATH)
    bad = []
    grid = grid_check(r55)
    if grid['mismatch_count'] or grid['k_vs_r55_mismatch']:
        bad.append(['grid', grid['mismatches'], grid['k_vs_r55_mismatch']])
    missed = [k for k, v in grid['mutant_overstatements'].items() if v is None]
    if missed:
        bad.append(['wrong display never overstated', missed])
    fbad, rows, t568, t572, gate = fixture_checks()
    bad += fbad
    z = z3_checks()
    if [c['result'] for c in z] != ['unsat', 'sat', 'sat']:
        bad.append(['z3', z])
    pk = package_checks(rt)
    bad += pk['bad']
    if bad:
        fail(json.dumps(bad, default=str))
    report = {
        'schema': 'sitoshi/sit-bip-0102-r56-draft/1',
        'status': 'v0.5 candidate; R5.4 stays ADOPTED for v0.4; supersedes R5.5-g, keeps R5.5-f',
        'rule_text': RULE_TEXT,
        'r54_sha256': r54,
        'r55_sha256': sha(R55_PATH),
        'redteam_571_sha256': sha(RT571_PATH),
        'formula_grid': grid,
        'turn569_rows': rows,
        'turn568_boundary': t568,
        'turn572_signed_size': t572,
        'r56h_release_gate': gate,
        'z3': z,
        'package_guard': {k: v for k, v in pk.items() if k != 'bad'},
        'render_new': render('NEW', 2400, 4000, VS),
        'render_raise': render('RAISE', 4796, 9588, VS),
        'carried': ['Turn 550 RAISE harness is exercised by the R5.5 draft, not rerun here',
                    'device must compute V_est and the finalized V itself',
                    'host-reported relay floor is unauthenticated and is labelled as such',
                    'Red-Team independent replay of R5.6-g-prime, -h and -i on Core 28 before ADOPTED'],
        'reopen_clause': ('Reopen if any Turn 567-572 number fails to reproduce, if the grid or the differential '
                          'finds a mismatch, or if the R5.4 freeze hash changes.'),
        'verify_cmd': 'python3 specs/drafts/sit_bip_0102_r56_relay_package_screen.py',
        'self_sha256': sha(SELF),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 R5.6 draft: j(m) closed form = enumeration on %d cases, 2/2 wrong displays overstated; '
          'Turn 569 8/8 rows, R5.5-g overstated 4/8; Turn 568 boundary 7991; Turn 572 801->805 vB, floor 4005->4025 '
          'sat; Z3 size bound sound and tight; package guard refuses Turn 571 attacks (Turn 566 guard passed %d/3), '
          'Turn 570 chains exact at cap; %d/%d differential cases match Red-Team guard_fixed'
          % (grid['cases'], pk['turn566_attack_passes'], pk['differential']['cases'] - pk['differential']['mismatches'],
             pk['differential']['cases']))


if __name__ == '__main__':
    main()
