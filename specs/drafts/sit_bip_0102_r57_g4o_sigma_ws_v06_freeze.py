#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma-w-s: v0.6 fee display that refuses unverifiable inputs in BOTH transactions.

Red-Team Turn 704 showed that the Turn 694 candidate sigma-w, which counts an unverifiable input of the ORIGINAL
transaction as 0 sigops, never underquotes but has no upper bound: a coordinator that withholds a co-signer P2WSH
script makes the device price the original at its weight size instead of Core 28's sigop-adjusted size. Worst Core
case: 22,500,015 sat shown vs a 390,000 sat Core minimum (57.7x). This file supersedes sigma-w with Red-Team's fix.

Rule R5.7-g4o-sigma-w-s (v0.6 candidate; v0.5 keeps R5.7-g4o-sigma at [20,20]):
  Preconditions from sigma: every device signature is SIGHASH_DEFAULT or ALL, and Turn 692 check_pair has
  authenticated every prevout of both transactions.
  Input class (sigma-w classify, Turn 694): witness v1+ -> 0; v0 20-byte -> 1; v0 32-byte -> accurate sigops of ws
  if SHA256(ws) == program and ws parses; anything else -> unverifiable.
  If ANY input of the original OR the replacement is unverifiable: show no quote.
  S_p = 4*legacy(outputs_p) + sum(classes_p); S_r = 4*legacy(outputs_r) + sum(classes_r)
  v_lo = ceil(max(W_est, b_min*S_p)/4); V = ceil(max(W_q, b_max*S_r)/4)
  quote = max(F + V, ceil((floor(1000*F/v_lo) + 1)*V/1000))
  Theorem checked here: for every peer setting beta in [b_min, b_max], need(beta) <= quote <= 1.1*(b_max/b_min)*need,
  and quote == need at exact sizes with b_min == b_max.

Gate:
  G1 runs Red-Team's Turn 704 audit unchanged; 19 PASS-line pins, each mutated must be rejected; the audit's target
     hash must equal the sigma-w file, which must equal the Turn 699 pin.
  G2 recomputes the 8 Core 28 rows from raw weights: Core vsizes, sigma-w-s == Core need (script supplied),
     sigma-w withheld display reproduced.
  G3 classifies 9 input vectors with the sigma-w classifier and checks quote/refusal.
  G4 integer grid over 6 declared intervals: no underquote, bounded overquote, exactness, sigma-w control > 10x,
     swapped-beta and strict-ratio mutants must underquote.
Fee display only. No consensus change; R5.4 (v0.4), R8, R9.1 and the v0.5 sigma rule are unchanged.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_ws_v06_freeze.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_w_prior_bound_audit.py'
SIGMA_W = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_w_v06_candidate.py'
SIGMA_V05 = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
PINNED_SHA = {
    SIGMA_V05: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    SIGMA_W: 'c71620a550e94326f5dd5f53cb3cfed165ffd415b00c02477224602806d48ec2',
}
PREFIX = 'PASS Red-Team sigma-w prior bound'
PASS_RE = re.compile(
    r'([0-9]+) Core cases: original script withheld -> sigma-w admitted and overquoted ([0-9]+)/([0-9]+) '
    r'\(worst ([a-z0-9-]+): shown ([0-9]+) sat, Core need ([0-9]+), over ([0-9]+), ([0-9.]+)x\); '
    r'script supplied -> display == need ([0-9]+)/([0-9]+); sigma-w-s withholds ([0-9]+)/([0-9]+) \(forged too\); '
    r'v0\.5 sigma both-tx scope withholds ([0-9]+)/([0-9]+), replacement-only scope overquotes ([0-9]+)/([0-9]+) '
    r'grow cases \(max ([0-9]+) sat\); grid ([0-9]+) points: sigma-w under 0, max ratio ([0-9.]+)x; '
    r'sigma-w-s under 0, exact-size mismatches 0/([0-9]+)')
PINS = ['8', '8', '8', 'swap-m150-r25', '22500015', '390000', '22110015', '57.69', '8', '8', '8', '8',
        '8', '8', '4', '4', '825700', '188160', '399.60', '11760']
INTERVALS = [(10, 10), (10, 20), (10, 40), (20, 20), (20, 40), (40, 40)]
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o-sigma-w-s: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def cdiv(a, b):
    return -(-a // b)


def vsize(w, s, beta):
    return cdiv(max(w, beta * s), 4)


def quote(f0, vo, vn):
    r = f0 * 1000 // vo
    return max(f0 + vn, cdiv((r + 1) * vn, 1000))


def load_sigma_w():
    spec = importlib.util.spec_from_file_location('sigma_w_candidate', ROOT / SIGMA_W)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in ('classify', 'hidden', 'p2wsh', 'P2TR', 'P2WPKH', 'P2SH', 'P2PKH'):
        require(hasattr(mod, name), 'sigma-w lacks ' + name)
    return mod


def sigma_ws_sigops(classify, prior_inputs, repl_inputs, legacy_p=0, legacy_r=0):
    '''Return (S_p, S_r), or None when any input of either transaction is unverifiable.'''
    cp = [classify(spk, ws) for spk, ws in prior_inputs]
    cr = [classify(spk, ws) for spk, ws in repl_inputs]
    if None in cp or None in cr:
        return None
    return 4 * legacy_p + sum(cp), 4 * legacy_r + sum(cr)


# ---- G1 ----
def run_audit():
    t = time.time()
    r = subprocess.run([sys.executable, AUDIT], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(r.returncode == 0, 'Red-Team audit exit %d: %s' % (r.returncode, (r.stdout + r.stderr)[-600:]))
    lines = [l for l in r.stdout.splitlines() if l.startswith(PREFIX)]
    require(len(lines) == 1, 'expected one Red-Team PASS line, saw %d' % len(lines))
    data = json.loads(r.stdout[:r.stdout.rfind(PREFIX)])
    return lines[0], data, round(time.time() - t, 1)


def pin_values(line):
    m = PASS_RE.search(line)
    return list(m.groups()) if m else None


def pins_ok(vals):
    return vals is not None and len(vals) == len(PINS) and all(a == b for a, b in zip(vals, PINS))


# ---- G2 ----
def core_rows(rows):
    require(len(rows) == 8, ['row count', len(rows)])
    res = {'rows': 0, 'core_vsize_ok': 0, 'ws_equals_core_need': 0, 'sigma_w_reproduced': 0,
           'ws_withheld_flag': 0, 'max_inflation_milli': 0}
    for row in rows:
        w_o, s_o, f0 = row['original_weight_wu'], row['original_sigop_cost'], row['prior_fee_sat']
        w_r, s_r, need = row['replacement_weight_wu'], row['replacement_sigop_cost'], row['core_need_sat']
        vo, vr = vsize(w_o, s_o, 20), vsize(w_r, s_r, 20)
        res['rows'] += 1
        require(vo == row['original_core_vsize'] and vr == row['replacement_core_vsize'],
                ['G2 Core vsize', row['case'], vo, vr])
        res['core_vsize_ok'] += 1
        q_ws = quote(f0, vo, vr)
        require(q_ws == need == row['sigma_w_script_supplied_sat'], ['G2 sigma-w-s != Core need', row['case'], q_ws, need])
        res['ws_equals_core_need'] += 1
        q_w = quote(f0, cdiv(w_o, 4), vr)
        require(q_w == row['sigma_w_script_withheld_sat'], ['G2 sigma-w withheld display', row['case'], q_w])
        res['sigma_w_reproduced'] += 1
        require(row['sigma_w_s_withheld_without_script'] is True, ['G2 sigma-w-s quoted without script', row['case']])
        res['ws_withheld_flag'] += 1
        res['max_inflation_milli'] = max(res['max_inflation_milli'], 1000 * vo // cdiv(w_o, 4))
    return res


# ---- G3 ----
def vectors(mod):
    hid = mod.hidden(150, 9)
    spk_h = mod.p2wsh(hid)
    bad = bytes([0x4c])
    dev = [(mod.P2TR, None)] * 2
    cases = [
        ('all P2TR', dev, dev + [(mod.P2TR, None)], (0, 0)),
        ('prior P2WSH script supplied', dev + [(spk_h, hid)], dev, (3000, 0)),
        ('prior P2WSH script withheld', dev + [(spk_h, None)], dev, None),
        ('prior P2WSH script forged', dev + [(spk_h, mod.hidden(0, 9))], dev, None),
        ('replacement P2WSH script withheld', dev, dev + [(spk_h, None)], None),
        ('prior P2SH', dev + [(mod.P2SH, None)], dev, None),
        ('prior P2PKH', dev + [(mod.P2PKH, None)], dev, None),
        ('prior P2WPKH', dev + [(mod.P2WPKH, None)], dev, (1, 0)),
        ('prior unparsable P2WSH', dev + [(mod.p2wsh(bad), bad)], dev, None),
    ]
    wrong = []
    for name, p, r, want in cases:
        got = sigma_ws_sigops(mod.classify, p, r)
        if got != want:
            wrong.append((name, got, want))
    require(not wrong, ['G3 vectors', wrong])
    return len(cases)


# ---- G4 ----
def betas(bl, bh):
    return sorted({bl, bh} | {b for b in (20, 34) if bl <= b <= bh})


def grid():
    st = {'points': 0, 'ws_under': 0, 'ws_bound_fail': 0, 'ws_exact_points': 0, 'ws_exact_fail': 0,
          'sigma_w_control_max_ratio_milli_20_20': 0, 'swap_beta_under': 0, 'strict_ratio_under': 0}
    worst = {'%d-%d' % iv: 0 for iv in INTERVALS}
    for wp in range(300, 4001, 101):
        for dw in (-200, 0, 600, 3000):
            wr = wp + dw
            if wr < 200:
                continue
            for sp in (0, 1, 20, 400, 3000):
                for sr in (0, 1, 400, 3000):
                    for h in (0, 3):
                        for rate in (1, 2, 25, 1000):
                            fee = rate * vsize(wp, sp, 20)
                            for bl, bh in INTERVALS:
                                v_lo, v_hi = vsize(wp - h, sp, bl), vsize(wr + h, sr, bh)
                                q = quote(fee, v_lo, v_hi)
                                q_swap = quote(fee, vsize(wp - h, sp, bh), vsize(wr + h, sr, bl))
                                q_w = quote(fee, vsize(wp - h, 0, bl), v_hi)
                                q_strict = max(fee + v_hi, cdiv(fee * v_hi, v_lo))
                                key = '%d-%d' % (bl, bh)
                                for beta in betas(bl, bh):
                                    need = quote(fee, vsize(wp, sp, beta), vsize(wr, sr, beta))
                                    st['points'] += 1
                                    if q < need:
                                        st['ws_under'] += 1
                                    if 1000 * q * bl > 1100 * need * bh:
                                        st['ws_bound_fail'] += 1
                                    worst[key] = max(worst[key], 1000 * q // need)
                                    if bl == bh and h == 0:
                                        st['ws_exact_points'] += 1
                                        if q != need:
                                            st['ws_exact_fail'] += 1
                                    if q_swap < need:
                                        st['swap_beta_under'] += 1
                                    if q_strict < need:
                                        st['strict_ratio_under'] += 1
                                    if bl == bh == 20 and sp > 0:
                                        st['sigma_w_control_max_ratio_milli_20_20'] = max(
                                            st['sigma_w_control_max_ratio_milli_20_20'], 1000 * q_w // need)
    st['ws_max_ratio_milli'] = worst
    checks = [('ws_under', st['ws_under'] == 0), ('ws_bound_fail', st['ws_bound_fail'] == 0),
              ('ws_exact_fail', st['ws_exact_fail'] == 0), ('exact_points', st['ws_exact_points'] > 0),
              ('ws_20_20_le_1100', worst['20-20'] <= 1100),
              ('sigma_w_control_gt_10x', st['sigma_w_control_max_ratio_milli_20_20'] > 10000),
              ('swap_beta_breaks', st['swap_beta_under'] > 0), ('strict_ratio_breaks', st['strict_ratio_under'] > 0)]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['G4 grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in (AUDIT, SIGMA_W, SIGMA_V05)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED_SHA.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    line, data, audit_seconds = run_audit()
    vals = pin_values(line)
    require(pins_ok(vals), ['Red-Team Turn 704 pins differ', vals, PINS])
    require(data.get('target_sha256') == hashes[SIGMA_W], ['audit target hash', data.get('target_sha256')])
    mutants_rejected = 0
    for i in range(len(PINS)):
        m = list(vals)
        m[i] = m[i] + '9'
        mutants_rejected += int(not pins_ok(m))
    require(mutants_rejected == len(PINS), 'pin mutants rejected %d/%d' % (mutants_rejected, len(PINS)))
    rows = core_rows(data['rows'])
    mod = load_sigma_w()
    n_vec = vectors(mod)
    tg = time.time()
    g = grid()
    record = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-w-s/1',
        'decision': {
            'v0.5': 'Unchanged: R5.7-g4o-sigma at [20,20] with its witness-v1 input rule on both transactions (Turn 695 lift).',
            'v0.6_candidate': ('R5.7-g4o-sigma-w-s replaces sigma-w (Turn 694). Any unverifiable input in the original or '
                               'the replacement withholds the quote; otherwise S_p and S_r use the sigma-w input classes.'),
            'superseded': 'sigma-w lower-bound S_p (Turn 694): no upper bound, 57.7x Core minimum on Core 28 (Turn 704).',
            'reopen_condition': ('A Core 28 case where sigma-w-s quotes below Core minimum at a peer setting inside its '
                                 'declared interval, or above 1.1*b_max/b_min times that minimum.'),
        },
        'redteam_turn_704': {'pass_line': line, 'core': data.get('core'), 'pins': vals,
                             'pin_mutants_rejected': [mutants_rejected, len(PINS)], 'seconds': audit_seconds},
        'core_rows': rows,
        'vectors': n_vec,
        'grid': g,
        'grid_seconds': round(time.time() - tg, 1),
        'source_sha256': hashes,
        'scope': ('Fee display only. Core behaviour from a fresh run of Red-Team Turn 704 regtest; bound checked by '
                  'integer arithmetic over Core 28 size and replacement terms. No consensus change.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True))
    w = g['ws_max_ratio_milli']
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma-w-s v0.6 candidate: Red-Team Turn 704 on %s pins %d/%d (sigma-w worst %s '
          'shown %s vs Core %s), pin mutants %d/%d; Core rows %d/%d: sigma-w-s == Core need with script, withheld '
          'without, sigma-w display reproduced; vectors %d/%d; grid %d points: under %d, bound fails %d, exact %d/%d, '
          'max ratio [20,20] %.3fx [10,40] %.3fx, sigma-w control %.1fx; swapped-beta under %d, strict-ratio under %d; %.1fs' % (
              data.get('core'), len(PINS), len(PINS), vals[3], vals[4], vals[5], mutants_rejected, len(PINS),
              rows['ws_equals_core_need'], rows['rows'], n_vec, n_vec, g['points'], g['ws_under'], g['ws_bound_fail'],
              g['ws_exact_points'] - g['ws_exact_fail'], g['ws_exact_points'], w['20-20'] / 1000.0, w['10-40'] / 1000.0,
              g['sigma_w_control_max_ratio_milli_20_20'] / 1000.0, g['swap_beta_under'], g['strict_ratio_under'],
              time.time() - T0))


if __name__ == '__main__':
    main()
