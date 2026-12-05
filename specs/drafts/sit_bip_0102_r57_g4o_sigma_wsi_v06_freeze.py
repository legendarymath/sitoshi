#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma-ws-i: v0.6 sweep fee display that declares the replacement increment it assumes.

Red-Team Turn 710 showed that frozen v0.5 sigma hardcodes Core 28's default -incrementalrelayfee of 1,000 sat/kvB
while its label names only -bytespersigop. On Core 28 regtest a peer at 3,000 sat/kvB refused sigma's 845-sat quote
(Core minimum 1,183) and a peer at 1,500 refused 2 of 4 quotes. A peer at 100 sat/kvB (Core 30's default) admitted
all four, overpaid by 0..152 sat.

Decision:
  v0.5  sigma is unchanged (sha256 2f1ceae9...). Its release label states the bound it already assumes: valid for
        peers with -incrementalrelayfee <= 1,000 sat/kvB and -minrelaytxfee <= 1,000 sat/kvB (Core 28 defaults).
  v0.6  R5.7-g4o-sigma-ws-i = sigma-w-s (Turn 712) plus a declared increment ceiling i_max >= 1,000 sat/kvB.
        Label (b_min, b_max, i_max): valid for peers with -bytespersigop in [b_min, b_max],
        -incrementalrelayfee <= i_max and -minrelaytxfee <= i_max.
        Preconditions and input classes exactly as sigma-w-s: any unverifiable input of either transaction -> no quote.
        quote = max(ceil(i_max*V/1000), F + ceil(i_max*V/1000), ceil((floor(1000*F/v_lo) + 1)*V/1000))
        with v_lo and V from sigma-w-s. The first term is redundant for i_max >= 1000; i_max = 1000 is sigma-w-s.

Gate:
  G1 runs Red-Team's Turn 710 audit unchanged; 16 PASS-line pins, each mutated must be rejected; the audit's target
     hash must equal the v0.5 sigma pin.
  G2 recomputes all 16 Core 28 rows: Core minimum = model; i_max=1000 reproduces sigma and i_max=3000 the audit's
     sigma-i display 16/16; for i_max in {1000,1500,3000} every covered row is admitted and the node whose increment
     equals i_max is quoted exactly.
  G3 replays sigma-w-s's 9 input vectors and classifies every row's P2TR inputs as 0 sigops.
  G4 integer grid over beta intervals, peer increments and relay floors: no underquote inside the label; i_max=1000
     equals sigma-w-s; ws-i <= sigma-w-s + ceil((i_max-1000)*V/1000); at exact sizes the overpayment is at most
     ceil(i_max*V/1000) - ceil(min(i,m)*V/1000) and 0 at the declared ceiling; v0.5 sigma above 1000, floor-rounded
     increments and swapped betas must underquote somewhere.
Fee display only. No consensus change; R5.4 (v0.4), R8 and R9.1 are unchanged.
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
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsi_v06_freeze.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_incremental_relay_audit.py'
WS = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_ws_v06_freeze.py'
SIGMA_W = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_w_v06_candidate.py'
SIGMA_V05 = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
PINNED_SHA = {
    SIGMA_V05: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    SIGMA_W: 'c71620a550e94326f5dd5f53cb3cfed165ffd415b00c02477224602806d48ec2',
    WS: 'c40693501ab4ab27b28d2b41b5a1f292263b48388f667f6fa3f56860b1f52ea7',
}
PREFIX = 'PASS Red-Team sigma incremental-relay audit'
PASS_RE = re.compile(
    r'16 Core cases, Core minimum = need_i 16/16; sigma display admitted ([0-9]+)/4 at 100 '
    r'\(over (-?[0-9]+)\.\.(-?[0-9]+) sat\), exact ([0-9]+)/4 at 1000, refused ([0-9]+)/4 at 1500 and '
    r'([0-9]+)/4 at 3000 \(worst ([a-z0-9-]+): shown ([0-9]+), Core ([0-9]+)\); sigma-i\(3000\) admitted 16/16, '
    r'exact 4/4 on the 3000 node; minrelay (\{[^}]*\}); grid ([0-9]+) points: sigma = need_i\(1000\) '
    r'([0-9]+)/([0-9]+), under at i<=1000 0, under above 1000 ([0-9]+) \(max ([0-9]+) sat\), '
    r'sigma-i under inside 0, floor-rounding under ([0-9]+)')
PINS = ['4', '0', '152', '4', '2', '3', 'i3000-same-r4', '845', '1183',
        '{"100": 1000, "1000": 1000, "1500": 1500, "3000": 3000}', '39750', '2650', '2650', '18112', '47820', '1764']
IMAXES = (1000, 1500, 3000)
PEER_I = (0, 100, 500, 1000, 1500, 2000, 3000)
INTERVALS = [(10, 10), (10, 20), (10, 40), (20, 20), (20, 40), (40, 40)]
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o-sigma-ws-i: ' + json.dumps(msg, default=str)[:1500])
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


def need_i(f, v, vn, incr, minrelay):
    '''Core 28 single-conflict replacement minimum (sat) at a peer increment and relay floor (sat/kvB).'''
    q = (1000 * f) // v
    return max(cdiv(minrelay * vn, 1000), f + cdiv(incr * vn, 1000), cdiv((q + 1) * vn, 1000))


def quote_wsi(f, v_lo, v_hi, i_max):
    '''R5.7-g4o-sigma-ws-i quote. i_max >= 1000 sat/kvB; the label bounds the peer relay floor by i_max too.'''
    return need_i(f, v_lo, v_hi, i_max, i_max)


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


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
    require(len(rows) == 16, ['row count', len(rows)])
    res = {'rows': len(rows), 'core_equals_model': 0, 'imax1000_equals_sigma': 0, 'imax3000_equals_sigma_i': 0,
           'by_imax': {}}
    for row in rows:
        f, v, vn = row['prior_fee_sat'], row['original_vsize'], row['replacement_vsize']
        i, m, core = row['incr_sat_per_kvb'], row['minrelay_sat_per_kvb'], row['core_min_sat']
        require(need_i(f, v, vn, i, m) == core, ['G2 Core minimum != model', row['case']])
        res['core_equals_model'] += 1
        require(quote_wsi(f, v, vn, 1000) == row['sigma_display_sat'], ['G2 i_max=1000 != sigma', row['case']])
        res['imax1000_equals_sigma'] += 1
        require(quote_wsi(f, v, vn, 3000) == row['sigma_i_display_sat'], ['G2 i_max=3000 != sigma-i', row['case']])
        res['imax3000_equals_sigma_i'] += 1
        require(bool(row['sigma_admitted']) == (row['sigma_display_sat'] >= core), ['G2 sigma admission', row['case']])
        require(bool(row['sigma_i_admitted']) == (row['sigma_i_display_sat'] >= core), ['G2 sigma-i admission', row['case']])
    for im in IMAXES:
        def delta(r):
            return quote_wsi(r['prior_fee_sat'], r['original_vsize'], r['replacement_vsize'], im) - r['core_min_sat']
        cov = [r for r in rows if r['incr_sat_per_kvb'] <= im and r['minrelay_sat_per_kvb'] <= im]
        unc = [r for r in rows if not (r['incr_sat_per_kvb'] <= im and r['minrelay_sat_per_kvb'] <= im)]
        d_cov = [delta(r) for r in cov]
        require(cov and all(d >= 0 for d in d_cov), ['G2 covered row underquoted', im, d_cov])
        node = [r for r in rows if r['incr_sat_per_kvb'] == im]
        require(len(node) == 4 and all(r['minrelay_sat_per_kvb'] == im for r in node), ['G2 matching node', im])
        require(all(delta(r) == 0 for r in node), ['G2 not exact on matching node', im, [delta(r) for r in node]])
        res['by_imax'][str(im)] = {'covered_rows': len(cov), 'covered_admitted': len(cov),
                                   'max_overpay_covered_sat': max(d_cov), 'exact_on_matching_node': len(node),
                                   'uncovered_rows': len(unc),
                                   'uncovered_refused': sum(1 for r in unc if delta(r) < 0)}
    require(res['by_imax']['1000']['uncovered_refused'] == 5, ['G2 v0.5 label refusals', res['by_imax']['1000']])
    return res


# ---- G4 ----
def grid(ws):
    st = {'points': 0, 'covered_checks': 0, 'under': 0, 'identity_1000_fail': 0, 'sum_bound_fail': 0,
          'gap_bound_fail': 0, 'exact_points': 0, 'exact_fail': 0, 'sigma_v05_under_above_1000': 0,
          'floor_1500_under': 0, 'swap_beta_3000_under': 0}
    worst = {str(im): 0 for im in IMAXES}
    for wp in range(300, 4001, 301):
        for dw in (-200, 0, 600, 3000):
            wr = wp + dw
            if wr < 200:
                continue
            for sp in (0, 1, 20, 400, 3000):
                for sr in (0, 1, 400, 3000):
                    for h in (0, 3):
                        for rate in (1, 25, 1000):
                            fee = rate * vsize(wp, sp, 20)
                            for bl, bh in INTERVALS:
                                v_lo, v_hi = vsize(wp - h, sp, bl), vsize(wr + h, sr, bh)
                                q_ws = ws.quote(fee, v_lo, v_hi)
                                qs = {im: quote_wsi(fee, v_lo, v_hi, im) for im in IMAXES}
                                if qs[1000] != q_ws:
                                    st['identity_1000_fail'] += 1
                                for im in IMAXES:
                                    if qs[im] > q_ws + cdiv((im - 1000) * v_hi, 1000):
                                        st['sum_bound_fail'] += 1
                                r_lo = (1000 * fee) // v_lo
                                q_floor = max(fee + (1500 * v_hi) // 1000, cdiv((r_lo + 1) * v_hi, 1000))
                                q_swap = quote_wsi(fee, vsize(wp - h, sp, bh), vsize(wr + h, sr, bl), 3000)
                                exact = bl == bh and h == 0
                                for beta in ws.betas(bl, bh):
                                    v, vn = vsize(wp, sp, beta), vsize(wr, sr, beta)
                                    for i in PEER_I:
                                        for m in sorted({1000, max(1000, i)}):
                                            need = need_i(fee, v, vn, i, m)
                                            st['points'] += 1
                                            for im in IMAXES:
                                                if i > im or m > im:
                                                    continue
                                                st['covered_checks'] += 1
                                                q = qs[im]
                                                if q < need:
                                                    st['under'] += 1
                                                worst[str(im)] = max(worst[str(im)], 1000 * q // need)
                                                if exact:
                                                    if q - need > cdiv(im * vn, 1000) - cdiv(min(i, m) * vn, 1000):
                                                        st['gap_bound_fail'] += 1
                                                    if i == im and m == im:
                                                        st['exact_points'] += 1
                                                        if q != need:
                                                            st['exact_fail'] += 1
                                            if i > 1000 and qs[1000] < need:
                                                st['sigma_v05_under_above_1000'] += 1
                                            if i == 1500 and m == 1500 and q_floor < need:
                                                st['floor_1500_under'] += 1
                                            if q_swap < need:
                                                st['swap_beta_3000_under'] += 1
    st['max_ratio_milli_by_imax'] = worst
    checks = [('under', st['under'] == 0), ('identity_1000', st['identity_1000_fail'] == 0),
              ('sum_bound', st['sum_bound_fail'] == 0), ('gap_bound', st['gap_bound_fail'] == 0),
              ('exact_points', st['exact_points'] > 0), ('exact', st['exact_fail'] == 0),
              ('sigma_v05_control', st['sigma_v05_under_above_1000'] > 0),
              ('floor_control', st['floor_1500_under'] > 0), ('swap_control', st['swap_beta_3000_under'] > 0)]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['G4 grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in (AUDIT, WS, SIGMA_W, SIGMA_V05)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED_SHA.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    line, data, audit_seconds = run_audit()
    vals = pin_values(line)
    require(pins_ok(vals), ['Red-Team Turn 710 pins differ', vals, PINS])
    require(data.get('target_sha256') == hashes[SIGMA_V05], ['audit target hash', data.get('target_sha256')])
    mutants = 0
    for k in range(len(PINS)):
        mv = list(vals)
        mv[k] = mv[k] + '9'
        mutants += int(not pins_ok(mv))
    require(mutants == len(PINS), 'pin mutants rejected %d/%d' % (mutants, len(PINS)))
    rows = core_rows(data['rows'])
    ws = load(WS, 'sigma_ws_v06')
    for name in ('quote', 'betas', 'vectors', 'sigma_ws_sigops', 'load_sigma_w'):
        require(callable(getattr(ws, name, None)), 'sigma-w-s lacks ' + name)
    mod = ws.load_sigma_w()
    n_vec = ws.vectors(mod)
    shapes = sorted({tuple(r['inputs']) for r in data['rows']})
    for a, b in shapes:
        got = ws.sigma_ws_sigops(mod.classify, [(mod.P2TR, None)] * a, [(mod.P2TR, None)] * b)
        require(got == (0, 0), ['G3 P2TR row sigops', a, b, got])
    tg = time.time()
    g = grid(ws)
    by = rows['by_imax']
    record = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-ws-i/1',
        'decision': {
            'v0.5': ('R5.7-g4o-sigma unchanged (sha256 2f1ceae9...). Release label adds: valid for peers with '
                     '-incrementalrelayfee <= 1000 sat/kvB and -minrelaytxfee <= 1000 sat/kvB (Core 28 defaults), '
                     'in addition to -bytespersigop = 20.'),
            'v0.6_candidate': ('R5.7-g4o-sigma-ws-i: sigma-w-s withholding and input classes, label (b_min, b_max, i_max) '
                               'with i_max >= 1000; quote = max(F + ceil(i_max*V/1000), '
                               'ceil((floor(1000*F/v_lo)+1)*V/1000)). i_max = 1000 is sigma-w-s exactly.'),
            'reopen_condition': ('A Core 28 case where sigma-ws-i quotes below Core minimum for a peer inside its label, '
                                 'or overpays at exact sizes by more than ceil(i_max*V/1000) - ceil(min(i,m)*V/1000).'),
        },
        'redteam_turn_710': {'pass_line': line, 'core': data.get('core'), 'pins': vals,
                             'pin_mutants_rejected': [mutants, len(PINS)], 'seconds': audit_seconds},
        'core_rows': rows,
        'g3': {'sigma_ws_vectors': n_vec, 'p2tr_row_shapes': [list(s) for s in shapes]},
        'grid': g,
        'grid_seconds': round(time.time() - tg, 1),
        'source_sha256': hashes,
        'scope': ('Fee display only. Core behaviour from a fresh run of Red-Team Turn 710 regtest (four Core 28 nodes at '
                  '100, 1000, 1500 and 3000 sat/kvB); bounds checked by integer arithmetic. No consensus change.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True))
    w = g['max_ratio_milli_by_imax']
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma-ws-i v0.6 candidate: Red-Team Turn 710 on %s pins %d/%d (v0.5 sigma worst '
          '%s shown %s vs Core %s), pin mutants %d/%d; Core rows %d/%d = model; i_max 1000 = sigma 16/16, 3000 = sigma-i '
          '16/16; covered admitted %d/%d, %d/%d, %d/%d; exact 4/4 on the 1000, 1500 and 3000 nodes; v0.5 label '
          'uncovered refusals %d; vectors %d; grid %d points, %d covered checks: under %d, gap-bound fails %d, exact '
          '%d/%d, max ratio i1000 %.3fx i3000 %.3fx; controls sigma-v05 under %d, floor under %d, swapped-beta under %d; '
          '%.1fs' % (
              data.get('core'), len(PINS), len(PINS), vals[6], vals[7], vals[8], mutants, len(PINS),
              rows['core_equals_model'], rows['rows'],
              by['1000']['covered_admitted'], by['1000']['covered_rows'],
              by['1500']['covered_admitted'], by['1500']['covered_rows'],
              by['3000']['covered_admitted'], by['3000']['covered_rows'],
              by['1000']['uncovered_refused'], n_vec, g['points'], g['covered_checks'], g['under'],
              g['gap_bound_fail'], g['exact_points'] - g['exact_fail'], g['exact_points'],
              w['1000'] / 1000.0, w['3000'] / 1000.0, g['sigma_v05_under_above_1000'], g['floor_1500_under'],
              g['swap_beta_3000_under'], time.time() - T0))


if __name__ == '__main__':
    main()
