#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma-ws-im: v0.6 sweep fee display that also covers a congested peer mempool.

Red-Team Turn 716 filled a -maxmempool=5 Core 28 node until it trimmed a 4 sat/vB package. The rolling floor rose
to 5,000 sat/kvB while the 2-input original (q = 4,603 sat/kvB) stayed in the mempool. The grown 2 -> 6 input
replacement then needed 1,995 sat; v0.5 sigma showed 1,837 and was refused. Turn 718's sigma-ws-i has the same
gap: it has no floor term and equals sigma at i_max = 1,000.

Decision:
  v0.5  sigma is unchanged (sha256 2f1ceae9...). Its release label adds a third bound: valid only while the
        peer's mempoolminfee is at most 1,000 sat/kvB (uncongested), alongside -bytespersigop = 20,
        -incrementalrelayfee <= 1,000 and -minrelaytxfee <= 1,000 sat/kvB.
  v0.6  R5.7-g4o-sigma-ws-im = sigma-ws-i (Turn 718) plus Red-Team's floor term (lemma L1):
          q_lo  = floor(1000*F / v_lo)
          quote = max(F + ceil(i_max*V/1000), ceil((q_lo + 1)*V/1000), ceil(i_max*V/1000),
                      ceil((q_lo + i_max)*V/1000))
        Label (b_min, b_max, i_max) exactly as sigma-ws-i; i_max >= 1,000. No mempoolminfee bound is needed:
        L1 says that while a descendant-free original stays in a peer's mempool, the peer floor is at most
        max(minrelay, q + incr), and q_lo >= q because v_lo <= v. Withholding and input classes are unchanged
        from sigma-w-s. Out of label (no quote): originals with descendants, prioritisetransaction deltas.

Gate:
  G1 runs Red-Team's Turn 716 audit unchanged and parses its PASS line. Its five integer-grid and L1 counts are
     pinned (each mutated must be rejected). Regtest values are cross-checked with the audit JSON and compared
     with the Turn 716 archive; the outcome (sigma refused on the grown row) is required by the audit itself.
  G2 recomputes both Core 28 rows: Core minimum = max(need_i, ceil(floor*V/1000)); the measured floor obeys L1;
     sigma-ws-i at 1,000 equals the displayed sigma; sigma-ws-im at 1,000 equals the audit's sigma-m and is
     admitted on both rows; sigma-ws-i is refused on the grown row.
  G3 cross-implementation: sigma-ws-im equals the audit's own sigma_m() at every grid size pair.
  G4 integer grid over beta intervals, peer increments, relay floors and every congested floor L1 allows:
     no underquote inside the label; sigma-ws-i never underquotes an uncongested peer; cost over sigma-ws-i
     <= ceil((i_max - 1)*V/1000); exact when i = minrelay = i_max and floor = q + i_max at exact sizes.
     Controls must underquote: sigma-ws-i under congestion, a floor term priced from V instead of v_lo, and a
     floor term fixed at +1,000 for i_max = 3,000.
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
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsim_v06_freeze.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_mempool_floor_audit.py'
WSI = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsi_v06_freeze.py'
WS = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_ws_v06_freeze.py'
SIGMA_V05 = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
PINNED_SHA = {
    SIGMA_V05: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    WS: 'c40693501ab4ab27b28d2b41b5a1f292263b48388f667f6fa3f56860b1f52ea7',
    WSI: '349ce9c2d8d59bb2cacfc9d39c7a4eba08ed3dac5497be3de9a563b3c089f5f9',
}
PREFIX = 'PASS Red-Team sigma mempool-floor audit'
PASS_RE = re.compile(
    'PASS Red-Team sigma mempool-floor audit: ([^;]+); -maxmempool=5 trimmed ([0-9]+) low filler[(]s[)] after '
    '([0-9]+) high, original kept, floor ([0-9]+) sat/kvB [(]q ([0-9]+), L1 bound ([0-9]+)[)]; same: Core ([0-9]+), '
    'sigma ([0-9]+) admitted=(True|False); grow: Core ([0-9]+), sigma ([0-9]+) refused [(]short (-?[0-9]+)[)], '
    'uncongested need ([0-9]+); sigma-m admitted 2/2 [(]grow ([0-9]+), [+](-?[0-9]+) over Core[)]; grid ([0-9]+) '
    'points: sigma under ([0-9]+) [(]max ([0-9]+) sat[)], sigma-m under 0, overpay bound held [(]max ([0-9]+) sat '
    'at i=1000[)]; L1 ([0-9]+) checks 0 violations')
FIELDS = ['core', 'trimmed', 'high', 'floor', 'q', 'l1_bound', 'same_core', 'same_sigma', 'same_admitted',
          'grow_core', 'grow_sigma', 'grow_short', 'grow_need', 'grow_sigma_m', 'grow_sigma_m_over',
          'grid_points', 'grid_sigma_under', 'grid_sigma_max_short', 'grid_sigma_m_max_overpay', 'l1_checks']
DET_PINS = {'grid_points': '10280', 'grid_sigma_under': '1340', 'grid_sigma_max_short': '7812',
            'grid_sigma_m_max_overpay': '7812', 'l1_checks': '433755'}
T716 = {'trimmed': '1', 'high': '28', 'floor': '5000', 'q': '4603', 'l1_bound': '5603', 'same_core': '947',
        'same_sigma': '947', 'same_admitted': 'True', 'grow_core': '1995', 'grow_sigma': '1837', 'grow_short': '158',
        'grow_need': '1837', 'grow_sigma_m': '2236', 'grow_sigma_m_over': '241'}
IMAXES = (1000, 1500, 3000)
PEER_I = (0, 100, 1000, 1500, 3000)
INTERVALS = [(10, 10), (10, 20), (10, 40), (20, 20), (20, 40), (40, 40)]
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o-sigma-ws-im: ' + json.dumps(msg, default=str)[:1500])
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
    '''Core 28 single-conflict replacement minimum (sat) at an uncongested peer (rates in sat/kvB).'''
    q = (1000 * f) // v
    return max(cdiv(minrelay * vn, 1000), f + cdiv(incr * vn, 1000), cdiv((q + 1) * vn, 1000))


def quote_wsim(f, v_lo, v_hi, i_max):
    '''R5.7-g4o-sigma-ws-im quote (sat). i_max >= 1000 sat/kvB; v_lo, v_hi from sigma-w-s.'''
    q_lo = (1000 * f) // v_lo
    return max(f + cdiv(i_max * v_hi, 1000), cdiv((q_lo + 1) * v_hi, 1000), cdiv(i_max * v_hi, 1000),
               cdiv((q_lo + i_max) * v_hi, 1000))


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


def parse(line):
    m = PASS_RE.search(line)
    return dict(zip(FIELDS, m.groups())) if m else None


def pins_ok(vals):
    return vals is not None and all(vals.get(k) == v for k, v in DET_PINS.items())


# ---- G2 ----
def core_rows(data, vals, wsi):
    cong, rows = data['congestion'], data['rows']
    require(len(rows) == 2 and sorted(r['shape'] for r in rows) == ['grow', 'same'], ['row shapes', rows])
    floor, q_o = cong['minfee'], cong['q_o']
    require(str(floor) == vals['floor'] and str(q_o) == vals['q'], ['PASS line vs JSON', floor, q_o])
    require(cong['low_evicted'] >= 1 and floor > 1000, ['M1 peer not congested', cong])
    require(floor <= max(1000, q_o + 1000), ['L1 violated on Core', floor, q_o])
    out = []
    for r in rows:
        f, v, vn, core = r['prior_fee_sat'], r['original_vsize'], r['replacement_vsize'], r['core_min_sat']
        require(r['mempoolminfee_sat_per_kvb'] == floor and r['q_sat_per_kvb'] == (1000 * f) // v, ['row floor/q', r])
        model = max(need_i(f, v, vn, 1000, 1000), cdiv(floor * vn, 1000))
        require(model == core, ['G2 Core minimum != model', r['shape'], core, model])
        wsi_q = wsi.quote_wsi(f, v, vn, 1000)
        require(wsi_q == r['sigma_display_sat'], ['G2 sigma-ws-i(1000) != displayed sigma', r['shape'], wsi_q])
        q = quote_wsim(f, v, vn, 1000)
        require(q == r['sigma_m_display_sat'], ['G2 sigma-ws-im(1000) != audit sigma-m', r['shape'], q])
        require(q >= core and r['sigma_m_admitted'], ['G2 sigma-ws-im refused', r['shape'], q, core])
        require(q - core <= cdiv(999 * vn, 1000), ['G2 overpay above cost bound', r['shape'], q - core])
        out.append({'shape': r['shape'], 'inputs': r['inputs'], 'original_vsize': v, 'replacement_vsize': vn,
                    'prior_fee_sat': f, 'core_min_sat': core, 'sigma_ws_i_1000_sat': wsi_q,
                    'sigma_ws_i_admitted': wsi_q >= core, 'sigma_ws_im_1000_sat': q,
                    'sigma_ws_im_over_core_sat': q - core, 'sigma_ws_im_3000_sat': quote_wsim(f, v, vn, 3000)})
    by = {o['shape']: o for o in out}
    require(not by['grow']['sigma_ws_i_admitted'], ['G2 control: sigma-ws-i admitted on grown row', by['grow']])
    require(str(by['grow']['core_min_sat']) == vals['grow_core'] and str(by['same']['core_min_sat']) == vals['same_core'],
            ['PASS line Core minima vs JSON', vals])
    return {'floor_sat_per_kvb': floor, 'q_sat_per_kvb': q_o, 'l1_bound_sat_per_kvb': max(1000, q_o + 1000),
            'rolling_expected': cong.get('rolling_expected'), 'rows': out, 'by_shape': by}


# ---- G3 + G4 ----
def grid(ws, wsi, audit):
    st = {'points': 0, 'covered_checks': 0, 'congested_checks': 0, 'under': 0, 'rt_identity_fail': 0,
          'cost_bound_fail': 0, 'exact_points': 0, 'exact_fail': 0, 'wsi_under_congested': 0,
          'wsi_under_uncongested': 0, 'vhi_floor_under': 0, 'fixed_floor_under': 0}
    worst = {str(im): 0 for im in IMAXES}
    cost = {str(im): 0 for im in IMAXES}
    for wp in range(300, 4001, 337):
        for dw in (-200, 0, 600, 3000):
            wr = wp + dw
            if wr < 200:
                continue
            for sp in (0, 20, 3000):
                for sr in (0, 400, 3000):
                    for h in (0, 3):
                        for rate in (1, 5, 25, 1000):
                            fee = rate * vsize(wp, sp, 20)
                            for bl, bh in INTERVALS:
                                v_lo, v_hi = vsize(wp - h, sp, bl), vsize(wr + h, sr, bh)
                                q_lo, q_hi = (1000 * fee) // v_lo, (1000 * fee) // v_hi
                                qi, qm, cv = {}, {}, {}
                                for im in IMAXES:
                                    qi[im] = wsi.quote_wsi(fee, v_lo, v_hi, im)
                                    qm[im] = quote_wsim(fee, v_lo, v_hi, im)
                                    cv[im] = max(qi[im], cdiv((q_hi + im) * v_hi, 1000))
                                    if qm[im] != audit.sigma_m(fee, v_lo, v_hi, im):
                                        st['rt_identity_fail'] += 1
                                    extra = qm[im] - qi[im]
                                    if extra > cdiv((im - 1) * v_hi, 1000):
                                        st['cost_bound_fail'] += 1
                                    cost[str(im)] = max(cost[str(im)], extra)
                                fixed = max(qi[3000], cdiv((q_lo + 1000) * v_hi, 1000))
                                exact = bl == bh and h == 0
                                for beta in ws.betas(bl, bh):
                                    v, vn = vsize(wp, sp, beta), vsize(wr, sr, beta)
                                    q = (1000 * fee) // v
                                    for i in PEER_I:
                                        for m in sorted({1000, max(1000, i)}):
                                            base = need_i(fee, v, vn, i, m)
                                            for pool in sorted({m, max(m, q + i // 2), max(m, q + i)}):
                                                need = max(base, cdiv(pool * vn, 1000))
                                                congested = pool > m
                                                st['points'] += 1
                                                for im in IMAXES:
                                                    if i > im or m > im:
                                                        continue
                                                    st['covered_checks'] += 1
                                                    if congested:
                                                        st['congested_checks'] += 1
                                                    if qm[im] < need:
                                                        st['under'] += 1
                                                    worst[str(im)] = max(worst[str(im)], 1000 * qm[im] // need)
                                                    if qi[im] < need:
                                                        if congested:
                                                            st['wsi_under_congested'] += 1
                                                        else:
                                                            st['wsi_under_uncongested'] += 1
                                                    if cv[im] < need:
                                                        st['vhi_floor_under'] += 1
                                                    if exact and i == im and m == im and pool == q + im:
                                                        st['exact_points'] += 1
                                                        if qm[im] != need:
                                                            st['exact_fail'] += 1
                                                if i == 3000 and m == 3000 and fixed < need:
                                                    st['fixed_floor_under'] += 1
    st['max_ratio_milli_by_imax'] = worst
    st['max_cost_over_ws_i_sat_by_imax'] = cost
    checks = [('under', st['under'] == 0), ('rt_identity', st['rt_identity_fail'] == 0),
              ('cost_bound', st['cost_bound_fail'] == 0), ('exact_points', st['exact_points'] > 0),
              ('exact', st['exact_fail'] == 0), ('wsi_uncongested_safe', st['wsi_under_uncongested'] == 0),
              ('wsi_congested_control', st['wsi_under_congested'] > 0),
              ('vhi_control', st['vhi_floor_under'] > 0), ('fixed_control', st['fixed_floor_under'] > 0),
              ('congested_coverage', st['congested_checks'] > 0)]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['G4 grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in (AUDIT, WSI, WS, SIGMA_V05)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED_SHA.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    line, data, audit_seconds = run_audit()
    vals = parse(line)
    require(vals is not None, ['Red-Team PASS line did not parse', line[:400]])
    require(pins_ok(vals), ['Turn 716 deterministic pins differ', {k: vals[k] for k in DET_PINS}])
    require(data.get('target_sha256') == hashes[SIGMA_V05], ['audit target hash', data.get('target_sha256')])
    g716 = data['grid']
    require(str(g716['points']) == vals['grid_points'] and str(g716['sigma_under']) == vals['grid_sigma_under']
            and str(data['lemma_l1']['checks']) == vals['l1_checks'], ['PASS line vs JSON grid', g716])
    mutants = 0
    for k in DET_PINS:
        mv = dict(vals)
        mv[k] = mv[k] + '9'
        mutants += int(not pins_ok(mv))
    require(mutants == len(DET_PINS), 'pin mutants rejected %d/%d' % (mutants, len(DET_PINS)))
    archive = {k: vals[k] == v for k, v in T716.items()}
    wsi = load(WSI, 'sigma_wsi_v06')
    require(callable(getattr(wsi, 'quote_wsi', None)) and callable(getattr(wsi, 'load', None)), 'sigma-ws-i API')
    ws = wsi.load(WS, 'sigma_ws_v06')
    require(callable(getattr(ws, 'betas', None)), 'sigma-w-s lacks betas')
    audit = load(AUDIT, 'rt_mempool_floor_audit')
    require(callable(getattr(audit, 'sigma_m', None)), 'audit lacks sigma_m')
    rows = core_rows(data, vals, wsi)
    tg = time.time()
    g = grid(ws, wsi, audit)
    by = rows.pop('by_shape')
    record = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-ws-im/1',
        'decision': {
            'v0.5': ('R5.7-g4o-sigma unchanged (sha256 2f1ceae9...). Release label: valid for peers with '
                     '-bytespersigop = 20, -incrementalrelayfee <= 1000 and -minrelaytxfee <= 1000 sat/kvB, and only '
                     'while the peer mempoolminfee is <= 1000 sat/kvB (uncongested).'),
            'v0.6_candidate': ('R5.7-g4o-sigma-ws-im: sigma-ws-i label (b_min, b_max, i_max >= 1000) and sigma-w-s '
                               'withholding; quote = max(F + ceil(i_max*V/1000), ceil((q_lo+1)*V/1000), '
                               'ceil(i_max*V/1000), ceil((q_lo+i_max)*V/1000)), q_lo = floor(1000*F/v_lo). '
                               'Supersedes sigma-ws-i (Turn 718) as the v0.6 candidate.'),
            'reopen_condition': ('A Core 28 peer inside the label that refuses sigma-ws-im while the descendant-free '
                                 'original is still in its mempool, or a floor above max(minrelay, q + incr).'),
        },
        'redteam_turn_716': {'pass_line': line, 'core': vals['core'], 'parsed': vals,
                             'deterministic_pins': DET_PINS, 'pin_mutants_rejected': [mutants, len(DET_PINS)],
                             'archive_match': archive, 'seconds': audit_seconds},
        'core_rows': rows,
        'grid': g,
        'grid_seconds': round(time.time() - tg, 1),
        'source_sha256': hashes,
        'scope': ('Fee display only. Core behaviour from a fresh run of Red-Team Turn 716 regtest (-maxmempool=5, '
                  'default relay policy); bounds checked by integer arithmetic over L1-admissible floors. One direct '
                  'conflict, no descendants, no prioritisetransaction. No consensus change.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma-ws-im v0.6 candidate: Red-Team Turn 716 on %s pins %d/%d, pin mutants '
          '%d/%d, archive match %d/%d (floor %s, q %s; grow Core %s vs sigma %s); Core rows 2/2 = model, L1 bound %d '
          'held; sigma-ws-im(1000) = audit sigma-m 2/2, admitted 2/2 (grow %d, +%d over Core; same %d, +%d); '
          'sigma-ws-i refused on grow (%d); grid %d points, %d covered checks (%d congested): under %d, audit '
          'sigma_m identity fails %d, cost bound fails %d, exact %d/%d, max cost over ws-i i1000 %d sat i3000 %d sat; '
          'controls sigma-ws-i congested under %d (uncongested %d), V-priced floor under %d, fixed +1000 floor under '
          '%d; %.1fs' % (
              vals['core'], len(DET_PINS), len(DET_PINS), mutants, len(DET_PINS), sum(archive.values()), len(archive),
              vals['floor'], vals['q'], vals['grow_core'], vals['grow_sigma'], rows['l1_bound_sat_per_kvb'],
              by['grow']['sigma_ws_im_1000_sat'], by['grow']['sigma_ws_im_over_core_sat'],
              by['same']['sigma_ws_im_1000_sat'], by['same']['sigma_ws_im_over_core_sat'],
              by['grow']['sigma_ws_i_1000_sat'], g['points'], g['covered_checks'], g['congested_checks'], g['under'],
              g['rt_identity_fail'], g['cost_bound_fail'], g['exact_points'] - g['exact_fail'], g['exact_points'],
              g['max_cost_over_ws_i_sat_by_imax']['1000'], g['max_cost_over_ws_i_sat_by_imax']['3000'],
              g['wsi_under_congested'], g['wsi_under_uncongested'], g['vhi_floor_under'], g['fixed_floor_under'],
              time.time() - T0))


if __name__ == '__main__':
    main()
