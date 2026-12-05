#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma-ws-imd: v0.6 sweep fee display that prices an unconfirmed child of the original.

Red-Team Turn 721 put a 111 vB child paying 2,462 sat under a 2 sat/vB, 2-input Taproot original on a
-maxmempool=5 Core 28 node. The package feerate rose to 10,000 sat/kvB, Core trimmed by descendant score, and the
floor reached 9,000 sat/kvB while the original stayed: three times Turn 716's L1 bound of 3,000. BIP125 rule 3 also
charged the child's fee. Frozen v0.5 sigma showed 507 sat against Core's 2,969 on the same-size row, and Turn 723's
sigma-ws-im (equal to the audit's sigma-m at i_max 1,000) was refused on all 4 rows.

Decision:
  v0.5  sigma unchanged (sha256 2f1ceae9...). The release label gains a fourth limit: valid only while the original
        sweep has no unconfirmed descendants in the peer mempool (alongside -bytespersigop = 20,
        -incrementalrelayfee <= 1,000, -minrelaytxfee <= 1,000 and mempoolminfee <= 1,000 sat/kvB).
  v0.6  R5.7-g4o-sigma-ws-imd replaces sigma-ws-im. Inputs add the coordinator getmempoolentry readback of the
        original: descendant fees D_fee and descendant vsize D_size (both include the original itself).
          q_lo  = floor(1000*F / v_lo)
          s_lo  = max(q_lo, floor(1000*D_fee / D_size))
          quote = max(ceil(i_max*V/1000), D_fee + ceil(i_max*V/1000), ceil((q_lo + 1)*V/1000),
                      ceil((s_lo + i_max)*V/1000))
        No quote when D_fee < F, D_size < v_lo or i_max < 1,000. With D_fee = F and D_size = v the quote equals
        sigma-ws-im. The descendant component (quote minus sigma-ws-im) is shown as its own line and stays under the
        R5.4 absolute cap. Underreported readback: the bump is refused and retried; no funds are lost. Overreported
        readback: overpayment is bounded by that separate line and the cap. Red-Team lemma L1' (floor <=
        max(minrelay, max(q, q_d) + incr) while the original is in the mempool) justifies the floor term.
        Out of label: prioritisetransaction deltas and more than one direct conflict.

Gate:
  G1 runs Red-Team's Turn 721 audit unchanged and parses its PASS line; its 4 integer-grid counts are pinned and each
     mutated pin must be rejected; regtest values are compared with the Turn 721 archive and with the audit JSON.
  G2 recomputes all 4 Core 28 rows: Core minimum = Red-Team model; the floor obeys L1' and breaks L1 on the
     congested rows; sigma-ws-imd(1000) equals the audit's sigma-d and is admitted 4/4; sigma-ws-im(1000) equals
     the audit's sigma-m and is refused 4/4; an underreported readback reduces to sigma-ws-im and is refused.
  G3 sigma-ws-imd equals the audit's own sigma_d() at every grid point and equals sigma-ws-im with no descendants.
  G4 integer grid over size intervals, child shapes, i_max, peer increments, relay floors and every floor L1' allows:
     no underquote; cost over sigma-ws-im <= max(D_fee - F, ceil((s_lo - q_lo)*V/1000)); exact at exact sizes when
     i = minrelay = i_max and floor = max(q, q_d) + i_max. Controls must underquote: sigma-ws-im, sigma-ws-im plus
     the rule-3 term, and a floor term priced from q_d alone.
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
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
WSIM = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsim_v06_freeze.py'
SIGMA_V05 = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
PINNED_SHA = {
    SIGMA_V05: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    WSIM: '4e47b7cc46b7a89f8c3561eaf834b505301d1eb26d23e6a8849a58e9b50c350c',
}
PREFIX = 'PASS Red-Team sigma descendant-floor audit'
PASS_RE = re.compile(
    'PASS Red-Team sigma descendant-floor audit: ([^;]+); child ([0-9]+) vB / ([0-9]+) sat lifts package to q_d '
    '([0-9]+) [(]q ([0-9]+)[)]; floor ([0-9]+) sat/kvB > L1 bound ([0-9]+), <= L1-prime ([0-9]+); uncongested same: '
    'Core ([0-9]+), sigma ([0-9]+), sigma-m ([0-9]+) refused; uncongested grow: Core ([0-9]+), sigma-d ([0-9]+); '
    'congested same: Core ([0-9]+), sigma-d ([0-9]+); congested grow: Core ([0-9]+), sigma-m[+]rule3 ([0-9]+) '
    'refused, sigma-d ([0-9]+) admitted; sigma-d admitted 4/4, sigma/sigma-m refused 4/4; grid ([0-9]+) points: '
    'sigma-d under 0, sigma-m under ([0-9]+), sigma-m[+]rule3 under ([0-9]+) [(]max ([0-9]+) sat[)]')
FIELDS = ['core', 'child_vsize', 'child_fee', 'q_d', 'q', 'floor', 'l1_bound', 'l1_prime_bound', 'us_core',
          'us_sigma', 'us_sigma_m', 'ug_core', 'ug_sigma_d', 'cs_core', 'cs_sigma_d', 'cg_core', 'cg_sigma_m_rule3',
          'cg_sigma_d', 'grid_points', 'grid_sigma_m_under', 'grid_rule3_under', 'grid_rule3_max_short']
DET_PINS = {'grid_points': '25204', 'grid_sigma_m_under': '17062', 'grid_rule3_under': '3221',
            'grid_rule3_max_short': '41478'}
T721 = {'child_vsize': '111', 'child_fee': '2462', 'q_d': '10000', 'q': '2000', 'floor': '9000', 'l1_bound': '3000',
        'l1_prime_bound': '11000', 'us_core': '2969', 'us_sigma': '507', 'us_sigma_m': '507', 'ug_core': '3199',
        'ug_sigma_d': '4389', 'cs_core': '2969', 'cs_sigma_d': '2969', 'cg_core': '3591', 'cg_sigma_m_rule3': '3199',
        'cg_sigma_d': '4389'}
IMAXES = (1000, 1500, 3000)
PEER_I = (100, 1000, 1500, 3000)
CHILDREN = ((0, 0), (111, 500), (111, 5000), (111, 22000), (400, 60000), (2000, 3000))
SIZE_SLACK = ((0, 0), (3, 0), (0, 40), (5, 25))
VECTORS = [((200, 100, 100, 1000, 200, 100), 300), ((200, 100, 100, 1000, 1200, 200), 1300),
           ((200, 100, 300, 1000, 1200, 200), 2100), ((200, 100, 100, 1000, 199, 100), None),
           ((200, 100, 100, 1000, 200, 99), None), ((200, 100, 100, 999, 200, 100), None)]
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o-sigma-ws-imd: ' + json.dumps(msg, default=str)[:1500])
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


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def quote_wsimd(f, v_lo, v_hi, i_max, dfee, dsize):
    '''R5.7-g4o-sigma-ws-imd quote (sat), or None when the readback or label is inconsistent.'''
    if dfee < f or dsize < v_lo or i_max < 1000:
        return None
    q_lo = (1000 * f) // v_lo
    s_lo = max(q_lo, (1000 * dfee) // dsize)
    return max(cdiv(i_max * v_hi, 1000), dfee + cdiv(i_max * v_hi, 1000), cdiv((q_lo + 1) * v_hi, 1000),
               cdiv((s_lo + i_max) * v_hi, 1000))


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
def core_rows(data, vals, wsim, audit):
    cong, rows = data['congestion'], data['rows']
    keys = sorted((r['phase'], r['shape']) for r in rows)
    require(keys == [('congested', 'grow'), ('congested', 'same'), ('uncongested', 'grow'), ('uncongested', 'same')],
            ['row keys', keys])
    q_o, q_d, floor = cong['q_o'], cong['q_d'], cong['minfee']
    require(str(q_o) == vals['q'] and str(q_d) == vals['q_d'] and str(floor) == vals['floor']
            and str(cong['child_vsize']) == vals['child_vsize'] and str(cong['child_fee_sat']) == vals['child_fee'],
            ['PASS line vs JSON congestion', cong])
    out = []
    for r in rows:
        f, v, vn = r['prior_fee_sat'], r['original_vsize'], r['replacement_vsize']
        dfee, dsize = r['descendant_fee_sat'], r['descendant_vsize']
        pool, core, d = r['mempoolminfee_sat_per_kvb'], r['core_min_sat'], r['displays']
        tag = r['phase'] + '-' + r['shape']
        q = (1000 * f) // v
        require(q == q_o and (1000 * dfee) // dsize == q_d and dfee > f and dsize > v, ['row readback', tag, r])
        require(pool <= max(1000, max(q, q_d) + 1000), ['G2 L1-prime violated on Core', tag, pool])
        if r['phase'] == 'congested':
            require(pool == floor and pool > q + 1000, ['G2 congested row does not break L1', tag, pool, q])
        else:
            require(pool == 1000, ['G2 uncongested floor', tag, pool])
        model = audit.core_model(f, v, vn, dfee, 1000, 1000, pool)
        require(model == core, ['G2 Core minimum != model', tag, core, model])
        qd = quote_wsimd(f, v, vn, 1000, dfee, dsize)
        qm = wsim.quote_wsim(f, v, vn, 1000)
        require(qd == d['sigma_d']['display_sat'] and d['sigma_d']['admitted'] and qd >= core,
                ['G2 sigma-ws-imd != admitted audit sigma-d', tag, qd, d['sigma_d']])
        require(qm == d['sigma_m']['display_sat'] and not d['sigma_m']['admitted'] and qm < core,
                ['G2 control: sigma-ws-im not the refused audit sigma-m', tag, qm, d['sigma_m']])
        ur = quote_wsimd(f, v, vn, 1000, f, v)
        require(ur == qm == d['sigma_d_underreported']['display_sat'] and not d['sigma_d_underreported']['admitted'],
                ['G2 underreported readback', tag, ur, qm])
        out.append({'phase': r['phase'], 'shape': r['shape'], 'inputs': r['inputs'], 'original_vsize': v,
                    'replacement_vsize': vn, 'prior_fee_sat': f, 'descendant_fee_sat': dfee,
                    'descendant_vsize': dsize, 'mempoolminfee_sat_per_kvb': pool, 'core_min_sat': core,
                    'sigma_ws_im_1000_sat': qm, 'sigma_ws_imd_1000_sat': qd, 'descendant_line_sat': qd - qm,
                    'sigma_ws_imd_over_core_sat': qd - core})
    by = {(o['phase'], o['shape']): o for o in out}
    checks = [(('uncongested', 'same'), 'core_min_sat', 'us_core'), (('uncongested', 'grow'), 'core_min_sat', 'ug_core'),
              (('congested', 'same'), 'core_min_sat', 'cs_core'), (('congested', 'grow'), 'core_min_sat', 'cg_core'),
              (('uncongested', 'grow'), 'sigma_ws_imd_1000_sat', 'ug_sigma_d'),
              (('congested', 'same'), 'sigma_ws_imd_1000_sat', 'cs_sigma_d'),
              (('congested', 'grow'), 'sigma_ws_imd_1000_sat', 'cg_sigma_d')]
    for key, field, pin in checks:
        require(str(by[key][field]) == vals[pin], ['PASS line vs recomputed row', key, field, vals[pin]])
    return {'floor_sat_per_kvb': floor, 'q_sat_per_kvb': q_o, 'q_d_sat_per_kvb': q_d,
            'l1_bound_sat_per_kvb': max(1000, q_o + 1000), 'l1_prime_bound_sat_per_kvb': max(1000, max(q_o, q_d) + 1000),
            'rows': out, 'by': by}


# ---- G3 + G4 ----
def grid(wsim, audit):
    st = {'checks': 0, 'congested_checks': 0, 'under': 0, 'rt_identity_fail': 0, 'reduce_checks': 0,
          'reduce_fail': 0, 'cost_bound_fail': 0, 'exact_points': 0, 'exact_fail': 0, 'wsim_under': 0,
          'wsim_under_no_descendant': 0, 'rule3_under': 0, 'qd_only_under': 0}
    line = {str(im): 0 for im in IMAXES}
    for v in range(110, 1600, 97):
        for V in sorted({v, v + 57, 2 * v + 3, 3 * v}):
            for dlo, dhi in SIZE_SLACK:
                v_lo, v_hi = v - dlo, V + dhi
                exact = dlo == 0 and dhi == 0
                for r in (1000, 2000, 4600, 25000):
                    f = cdiv(r * v, 1000)
                    q = (1000 * f) // v
                    q_lo = (1000 * f) // v_lo
                    for vc, rc in CHILDREN:
                        dfee, dsize = (f, v) if vc == 0 else (f + cdiv(rc * vc, 1000), v + vc)
                        qdr = (1000 * dfee) // dsize
                        s_lo = max(q_lo, qdr)
                        for im in IMAXES:
                            qd = quote_wsimd(f, v_lo, v_hi, im, dfee, dsize)
                            qm = wsim.quote_wsim(f, v_lo, v_hi, im)
                            if qd != audit.sigma_d(f, v_lo, v_hi, dfee, dsize, im):
                                st['rt_identity_fail'] += 1
                            if vc == 0:
                                st['reduce_checks'] += 1
                                if qd != qm:
                                    st['reduce_fail'] += 1
                            bound = max(dfee - f, cdiv((s_lo - q_lo) * v_hi, 1000))
                            if qd < qm or qd - qm > bound:
                                st['cost_bound_fail'] += 1
                            line[str(im)] = max(line[str(im)], qd - qm)
                            r3 = max(qm, dfee + cdiv(im * v_hi, 1000))
                            qdo = max(cdiv(im * v_hi, 1000), dfee + cdiv(im * v_hi, 1000), cdiv((q_lo + 1) * v_hi, 1000),
                                      cdiv((qdr + im) * v_hi, 1000))
                            for i in PEER_I:
                                if i > im:
                                    continue
                                for m in sorted({1000, max(1000, i)}):
                                    if m > im:
                                        continue
                                    top = max(m, max(q, qdr) + i)
                                    for pool in sorted({m, q + i, qdr + i, max(q, qdr) + i, max(q, qdr) + i // 2}):
                                        if pool < m or pool > top:
                                            continue
                                        need = audit.core_model(f, v, V, dfee, i, m, pool)
                                        st['checks'] += 1
                                        if pool > m:
                                            st['congested_checks'] += 1
                                        if qd < need:
                                            st['under'] += 1
                                        if qm < need:
                                            st['wsim_under'] += 1
                                            if vc == 0:
                                                st['wsim_under_no_descendant'] += 1
                                        if r3 < need:
                                            st['rule3_under'] += 1
                                        if qdo < need:
                                            st['qd_only_under'] += 1
                                        if exact and i == im and m == im and pool == max(q, qdr) + im:
                                            st['exact_points'] += 1
                                            if qd != need:
                                                st['exact_fail'] += 1
    st['max_descendant_line_sat_by_imax'] = line
    checks = [('under', st['under'] == 0), ('rt_identity', st['rt_identity_fail'] == 0),
              ('reduction', st['reduce_fail'] == 0 and st['reduce_checks'] > 0),
              ('cost_bound', st['cost_bound_fail'] == 0), ('exact_points', st['exact_points'] > 0),
              ('exact', st['exact_fail'] == 0), ('wsim_no_descendant_safe', st['wsim_under_no_descendant'] == 0),
              ('wsim_control', st['wsim_under'] > 0), ('rule3_control', st['rule3_under'] > 0),
              ('qd_only_control', st['qd_only_under'] > 0), ('congested_coverage', st['congested_checks'] > 0)]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['G4 grid', bad, st])
    return st


def main():
    hashes = {rel: sha(rel) for rel in (AUDIT, WSIM, SIGMA_V05)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED_SHA.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    vec_ok = 0
    for args, want in VECTORS:
        got = quote_wsimd(*args)
        require(got == want, ['vector', args, got, want])
        vec_ok += 1
    line, data, audit_seconds = run_audit()
    vals = parse(line)
    require(vals is not None, ['Red-Team PASS line did not parse', line[:400]])
    require(pins_ok(vals), ['Turn 721 deterministic pins differ', {k: vals[k] for k in DET_PINS}])
    require(data.get('target_sha256') == hashes[SIGMA_V05], ['audit target hash', data.get('target_sha256')])
    g721 = data['grid']
    require(str(g721['points']) == vals['grid_points'] and str(g721['sigma_m_under']) == vals['grid_sigma_m_under']
            and str(g721['naive_under']) == vals['grid_rule3_under']
            and str(g721['naive_max_short_sat']) == vals['grid_rule3_max_short'], ['PASS line vs JSON grid', g721])
    mutants = 0
    for k in DET_PINS:
        mv = dict(vals)
        mv[k] = mv[k] + '9'
        mutants += int(not pins_ok(mv))
    require(mutants == len(DET_PINS), 'pin mutants rejected %d/%d' % (mutants, len(DET_PINS)))
    archive = {k: vals[k] == v for k, v in T721.items()}
    wsim = load(WSIM, 'sigma_wsim_v06')
    require(callable(getattr(wsim, 'quote_wsim', None)), 'sigma-ws-im lacks quote_wsim')
    audit = load(AUDIT, 'rt_descendant_floor_audit')
    for name in ('sigma_d', 'sigma_m', 'core_model'):
        require(callable(getattr(audit, name, None)), 'audit lacks ' + name)
    rows = core_rows(data, vals, wsim, audit)
    tg = time.time()
    g = grid(wsim, audit)
    by = rows.pop('by')
    record = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-ws-imd/1',
        'decision': {
            'v0.5': ('R5.7-g4o-sigma unchanged (sha256 2f1ceae9...). Release label: -bytespersigop = 20, '
                     '-incrementalrelayfee <= 1000, -minrelaytxfee <= 1000 and mempoolminfee <= 1000 sat/kvB, and the '
                     'original sweep has no unconfirmed descendants in the peer mempool.'),
            'v0.6_candidate': ('R5.7-g4o-sigma-ws-imd: sigma-ws-im label and sigma-w-s withholding plus the coordinator '
                               'getmempoolentry readback (D_fee, D_size); quote = max(ceil(i_max*V/1000), D_fee + '
                               'ceil(i_max*V/1000), ceil((q_lo+1)*V/1000), ceil((s_lo+i_max)*V/1000)), q_lo = '
                               'floor(1000*F/v_lo), s_lo = max(q_lo, floor(1000*D_fee/D_size)); no quote if D_fee < F '
                               'or D_size < v_lo; descendant line shown separately under the R5.4 cap. Supersedes '
                               'sigma-ws-im (Turn 723).'),
            'reopen_condition': ('A Core 28 peer inside the label that refuses sigma-ws-imd with an exact readback while '
                                 'the original is in its mempool, or a floor above max(minrelay, max(q, q_d) + incr).'),
        },
        'redteam_turn_721': {'pass_line': line, 'core': vals['core'], 'parsed': vals, 'deterministic_pins': DET_PINS,
                             'pin_mutants_rejected': [mutants, len(DET_PINS)], 'archive_match': archive,
                             'seconds': audit_seconds},
        'core_rows': rows,
        'vectors': [vec_ok, len(VECTORS)],
        'grid': g,
        'grid_seconds': round(time.time() - tg, 1),
        'source_sha256': hashes,
        'scope': ('Fee display only. Core behaviour from a fresh run of Red-Team Turn 721 regtest (-maxmempool=5, '
                  'default relay policy, one child); bounds checked by integer arithmetic over L1-prime floors. One '
                  'direct conflict, exact coordinator readback, no prioritisetransaction. No consensus change.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    us, ug = by[('uncongested', 'same')], by[('uncongested', 'grow')]
    cs, cg = by[('congested', 'same')], by[('congested', 'grow')]
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma-ws-imd v0.6 candidate: Red-Team Turn 721 on %s pins %d/%d, pin mutants '
          '%d/%d, archive match %d/%d (child %s vB / %s sat, floor %s > L1 %s); Core rows 4/4 = model, L1-prime held; '
          'sigma-ws-imd(1000) = audit sigma-d 4/4, admitted 4/4 (uncongested same %d vs Core %d, grow %d vs %d; '
          'congested same %d vs %d, grow %d vs %d); sigma-ws-im refused 4/4; underreported readback = sigma-ws-im 4/4; '
          'vectors %d/%d; grid %d checks (%d congested): under %d, audit sigma_d identity fails %d, no-descendant '
          'reduction fails %d/%d, cost bound fails %d, exact %d/%d; controls sigma-ws-im under %d (no-descendant %d), '
          '+rule3 under %d, q_d-only floor under %d; max descendant line i1000 %d sat; %.1fs' % (
              vals['core'], len(DET_PINS), len(DET_PINS), mutants, len(DET_PINS), sum(archive.values()), len(archive),
              vals['child_vsize'], vals['child_fee'], vals['floor'], vals['l1_bound'],
              us['sigma_ws_imd_1000_sat'], us['core_min_sat'], ug['sigma_ws_imd_1000_sat'], ug['core_min_sat'],
              cs['sigma_ws_imd_1000_sat'], cs['core_min_sat'], cg['sigma_ws_imd_1000_sat'], cg['core_min_sat'],
              vec_ok, len(VECTORS), g['checks'], g['congested_checks'], g['under'], g['rt_identity_fail'],
              g['reduce_fail'], g['reduce_checks'], g['cost_bound_fail'], g['exact_points'] - g['exact_fail'],
              g['exact_points'], g['wsim_under'], g['wsim_under_no_descendant'], g['rule3_under'], g['qd_only_under'],
              g['max_descendant_line_sat_by_imax']['1000'], time.time() - T0))


if __name__ == '__main__':
    main()
