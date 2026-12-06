#!/usr/bin/env python3
'''Red-Team v0.9 gate: FD-1 joint timing polygon + stale FD-1 claim in the release text.

Turn 1647 held FD-1 at zero and found 2 release-text lines still citing FE-1 = 2301/2090 without an
"exceeds" qualifier. One of them claims: "At that exact FE-1 limit, the largest admissible FD-1 cost is
1256/1045." Under the five-row R6.5 model (Falcon, ML-DSA-44, SLH-DSA-128s, FE-1, FD-1) that point is
inadmissible, so the sentence is false, not merely stale.

Part A. Rerun Release Editor's Turn 1640 five-row polygon script unchanged; take its vertex list.
Part B. Independent recheck with a different decomposition: G(r) = max work of FE-1 + FD-1 + stock Falcon
        checks within r WU (unbounded knapsack via binary splitting), then enumerate every
        (ML-DSA-44, SLH-DSA) count pair. DP is cross-checked against brute force at each argmax.
        Every non-origin vertex must have exact max work == 1.2 x honest (Fractions); every non-axis edge
        midpoint pushed outward by 1e-6 must exceed it.
Part C. Stale-claim points (2301/2090, 0) and (2301/2090, 1256/1045) must exceed 1.2x.
Part D. Exact FE-1 limit at the recorded FD-1 cost 5041162/4840145 from the polygon, checked tight.
Part E. Rerun the Turn 1647 gate unchanged (regression).
Part F. Lexical scan of the private release text -> blockers.
'''
import hashlib, json, re, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
POLY = ROOT / 'implementation' / 'formal' / 'release_fe1_fd1_five_row_timing_region_z3.py'
G1647 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_v09_approve_gate_fe1_integer_floor_audit.py'
ROOM = 4_000_000 - 1018
FE_WU, FD_WU = 1591, 1780
FAL_WU, FAL_H = 1446, 2306
ML_WU, ML_H = 3256, 1024
SLH_WU, SLH_H = 6721, 496
LIMIT = F(6 * FAL_H, 5)          # 2767.2 stock-Falcon time units per block
LIMF = float(LIMIT)
FE_LIMIT_AT_ZERO = F(7062907, 6415360)
OLD_FE = F(2301, 2090)
OLD_FD_AT_OLD_FE = F(1256, 1045)
REC_FD = F(5041162, 4840145)
WML, WSLH = F(FAL_H, ML_H), F(FAL_H, SLH_H)
M = np.arange(ROOM // ML_WU + 1, dtype=np.int64)[:, None]
S = np.arange(ROOM // SLH_WU + 1, dtype=np.int64)[None, :]
R = ROOM - ML_WU * M - SLH_WU * S
OK = R >= 0
RIDX = np.where(OK, R, 0)
BASE = M * float(WML) + S * float(WSLH)


def log(m):
    print('[rt-fd1-joint %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def pq_envelope(x, y):
    best = np.zeros(ROOM + 1, dtype=np.float64)
    for w, v in ((FE_WU, x), (FD_WU, y), (FAL_WU, 1.0)):
        cost, work = w, v
        while cost <= ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    return best


def float_max(x, y):
    g = pq_envelope(float(x), float(y))
    tot = np.where(OK, g[RIDX] + BASE, -np.inf)
    return tot, g


def exact_max(x, y):
    '''Exact max work at rational (x, y); returns (Fraction, witness).'''
    tot, g = float_max(x, y)
    fb = float(tot.max())
    cands = np.argwhere(tot >= fb - 1e-6)
    require(len(cands) <= 400, 'too many near-optimal stock pairs (%d)' % len(cands))
    xf, yf = float(x), float(y)
    best, wit = None, None
    for i, j in cands:
        r = int(R[i, j])
        fe = np.arange(r // FE_WU + 1, dtype=np.int64)[:, None]
        fd = np.arange(r // FD_WU + 1, dtype=np.int64)[None, :]
        rem = r - FE_WU * fe - FD_WU * fd
        ok = rem >= 0
        val = np.where(ok, xf * fe + yf * fd + np.where(ok, rem, 0) // FAL_WU, -np.inf)
        vm = float(val.max())
        require(abs(vm - g[r]) <= 1e-7, 'DP envelope %r != brute force %r at r=%d' % (g[r], vm, r))
        for a, b in np.argwhere(val >= vm - 1e-6):
            a, b = int(a), int(b)
            f = (r - FE_WU * a - FD_WU * b) // FAL_WU
            w = x * a + y * b + f + int(i) * WML + int(j) * WSLH
            if best is None or w > best:
                best, wit = w, {'fe1': a, 'fd1': b, 'falcon': f, 'ml_dsa_44': int(i), 'slh_128s': int(j),
                                'weight_WU': 1018 + FE_WU * a + FD_WU * b + FAL_WU * f + ML_WU * int(i) + SLH_WU * int(j)}
    return best, wit


def last_json(out, key):
    for ln in reversed(out.splitlines()):
        ln = ln.strip()
        if ln.startswith('{') and key in ln:
            return json.loads(ln)
    require(False, 'no JSON line with %s' % key)


def run_polygon():
    h = sha(POLY)
    cp = subprocess.run([sys.executable, '-B', str(POLY)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(cp.returncode == 0, 'Turn 1640 polygon failed: ' + cp.stdout[-500:] + cp.stderr[-500:])
    require(sha(POLY) == h, 'Turn 1640 source changed during rerun')
    rep = last_json(cp.stdout, 'five_row_vertices_FE1_FD1')
    require(rep.get('status') == 'PASS', 'polygon status %r' % rep.get('status'))
    verts = [(F(a), F(b)) for a, b in rep['five_row_vertices_FE1_FD1']]
    return h, rep, verts


def order(verts):
    cx = sum(float(v[0]) for v in verts) / len(verts)
    cy = sum(float(v[1]) for v in verts) / len(verts)
    import math
    return sorted(verts, key=lambda v: math.atan2(float(v[1]) - cy, float(v[0]) - cx)), (cx, cy)


def fe_limit_at(verts, d):
    xs = []
    n = len(verts)
    for k in range(n):
        p, q = verts[k], verts[(k + 1) % n]
        if p[1] == q[1] == d:
            xs += [p[0], q[0]]
        elif (p[1] - d) * (q[1] - d) <= 0 and p[1] != q[1]:
            xs.append(p[0] + (d - p[1]) * (q[0] - p[0]) / (q[1] - p[1]))
    return max(xs) if xs else None


def rerun_1647():
    h = sha(G1647)
    cp = subprocess.run([sys.executable, str(G1647)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(cp.returncode == 0, 'Turn 1647 gate failed: ' + cp.stdout[-500:] + cp.stderr[-300:])
    require(sha(G1647) == h, 'Turn 1647 source changed during rerun')
    k = cp.stdout.rfind('PASS:')
    require(k > 0, 'Turn 1647 printed no PASS line')
    rep = json.loads(cp.stdout[:k])
    return {'rc': 0, 'sha256': h, 'vote': rep.get('vote'),
            'stale_limit_lines': rep['release_text_scan']['stale_limit_lines'],
            'remaining_blockers': rep.get('remaining_blockers'), 'summary': cp.stdout[k:].strip()[:300]}


def typ_scan(verts):
    require(TYP.exists(), 'release text missing')
    text = TYP.read_text(errors='replace')
    lines = text.splitlines()
    stale = [ln.strip()[:220] for ln in lines if '2301/2090' in ln and 'exceed' not in ln.lower()]
    fd_claim = [ln.strip()[:220] for ln in lines if '1256/1045' in ln and 'exceed' not in ln.lower()]
    start, end = '// BEGIN verified FE-1 five-row timing region', '// END verified FE-1 five-row timing region'
    archived = None
    if start in text and end in text:
        blk = text.split(start, 1)[1].split(end, 1)[0]
        archived = {(F(a), F(b)) for a, b in re.findall(r'^- FE-1 (\S+), FD-1 (\S+)\.$', blk, re.M)}
    return {'sha256': hashlib.sha256(text.encode('utf-8', 'replace')).hexdigest(), 'bytes': len(text),
            'stale_2301_2090_lines': stale, 'false_fd1_1256_1045_lines': fd_claim,
            'five_row_block_present': archived is not None,
            'five_row_block_matches': (archived == set(verts)) if archived is not None else None,
            'corrected_fe1_limit_present': '7062907/6415360' in text}


def main():
    ph, prep, verts = run_polygon()
    log('Turn 1640 polygon rerun: %d five-row vertices, %d old vertices excluded' % (
        len(verts), len(prep.get('excluded_old_vertices_FE1_FD1', []))))
    require((FE_LIMIT_AT_ZERO, F(0)) in verts, 'five-row polygon lacks FE-1 axis vertex 7062907/6415360')
    verts, (cx, cy) = order(verts)

    vchecks = []
    for v in verts:
        w, wit = exact_max(*v)
        tight = (w == LIMIT)
        if v == (F(0), F(0)):
            require(w < LIMIT, 'origin exceeds 1.2x: %s' % w)
        else:
            require(tight, 'vertex %s,%s not tight: exact max %s vs %s' % (v[0], v[1], w, LIMIT))
        vchecks.append({'fe1': str(v[0]), 'fd1': str(v[1]), 'exact_max_work': str(w), 'tight': tight, 'witness': wit})
    log('vertices: %d checked, all non-origin tight at %s' % (len(vchecks), LIMIT))

    echecks = []
    n = len(verts)
    for k in range(n):
        p, q = verts[k], verts[(k + 1) % n]
        if (p[0] == q[0] == 0) or (p[1] == q[1] == 0):
            continue
        mx, my = (float(p[0]) + float(q[0])) / 2, (float(p[1]) + float(q[1])) / 2
        ex, ey = float(q[0] - p[0]), float(q[1] - p[1])
        nx, ny = ey, -ex
        if nx * (mx - cx) + ny * (my - cy) < 0:
            nx, ny = -nx, -ny
        L = (nx * nx + ny * ny) ** 0.5
        px, py = mx + 1e-6 * nx / L, my + 1e-6 * ny / L
        inside_w = float(float_max(mx, my)[0].max())
        out_w = float(float_max(px, py)[0].max())
        require(inside_w <= LIMF + 1e-7, 'edge midpoint %r,%r exceeds limit (%r)' % (mx, my, inside_w))
        require(out_w > LIMF, 'edge %d pushed outward still admissible (%r)' % (k, out_w))
        echecks.append({'edge': [str(p[0]), str(p[1]), str(q[0]), str(q[1])], 'midpoint_work': inside_w,
                        'outward_1e-6_work': out_w})
    log('edges: %d non-axis edges maximal (outward push exceeds 1.2x)' % len(echecks))

    stale_pts = {}
    for label, pt in (('old_fe_fd0', (OLD_FE, F(0))), ('old_fe_with_claimed_fd1_1256_1045', (OLD_FE, OLD_FD_AT_OLD_FE))):
        w, wit = exact_max(*pt)
        require(w > LIMIT, '%s admissible (%s) - stale claim would be true' % (label, w))
        stale_pts[label] = {'exact_max_work': str(w), 'ratio_vs_honest': float(w / FAL_H), 'witness': wit}
    log('stale points inadmissible: %s' % {k: v['ratio_vs_honest'] for k, v in stale_pts.items()})

    x_rec = fe_limit_at(verts, REC_FD)
    rec = {'fd1': str(REC_FD), 'fe1_limit': None}
    if x_rec is not None:
        w, wit = exact_max(x_rec, REC_FD)
        require(w <= LIMIT, 'recorded-FD-1 intersection exceeds limit')
        out_w = float(float_max(float(x_rec) + 1e-7, float(REC_FD))[0].max())
        require(out_w > LIMF, 'FE-1 limit at recorded FD-1 not tight')
        rec = {'fd1': str(REC_FD), 'fe1_limit': str(x_rec), 'fe1_limit_float': float(x_rec),
               'exact_max_work_at_limit': str(w), 'tight': w == LIMIT, 'witness': wit,
               'old_text_value': str(OLD_FE), 'old_exceeds_new': OLD_FE > x_rec}
    log('FE-1 limit at recorded FD-1 %s: %s' % (REC_FD, rec.get('fe1_limit')))

    g = rerun_1647()
    log('Turn 1647 rerun: vote %s, stale %d' % (g['vote'], len(g['stale_limit_lines'])))
    ts = typ_scan(verts)
    blockers = []
    if ts['false_fd1_1256_1045_lines']:
        blockers.append('Release text claims FD-1 up to 1256/1045 at FE-1 2301/2090; that point exceeds 1.2x (%.6fx) '
                        'under the five-row model (%d line(s))' % (stale_pts['old_fe_with_claimed_fd1_1256_1045']['ratio_vs_honest'] / 1.0 if False else float(F(stale_pts['old_fe_with_claimed_fd1_1256_1045']['exact_max_work']) / FAL_H), len(ts['false_fd1_1256_1045_lines'])))
    other = [ln for ln in ts['stale_2301_2090_lines'] if '1256/1045' not in ln]
    if other:
        blockers.append('Release text gives FE-1 2301/2090 without an exceeds qualifier on %d other line(s)' % len(other))
    if ts['five_row_block_present'] and not ts['five_row_block_matches']:
        blockers.append('Archived five-row FE-1/FD-1 vertex block differs from the rerun polygon')
    if not ts['corrected_fe1_limit_present']:
        blockers.append('Release text lacks the corrected FE-1 limit 7062907/6415360')
    vote = 'APPROVE_NEXT_TURN' if not blockers else 'VETO'
    report = {'schema': 'sitoshi/redteam/v09-fd1-joint-gate/1', 'source_sha256': sha(Path(__file__)),
              'polygon_source_sha256': ph, 'five_row_vertices_ordered': [[str(a), str(b)] for a, b in verts],
              'vertex_checks': vchecks, 'edge_maximality': echecks, 'stale_points': stale_pts,
              'fe1_limit_at_recorded_fd1': rec, 'rerun_turn1647': g, 'release_text_scan': ts,
              'remaining_blockers': blockers, 'vote': vote,
              'fix': ('Replace the FD-1 sentence with the five-row values: at FD-1 = 5041162/4840145 the FE-1 limit is '
                      + str(rec.get('fe1_limit')) + '; FE-1 at FD-1 = 0 is 7062907/6415360; list the polygon vertices.'),
              'scope': ('Modeled verification work at archived R6.5 honest counts (2306/1024/496), 1,018 WU fixed per block, '
                        'FE-1 1591 WU, FD-1 1780 WU. Not ARM64 timing. Release-text scan is lexical. Annex P stays excluded.'),
              'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: five-row polygon %d vertices all tight, %d edges maximal; (2301/2090,1256/1045) %.6fx > 1.2; '
          'FE-1 limit at FD-1 %s = %s; Turn 1647 stale %d; blockers %d; vote %s' % (
              len(verts), len(echecks), float(F(stale_pts['old_fe_with_claimed_fd1_1256_1045']['exact_max_work']) / FAL_H),
              REC_FD, rec.get('fe1_limit'), len(g['stale_limit_lines']), len(blockers), vote))


if __name__ == '__main__':
    main()
