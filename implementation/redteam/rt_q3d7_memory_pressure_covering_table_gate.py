#!/usr/bin/env python3
'''RT-Q3D.7: price SIT-BIP-0002's MAYO/OV/QRUOV table for the worst run observed, also under cache pressure.

Why: T2323's RT-Q3D.6 sealed the timing-free table on an auto-fix retry (3/3 runs closed). Its first
attempt had RT-Q3D.5 run 1 print RTQ3D5_E4_OPEN: OV-Ip headroom 0.7166 (dense R_adv 1.2883 > cap
1.01764) and OV-Ip-pkc 1.0219 < 1 + noise 0.0222. Over both attempts, 5 of 6 runs closed. Sealing on
the passing rerun is selection bias, so that run is kept here as an archived sample.
The Falcon-vs-Falcon noise control moved only 2.2% in that run. Falcon keys stay in cache, so the
control cannot see the last-level-cache (LLC) and memory-bandwidth contention that hits large-key
candidates. Consumer nodes with smaller caches see that contention all the time, not just now and then.

What this gate does:
  1. Runs RT-Q3D.5 unchanged QUIET_RUNS times on an idle core.
  2. Runs it STRESS_RUNS more times while STRESS_PROCS processes each copy a 256 MiB buffer in a loop,
     pinned to cores that share the timed core's L3 but are not its SMT siblings.
  3. Builds a covering table from every run plus the archived T2323 sample:
       C_ref'   = max(C_ref, ceil(C_ref*(1+noise_max)/h_ref_min))
       C_first' = max(C_first, C_ref', ceil(C_first*(1+noise_max)/h_first_min))
  4. Z3: for each candidate, no integer mix of first spends and references within 4,000,000 WU
     exceeds the strict cap at the worst measured work per input (must be unsat). As a control,
     every candidate whose old charge had headroom < 1 must come out sat at the old charges.
Token: RTQ3D7_TABLE_SEALED iff every run closed and the covering table equals the current table;
else RTQ3D7_COVERING_TABLE_REQUIRED (Architect sets E4 FROZEN_REF to covering_table, then reruns).
Exit 0 iff the harness is valid; the token carries the verdict. Price-only; 0 consensus bytes.
'''
import hashlib, importlib.util, json, os, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
Q5 = HERE / 'rt_q3d5_e4_floor_first_closure_gate.py'
Q6 = HERE / 'rt_q3d6_floor_first_table_seal_gate.py'
B = 4_000_000
QUIET_RUNS, STRESS_RUNS, STRESS_PROCS = 1, 2, 2
STRESS_BYTES = 256 * 1024 * 1024
TOKEN_IN = 'RTQ3D5_E4_CLOSED'
ARCHIVED = {'source': 'T2323 RT-Q3D.6 first attempt, RT-Q3D.5 run 1 (Red-Team lane RunPod output)',
            'token': 'RTQ3D5_E4_OPEN', 'noise': Fr(222, 10000),
            'ref_headroom': {'OV-Ip': Fr(7166, 10000), 'OV-Ip-pkc': Fr(10219, 10000)},
            'worst': ['OV-Ip/dense', 1.2883]}

STRESSOR = r'''
import sys, time, os
import numpy as np
n = int(sys.argv[1]); out = sys.argv[2]
a = np.ones(n // 8); b = np.empty_like(a)
k = 0; t0 = time.time()
while True:
    np.copyto(b, a); np.copyto(a, b); k += 1
    if k % 2 == 0:
        tmp = out + '.t'
        with open(tmp, 'w') as f:
            f.write('%d %f' % (k, time.time() - t0))
        os.replace(tmp, out)
'''


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: RT-Q3D.7 harness | ' + msg)
    sys.exit(1)


def load_q6():
    if not Q6.exists() or not Q5.exists():
        die('missing RT-Q3D.5/RT-Q3D.6 source')
    spec = importlib.util.spec_from_file_location('rt_q3d6_for_q3d7', str(Q6))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def cpulist(s):
    out = set()
    for part in s.strip().split(','):
        if not part:
            continue
        if '-' in part:
            a, b = part.split('-')
            out |= set(range(int(a), int(b) + 1))
        else:
            out.add(int(part))
    return out


def read(p):
    try:
        return Path(p).read_text()
    except Exception:
        return None


def choose_cores():
    cpus = sorted(os.sched_getaffinity(0))
    c = cpus[len(cpus) // 2]  # same rule as RT-Q3D.3 pin(); the child inherits this affinity
    base = '/sys/devices/system/cpu/cpu%d/' % c
    sib = cpulist(read(base + 'topology/thread_siblings_list') or str(c))
    l3s = read(base + 'cache/index3/shared_cpu_list')
    l3 = cpulist(l3s) if l3s else set()
    pool = set(cpus) - sib - {c}
    cand = sorted(l3 & pool, key=lambda x: abs(x - c))
    src = 'l3_shared_non_sibling'
    if len(cand) < STRESS_PROCS:
        cand = sorted(pool, key=lambda x: abs(x - c))
        src = 'nearest_non_sibling_fallback'
    if len(cand) < STRESS_PROCS:
        die('not enough cores for stressors', {'cpus': len(cpus)})
    return c, cand[:STRESS_PROCS], sorted(sib), len(l3), src


def start_stress(cores, tmp):
    procs = []
    for i, cc in enumerate(cores):
        out = os.path.join(tmp, 's%d' % i)
        p = subprocess.Popen([sys.executable, '-c', STRESSOR, str(STRESS_BYTES), out],
                             preexec_fn=(lambda cc=cc: os.sched_setaffinity(0, {cc})),
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        procs.append((p, out))
    time.sleep(3.0)
    dead = [i for i, (p, _) in enumerate(procs) if p.poll() is not None]
    if dead:
        stop_stress(procs)
        die('stressor exited early', dead)
    return procs


def stop_stress(procs):
    bw = []
    for p, out in procs:
        alive = p.poll() is None
        try:
            p.kill()
            p.wait(timeout=10)
        except Exception:
            pass
        try:
            k, t = (read(out) or '').split()
            bw.append({'alive_at_end': alive, 'gb_per_s': round(4 * STRESS_BYTES * int(k) / float(t) / 1e9, 2)})
        except Exception:
            bw.append({'alive_at_end': alive, 'gb_per_s': None})
    return bw


def run_q5(q6, k, tag):
    try:
        p = subprocess.run([sys.executable, str(Q5)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    except Exception as e:
        return None, 'run %s/%d error %s' % (tag, k, str(e)[:80])
    if p.returncode != 0:
        return None, 'run %s/%d rc=%d %s' % (tag, k, p.returncode, (p.stdout[-300:] + p.stderr[-200:]))
    try:
        rep, line = q6.parse(p.stdout)
    except Exception as e:
        return None, 'run %s/%d unparseable %s' % (tag, k, str(e)[:80])
    rep['_line'] = line
    rep['_mode'] = tag
    return rep, None


def main():
    T0 = time.time()
    q6 = load_q6()
    from z3 import Int, Solver, ToReal, Q as ZQ, get_version_string
    q5_disk = q6.sha16(Q5)
    core, s_cores, sib, l3n, src = choose_cores()

    runs, stress_bw = [], []
    for k in range(QUIET_RUNS):
        r, err = run_q5(q6, k, 'quiet')
        if err:
            die(err)
        runs.append(r)
    tmp = tempfile.mkdtemp(prefix='q3d7_')
    for k in range(STRESS_RUNS):
        procs = start_stress(s_cores, tmp)
        try:
            r, err = run_q5(q6, k, 'stress')
        finally:
            bw = stop_stress(procs)
        if err:
            die(err)
        if any(b['gb_per_s'] is None or not b['alive_at_end'] for b in bw):
            die('stressor did not run for the whole timed run', bw)
        stress_bw.append(bw)
        runs.append(r)

    algs = sorted(t['alg'] for t in runs[0]['table'])
    base, incons, src_bad, cpu_bad = {}, [], [], []
    ref_h = {a: [] for a in algs}
    first_h = {a: [] for a in algs}
    per_run = []
    for i, r in enumerate(runs):
        tab = {t['alg']: t for t in r['table']}
        if sorted(tab) != algs:
            incons.append({'run': i, 'algs': sorted(tab)})
            continue
        if (r.get('source_sha256_16') or {}).get('self') != q5_disk:
            src_bad.append(i)
        if r.get('cpu') is not None and r.get('cpu') != core:
            cpu_bad.append({'run': i, 'cpu': r.get('cpu'), 'expected': core})
        row = {'run': i, 'mode': r['_mode'], 'token': r.get('token'), 'noise': r.get('control_noise'),
               'worst': r.get('worst'), 'ref_headroom': {}, 'first_headroom': {}}
        for a in algs:
            t = tab[a]
            ch = (int(t['frozen_ref_wu']), int(t['floor_first_wu']))
            if a in base and base[a] != ch:
                incons.append({'run': i, 'alg': a, 'got': ch, 'want': base[a]})
            base.setdefault(a, ch)
            for key, store in (('ref_headroom', ref_h), ('first_headroom', first_h)):
                v = t.get(key)
                row[key][a] = v
                if v is not None:
                    store[a].append((Fr(str(v)), i))
        per_run.append(row)
    if incons or src_bad:
        die('runs disagree on charges or RT-Q3D.5 source', {'charges': incons, 'source': src_bad})

    for a, h in ARCHIVED['ref_headroom'].items():
        if a in ref_h:
            ref_h[a].append((h, 'archived'))
    noise_all = max([Fr(str(r['control_noise'])) for r in runs] + [ARCHIVED['noise']])
    cap = Fr(str(runs[0]['cap_rel']))

    cover, z3_rows, z3_fail, ctrl_fail = {}, [], [], []
    for idx, a in enumerate(algs):
        cr, cf = base[a]
        hr = min(ref_h[a]) if ref_h[a] else None
        hf = min(first_h[a]) if first_h[a] else None
        ncr = max(cr, ceil_fr(cr * (1 + noise_all) / hr[0])) if hr else cr
        ncf = max(cf, ncr, ceil_fr(cf * (1 + noise_all) / hf[0])) if hf else max(cf, ncr)
        cover[a] = {'charge_ref_wu': ncr, 'charge_first_wu': ncf}
        u_r = cap * (Fr(cr) / hr[0]) / B if hr else Fr(0)
        u_f = cap * (Fr(cf) / hf[0]) / B if hf else Fr(0)

        def check(c_f, c_r, tag):
            s = Solver()
            nf, nr = Int('nf_%s_%d' % (tag, idx)), Int('nr_%s_%d' % (tag, idx))
            s.add(nf >= 0, nr >= 0, c_f * nf + c_r * nr <= B,
                  ZQ(u_f.numerator, u_f.denominator) * ToReal(nf) + ZQ(u_r.numerator, u_r.denominator) * ToReal(nr)
                  > ZQ(cap.numerator, cap.denominator))
            return str(s.check())
        zc = check(ncf, ncr, 'cov')
        if zc != 'unsat':
            z3_fail.append(a)
        zo = None
        if hr and hr[0] < 1:
            zo = check(cf, cr, 'old')
            if zo != 'sat':
                ctrl_fail.append(a)
        quiet = [h for h, i in ref_h[a] if i != 'archived' and runs[i]['_mode'] == 'quiet']
        stress = [h for h, i in ref_h[a] if i != 'archived' and runs[i]['_mode'] == 'stress']
        z3_rows.append({'alg': a, 'ref_wu': cr, 'first_wu': cf,
                        'h_ref_min': float(round(hr[0], 4)) if hr else None, 'h_ref_from': hr[1] if hr else None,
                        'h_first_min': float(round(hf[0], 4)) if hf else None,
                        'h_ref_quiet_min': float(min(quiet)) if quiet else None,
                        'h_ref_stress_min': float(min(stress)) if stress else None,
                        'stress_over_quiet': float(round(min(stress) / min(quiet), 4)) if quiet and stress else None,
                        'cover_ref_wu': ncr, 'cover_first_wu': ncf, 'ref_raise_wu': ncr - cr,
                        'z3_cover': zc, 'z3_old_control': zo})
    if z3_fail or ctrl_fail:
        die('z3 covering check inconsistent', {'cover_not_unsat': z3_fail, 'old_control_not_sat': ctrl_fail})

    cur = {a: {'charge_ref_wu': base[a][0], 'charge_first_wu': base[a][1]} for a in algs}
    changed = [a for a in algs if cover[a] != cur[a]]
    closed = sum(1 for r in runs if r.get('token') == TOKEN_IN)
    stress_open = [r['run'] for r in per_run if r['mode'] == 'stress' and r['token'] != TOKEN_IN]
    ovip = next((z for z in z3_rows if z['alg'] == 'OV-Ip'), None)
    reproduces = bool(ovip and ovip['h_ref_stress_min'] is not None and ovip['h_ref_stress_min'] < 1)
    sealed = closed == len(runs) and not changed
    token = 'RTQ3D7_TABLE_SEALED' if sealed else 'RTQ3D7_COVERING_TABLE_REQUIRED'
    cover_sha = hashlib.sha256(json.dumps(cover, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'spec': 'RT-Q3D.7 worst-run covering table under LLC/bandwidth pressure, SIT-BIP-0002 R6.5 MAYO/OV/QRUOV',
        'timed_core': core, 'stress_cores': s_cores, 'stress_core_source': src, 'smt_siblings': sib,
        'l3_shared_cpus': l3n, 'stress_bytes_per_proc': STRESS_BYTES, 'stress_bandwidth': stress_bw,
        'cpu_mismatch': cpu_bad, 'runs': len(runs), 'runs_closed': closed,
        'stress_runs_open': stress_open, 'archived_sample': {k: (str(v) if isinstance(v, Fr) else v) for k, v in ARCHIVED.items() if k != 'ref_headroom'},
        'archived_ref_headroom': {a: float(h) for a, h in ARCHIVED['ref_headroom'].items()},
        'noise_max_incl_archived': float(round(noise_all, 5)), 'cap_rel': float(cap),
        'per_run': per_run, 'rows': z3_rows, 'current_table': cur,
        'covering_table': cover, 'covering_table_sha256': cover_sha, 'changed_algs': changed,
        'llc_pressure_reproduces_ovip_break': reproduces,
        'rule': "C_ref' = max(C_ref, ceil(C_ref*(1+noise_max)/h_ref_min)); C_first' = max(C_first, C_ref', ceil(C_first*(1+noise_max)/h_first_min)); h over every run incl. archived T2323 sample; no live timing in consensus",
        'architect_action': 'Set E4 FROZEN_REF[a] = covering_table[a].charge_ref_wu for every alg in changed_algs, cite covering_table_sha256, rerun RT-Q3D.6 and RT-Q3D.7. Do not rerun the same table hoping for a pass.',
        'token': token, 'z3_version': get_version_string(),
        'source_sha256_16': {'RTQ3D5': q5_disk, 'RTQ3D6': q6.sha16(Q6), 'self': q6.sha16(__file__)},
        'scope': 'One host. Pinned timed core via unchanged RT-Q3D.5/RT-Q3D.3; numpy copy stressors on shared-L3, non-SMT cores. Single-candidate blocks. q31 QRUOV stays unpriced. Price-only; 0 consensus bytes. Cross-CPU via T-Q3D7-LLC-XCPU.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: RT-Q3D.7 harness | %s | runs closed %d/%d (stress open %s) | OV-Ip h_ref min %s from %s, stress/quiet %s | OV-Ip ref %s -> %s WU | changed %d %s | noise_max %.4f | cover sha %s | %.1fs' % (
        token, closed, len(runs), stress_open, ovip and ovip['h_ref_min'], ovip and ovip['h_ref_from'],
        ovip and ovip['stress_over_quiet'], ovip and ovip['ref_wu'], ovip and ovip['cover_ref_wu'],
        len(changed), changed[:6], float(noise_all), cover_sha[:16], time.time() - T0))
    sys.exit(0)


if __name__ == '__main__':
    main()
