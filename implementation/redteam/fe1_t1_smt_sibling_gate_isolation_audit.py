#!/usr/bin/env python3
"""Red-Team FE1-T1: SMT-sibling isolation audit of SIT-BIP-0304 R6.8.1's concurrent dual-gate adoption.

R6.8.1 (T2059) ran FE1-G2 and R6.6 concurrently on avail[:half] / avail[half:] and its check
L0_affinity_disjoint_or_sequential only tests that the two *logical* CPU sets do not intersect.
It never reads /sys/devices/system/cpu/*/topology. On SMT hosts two logical CPUs of one physical
core share execution units, so 'disjoint' sets can still co-time on the same core. R6.5.8 (inside R6.6)
pins its timing loop to max(own set); H3 (inside G2) floats over its set.

T0  read topology for every CPU in our affinity (thread_siblings_list, core_id, package id).
T1  rebuild R6.8.1's split exactly (sorted affinity, half = len // 2); count physical cores spanned by
    both sets; test whether R6.5.8's timing core max(r66) has a sibling inside the G2 set. Also test the
    split logged at T2059 (g2 8..84, r66 104..180) via its endpoints 84 / 180.
T2  rerun H3 unchanged 4x pinned to one thread of each of K physical cores, alternating
    A = siblings left idle by us, B = siblings running a C-level SHA3-256 busy loop (Keccak unit contention).
    Binding delta is H3's own model.binding_delta.

Verdicts (printed either way; exit 0 iff the harness is well posed):
  FE1_T1_CLOSED_NO_SMT_OVERLAP           R6.8.1 sets span no shared physical core.
  FE1_T1_NONBLOCKING_SMT_OVERLAP_BOUNDED overlap exists but every contended H3 binding <= G_MIX.
  FE1_T1_OPEN_SMT_CONTENTION_BREAKS_G_MIX overlap exists and a contended H3 binding > G_MIX.
Scope: x86-64 RunPod host only; other agents' background load is uncontrolled in both arms.
0 consensus bytes, no rule changes.
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H3 = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
R681 = 'specs/drafts/sit_bip_0304_r6_8_1_concurrent_dual_gate_adoption.py'
R658 = 'specs/drafts/sit_bip_0304_r6_5_8_reentrant_s1_decoder.py'
ALPHA = F(3459, 5000000)
C_FALCON = 1468
G_MIX = C_FALCON * ALPHA - 1
assert G_MIX == F(77812, 5000000)
T2059_G2_MAX, T2059_R66_MAX = 84, 180
T2059_G2_DMAX = F('0.013299')
K_CORES = 8
PLAN = ['A', 'B', 'A', 'B']
FAILS = []


def log(*a):
    print('[rt-fe1-t1 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return ok


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def parse_list(s):
    out = set()
    for part in s.strip().split(','):
        if not part:
            continue
        if '-' in part:
            a, b = part.split('-')
            out.update(range(int(a), int(b) + 1))
        else:
            out.add(int(part))
    return out


def topo(cpu):
    base = Path('/sys/devices/system/cpu/cpu%d/topology' % cpu)
    try:
        sib = parse_list((base / 'thread_siblings_list').read_text())
    except Exception:
        sib = None
    def rd(n):
        try:
            return int((base / n).read_text().strip())
        except Exception:
            return None
    return {'siblings': sib, 'core_id': rd('core_id'), 'pkg': rd('physical_package_id')}


def phys_key(t, cpu):
    if t['siblings']:
        return min(t['siblings'])
    return cpu


def source_checks():
    src = (ROOT / R681).read_text(errors='replace') if (ROOT / R681).exists() else ''
    s658 = (ROOT / R658).read_text(errors='replace') if (ROOT / R658).exists() else ''
    return {
        'r681_present': bool(src),
        'r681_split_is_half_of_sorted_affinity': ('half = len(avail) // 2' in src and 'set(avail[:half])' in src),
        'r681_l0_logical_only': ('not (g2_cpus & r66_cpus)' in src) and ('thread_siblings' not in src) and ('topology' not in src),
        'r658_pins_max_of_affinity': ('core = max(orig_aff)' in s658),
    }


BUSY = ('import hashlib,os,sys\n'
        'os.sched_setaffinity(0,{int(sys.argv[1])})\n'
        'b=bytes(range(256))*16\n'
        'h=hashlib.sha3_256\n'
        'while True:\n'
        '    b=h(b).digest()*128\n')


def run_h3(cpus, timeout=300):
    t = time.time()
    orig = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, cpus)
        cp = subprocess.run([sys.executable, str(ROOT / H3)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=timeout)
        rc, so = cp.returncode, cp.stdout or ''
    except subprocess.TimeoutExpired:
        rc, so = -9, ''
    finally:
        os.sched_setaffinity(0, orig)
    hj = {}
    i = so.find('{')
    if i >= 0:
        try:
            hj, _ = json.JSONDecoder().raw_decode(so[i:])
        except Exception:
            hj = {}
    return rc, hj, round(time.time() - t, 2)


def main():
    out = {'audit': 'Red-Team FE1-T1: SMT-sibling isolation of R6.8.1 concurrent FE-1 release gates',
           'file_sha256': {'H3': sha(H3), 'R681': sha(R681), 'R658': sha(R658)},
           'g_mix': str(G_MIX)}
    sc = source_checks()
    out['source_checks'] = sc
    need(sc['r681_present'], 'R6.8.1 source missing')

    # T0 topology
    avail = sorted(os.sched_getaffinity(0))
    tp = {c: topo(c) for c in avail}
    smt_known = all(t['siblings'] is not None for t in tp.values())
    smt_width = max((len(t['siblings']) for t in tp.values() if t['siblings']), default=1)
    phys = {c: phys_key(tp[c], c) for c in avail}
    n_phys = len(set(phys.values()))
    sib_plus = None
    if avail:
        offs = set()
        for c in avail:
            s = tp[c]['siblings'] or {c}
            for o in s:
                if o != c:
                    offs.add(abs(o - c))
        sib_plus = sorted(offs)[:4]
    log('T0 avail %d logical (%s..%s) | phys %d | smt width %d | sibling offsets %s | topo readable %s' % (
        len(avail), avail[0] if avail else '-', avail[-1] if avail else '-', n_phys, smt_width, sib_plus, smt_known))
    out['topology'] = {'logical': len(avail), 'physical': n_phys, 'smt_width': smt_width,
                       'sibling_offsets': sib_plus, 'readable': smt_known,
                       'min_cpu': avail[0] if avail else None, 'max_cpu': avail[-1] if avail else None}
    if not need(smt_known and len(avail) >= 2, 'T0 topology unreadable or <2 cpus'):
        print(json.dumps(dict(out, fails=FAILS), indent=1, default=str))
        print('FAIL: FE1-T1 | harness | %s' % FAILS)
        return 1

    # T1 rebuild R6.8.1 split
    half = len(avail) // 2
    g2, r66 = set(avail[:half]), set(avail[half:])
    g2_phys = {phys[c] for c in g2}
    r66_phys = {phys[c] for c in r66}
    shared = g2_phys & r66_phys
    tcore = max(r66)
    tcore_sib_in_g2 = sorted((tp[tcore]['siblings'] or set()) & g2)
    def sib_of(c):
        t = topo(c)
        return sorted(t['siblings']) if t['siblings'] else None
    t2059 = {'g2_max_84_siblings': sib_of(T2059_G2_MAX), 'r66_timing_core_180_siblings': sib_of(T2059_R66_MAX)}
    t2059['84_and_180_same_physical_core'] = bool(t2059['r66_timing_core_180_siblings']) and \
        T2059_G2_MAX in t2059['r66_timing_core_180_siblings']
    overlap = len(shared) > 0 or t2059['84_and_180_same_physical_core']
    out['r681_split_live'] = {'g2': [min(g2), max(g2), len(g2)], 'r66': [min(r66), max(r66), len(r66)],
                              'shared_physical_cores': len(shared),
                              'g2_physical_cores': len(g2_phys), 'r66_physical_cores': len(r66_phys),
                              'r658_timing_core': tcore, 'timing_core_siblings_in_g2': tcore_sib_in_g2,
                              'l0_passes_logically': not (g2 & r66)}
    out['r681_split_t2059'] = t2059
    log('T1 live split g2 %d..%d r66 %d..%d | shared phys %d / %d | timing core %d sib in g2 %s | T2059 84<->180 %s' % (
        min(g2), max(g2), min(r66), max(r66), len(shared), len(g2_phys), tcore, tcore_sib_in_g2,
        t2059['84_and_180_same_physical_core']))

    # T2 H3 under SMT contention
    pairs = {}
    for c in avail:
        s = tp[c]['siblings'] or {c}
        if len(s) >= 2 and s <= set(avail):
            pairs.setdefault(min(s), sorted(s))
    runs = []
    if len(pairs) >= K_CORES:
        chosen = sorted(pairs.values(), key=lambda s: s[0])[-K_CORES:]
        prim = {s[0] for s in chosen}
        sibs = [x for s in chosen for x in s[1:]]
        out['t2_cores'] = {'primary': sorted(prim), 'siblings': sibs}
        for i, arm in enumerate(PLAN):
            procs = []
            if arm == 'B':
                for s in sibs:
                    procs.append(subprocess.Popen([sys.executable, '-c', BUSY, str(s)],
                                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
                time.sleep(0.5)
            try:
                rc, hj, dt = run_h3(prim)
            finally:
                for p in procs:
                    p.kill()
                for p in procs:
                    try:
                        p.wait(timeout=5)
                    except Exception:
                        pass
            M = hj.get('model') or {}
            b = M.get('binding_delta')
            ok = rc == 0 and not hj.get('fails') and b is not None
            need(ok, 'T2 run %d arm %s rc %d verdict %s' % (i, arm, rc, hj.get('verdict')))
            row = {'arm': arm, 'rc': rc, 'verdict': hj.get('verdict'), 'runtime_s': dt,
                   'binding_delta': float(b) if b is not None else None}
            runs.append(row)
            log('T2 run %d arm %s rc %d %.1fs | binding %s%% | %s' % (
                i, arm, rc, dt, ('%.5f' % (100 * float(b))) if b is not None else '-', hj.get('verdict')))
    else:
        out['t2_cores'] = {'note': 'fewer than %d full SMT pairs available; contention arm skipped' % K_CORES}
        log('T2 skipped: %d SMT pairs' % len(pairs))
    out['h3_runs'] = runs

    A = [F(repr(r['binding_delta'])) for r in runs if r['arm'] == 'A' and r['binding_delta'] is not None]
    B = [F(repr(r['binding_delta'])) for r in runs if r['arm'] == 'B' and r['binding_delta'] is not None]
    stats = {}
    if A and B:
        mA, mB = sum(A) / len(A), sum(B) / len(B)
        stats = {'idle_mean_pct': float(100 * mA), 'contended_mean_pct': float(100 * mB),
                 'shift_pp': float(100 * (mB - mA)), 'contended_max_pct': float(100 * max(B)),
                 'contended_max_le_g_mix': max(B) <= G_MIX,
                 'margin_to_g_mix_pp': float(100 * (G_MIX - max(B))),
                 't2059_g2_dmax_pct': float(100 * T2059_G2_DMAX)}
    out['stats'] = stats

    if not overlap:
        verdict = 'FE1_T1_CLOSED_NO_SMT_OVERLAP'
    elif stats and stats['contended_max_le_g_mix']:
        verdict = 'FE1_T1_NONBLOCKING_SMT_OVERLAP_BOUNDED'
    elif stats:
        verdict = 'FE1_T1_OPEN_SMT_CONTENTION_BREAKS_G_MIX'
    else:
        verdict = 'FE1_T1_OPEN_SMT_OVERLAP_UNMEASURED'
    findings = []
    if overlap and sc['r681_l0_logical_only']:
        findings.append({'id': 'FE1-T1-F1', 'blocking': verdict.startswith('FE1_T1_OPEN'),
                         'text': 'R6.8.1 L0 accepts logically disjoint CPU sets that share physical SMT cores; '
                                 'require L0 to compare thread_siblings_list sets (or split by physical core).'})
    out['findings'] = findings
    out['verdict'] = verdict
    out['fails'] = FAILS
    out['scope'] = ['x86-64 RunPod host; other agents load uncontrolled in both arms',
                    'H3 run unchanged; R6.6/R6.5.8 port timing not re-measured (T2059 U max 39,600 ps vs B_ALLOW 145,706)',
                    '0 consensus bytes']
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('%s: FE1-T1 | %s | phys shared %d | 84<->180 %s | idle %s%% contended %s%% shift %s pp | G_MIX %.4f%% | findings %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, len(shared), t2059['84_and_180_same_physical_core'],
        ('%.4f' % stats['idle_mean_pct']) if stats else '-', ('%.4f' % stats['contended_mean_pct']) if stats else '-',
        ('%+.4f' % stats['shift_pp']) if stats else '-', 100 * float(G_MIX), [f['id'] for f in findings],
        out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())
