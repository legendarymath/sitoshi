#!/usr/bin/env python3
'''RT-Q3D.6: lock SIT-BIP-0002's MAYO/OV/QRUOV charge table with no timing input.

RT-Q3D.5 (T2316) printed RTQ3D5_E4_CLOSED: at C_ref = E4 FROZEN_REF and
C_first = max(witness(sig)+witness(pk), C_ref), every timed block shape held the 1.2x cap.
Its report also showed 2 candidates whose E4 first-spend charge still comes from a live E2 run
(max(live, FROZEN_REF)). A live input only raises a charge, so it is not a DoS hole. It is a
consensus-split hazard: two nodes with different timings can disagree on whether one block fits
in 4,000,000 WU.

RT-Q3D.6 locks the timing-free table:
  S1 RT-Q3D.5 runs RUNS times unchanged; every run exits 0, prints RTQ3D5_E4_CLOSED and passes G1..G5;
  S2 each charge is recomputed from liboqs byte lengths and the E4 FROZEN_REF AST alone, and every
     run's frozen_ref_wu / floor_first_wu / sig_B / pk_B must equal it exactly;
  S3 in every run, min(ref_headroom, first_headroom) >= 1 + max Falcon-control noise over all runs;
  S4 in every run, the worst R_adv_tau <= cap_rel;
  S5 the RT-Q3D.5 and E4 source hashes are identical across runs and match the files on disk.
It also reports, without gating, a concrete split block for every candidate whose live E4
first-spend charge differed between runs.

Exit convention (same as RT-Q3D.5): exit 0 iff the harness is valid (all RUNS subprocesses ran
and parsed); the token, not the exit code, carries the verdict:
  RTQ3D6_TABLE_SEALED iff S1..S5 all hold, else RTQ3D6_NOT_SEALED.
Exit 1 on harness failure. The gates themselves are not relaxed.
'''
import ast, hashlib, json, subprocess, sys, time, warnings
warnings.filterwarnings('ignore')
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
Q5 = HERE / 'rt_q3d5_e4_floor_first_closure_gate.py'
E4 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
E6 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e6_frozen_charge_rtq3d4_rrmax_freeze.py'
B = 4_000_000
RUNS = 3
TOKEN_IN = 'RTQ3D5_E4_CLOSED'
E4_LIVE_LINE = "max(live[a]['cf'], FROZEN_REF[a])"


def die(msg, extra=None, code=1):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: RT-Q3D.6 harness | ' + msg)
    sys.exit(code)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def sha16(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def frozen_ref():
    tree = ast.parse(E4.read_text())
    for n in tree.body:
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'FROZEN_REF' for t in n.targets):
            return {str(k): int(v) for k, v in ast.literal_eval(n.value).items()}
    return None


def parse(stdout):
    lines = stdout.splitlines()
    idx = [i for i, l in enumerate(lines) if l.startswith('PASS: RT-Q3D.5')]
    if not idx:
        raise ValueError('no PASS line')
    idx = idx[-1]
    opens = [i for i in range(idx) if lines[i] == '{']
    closes = [i for i in range(idx) if lines[i] == '}']
    if not opens or not closes:
        raise ValueError('no top-level JSON')
    s, e = opens[-1], closes[-1]
    return json.loads('\n'.join(lines[s:e + 1])), lines[idx]


def main():
    T0 = time.time()
    for p in (Q5, E4):
        if not p.exists():
            die('missing source', str(p))
    import oqs
    frozen = frozen_ref()
    if not frozen:
        die('E4 FROZEN_REF not parseable')
    q5_disk, e4_disk = sha16(Q5), sha16(E4)

    runs, lines = [], []
    for k in range(RUNS):
        p = subprocess.run([sys.executable, str(Q5)], cwd=str(ROOT), capture_output=True, text=True, timeout=1200)
        if p.returncode != 0:
            die('RT-Q3D.5 run %d rc=%d' % (k, p.returncode), (p.stdout[-800:], p.stderr[-400:]))
        try:
            rep, line = parse(p.stdout)
        except Exception as ex:
            die('RT-Q3D.5 run %d unparseable: %s' % (k, str(ex)[:120]), p.stdout[-800:])
        runs.append(rep)
        lines.append(line)

    algs = sorted(frozen)
    sealed, indep = {}, {}
    for a in algs:
        with oqs.Signature(a) as s:
            d = s.details
        sl, pl = int(d['length_signature']), int(d['length_public_key'])
        wr = cs(sl) + sl
        wf = wr + cs(pl) + pl
        cr = max(frozen[a], wr)
        cf = max(wf, cr)
        indep[a] = {'sig_B': sl, 'pk_B': pl, 'sig_witness_wu': wr, 'first_witness_wu': wf}
        sealed[a] = {'charge_ref_wu': cr, 'charge_first_wu': cf}
    seal_hash = hashlib.sha256(json.dumps(sealed, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

    s1, s2, s3, s4, s5 = [], [], [], [], []
    noise_max = max(float(r['control_noise']) for r in runs)
    head_min, worst_all, live = {}, [], {a: [] for a in algs}
    head_by_run = {a: [] for a in algs}
    tokens_by_run = []
    for k, r in enumerate(runs):
        tokens_by_run.append(r.get('token'))
        if r.get('token') != TOKEN_IN or not all((r.get('gates') or {}).values()):
            s1.append({'run': k, 'token': r.get('token'), 'gates': r.get('gates')})
        tab = {t['alg']: t for t in r.get('table', [])}
        if sorted(tab) != algs:
            s2.append({'run': k, 'algs': sorted(tab)})
        for a in algs:
            t = tab.get(a)
            if t is None:
                head_by_run[a].append(None)
                continue
            got = (int(t['frozen_ref_wu']), int(t['floor_first_wu']), int(t['sig_B']), int(t['pk_B']))
            want = (sealed[a]['charge_ref_wu'], sealed[a]['charge_first_wu'], indep[a]['sig_B'], indep[a]['pk_B'])
            if got != want:
                s2.append({'run': k, 'alg': a, 'got': got, 'want': want})
            hr = [t.get('ref_headroom'), t.get('first_headroom')]
            if any(h is None for h in hr):
                s3.append({'run': k, 'alg': a, 'headroom': hr})
                head_by_run[a].append(None)
                continue
            h = min(float(x) for x in hr)
            head_by_run[a].append(round(h, 4))
            head_min[a] = min(head_min.get(a, h), h)
            live[a].append(t.get('e2_live_first_wu'))
        cap = float(r['cap_rel'])
        w = float(r['worst'][1]) if r.get('worst') else None
        worst_all.append([k] + (list(r['worst']) if r.get('worst') else [None]))
        if w is None or w > cap:
            s4.append({'run': k, 'worst': r.get('worst'), 'cap': cap})
        src = r.get('source_sha256_16') or {}
        if src.get('self') != q5_disk or src.get('E4') != e4_disk:
            s5.append({'run': k, 'src': src, 'disk': {'self': q5_disk, 'E4': e4_disk}})
    for a, h in head_min.items():
        if h < 1 + noise_max:
            s3.append({'alg': a, 'min_headroom': round(h, 4), 'need': round(1 + noise_max, 4)})

    split = []
    for a in algs:
        vals = sorted({int(v) for v in live[a] if v is not None})
        if len(vals) < 2:
            continue
        ca, cb = max(vals[0], frozen[a]), max(vals[-1], frozen[a])
        if ca == cb:
            continue
        n = B // ca
        split.append({'alg': a, 'e4_first_node_a_wu': ca, 'e4_first_node_b_wu': cb, 'first_spends': n,
                      'charged_node_a': n * ca, 'charged_node_b': n * cb, 'splits': n * cb > B})

    e4_text = E4.read_text()
    e6_text = E6.read_text() if E6.exists() else ''
    gates = {'S1_three_tokens': not s1, 'S2_bytes_only_table_matches': not s2,
             'S3_headroom_over_noise': not s3, 'S4_worst_le_cap': not s4, 'S5_sources_stable': not s5}
    ok = all(gates.values())
    token = 'RTQ3D6_TABLE_SEALED' if ok else 'RTQ3D6_NOT_SEALED'
    runs_closed = sum(1 for t in tokens_by_run if t == TOKEN_IN)
    report = {
        'spec': 'RT-Q3D.6 timing-free charge-table lock for SIT-BIP-0002 R6.5 MAYO/OV/QRUOV',
        'runs': RUNS, 'runs_closed': runs_closed, 'rtq3d5_tokens_by_run': tokens_by_run,
        'rtq3d5_lines': lines,
        'rule': 'C_ref = max(E4 FROZEN_REF, witness(sig)); C_first = max(witness(sig)+witness(pk), C_ref); compactsize witness framing; no timing input',
        'sealed_table': sealed, 'sealed_table_sha256': seal_hash, 'byte_inputs': indep,
        'min_headroom_over_runs': {a: round(h, 4) for a, h in sorted(head_min.items())},
        'headroom_by_run': head_by_run,
        'noise_max': round(noise_max, 5), 'worst_by_run': worst_all,
        'e2_live_first_by_run': live, 'e4_live_rule_split_witnesses': split,
        'e4_live_first_rule_in_source': E4_LIVE_LINE in e4_text,
        'e6_inherits_live_first': 'E2 live first' in e6_text,
        'architect_action': 'Replace E4 rows[a]["cf"] = max(live cf, FROZEN_REF) with the sealed constants; cite sealed_table_sha256. If NOT_SEALED: raise FROZEN_REF for every alg in failures.S3 / failures.S4 and rerun until runs_closed == runs.',
        'failures': {'S1': s1, 'S2': s2, 'S3': s3, 'S4': s4, 'S5': s5},
        'gates': gates, 'verdict_ok': ok, 'token': token,
        'exit_convention': 'exit 0 iff harness valid; token carries verdict (as RT-Q3D.5)',
        'source_sha256_16': {'RTQ3D5': q5_disk, 'E4': e4_disk, 'E6': sha16(E6), 'self': sha16(__file__)},
        'scope': 'One host, one pinned core, via unchanged RT-Q3D.5/RT-Q3D.3. q31 QRUOV stays unpriced. Price-only; enables nothing; 0 consensus bytes. Cross-CPU via T-Q3D3-RR-CACHE-XCPU.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print('PASS: RT-Q3D.6 harness | %s | verdict %s | runs closed %d/%d | table sha256 %s | min headroom %s | noise_max %.4f | split witnesses %d | e4 live rule in source %s | %.1fs' % (
        token, 'SEALED' if ok else 'NOT_SEALED', runs_closed, RUNS, seal_hash[:16],
        min(head_min.values()) if head_min else None, noise_max, len(split),
        report['e4_live_first_rule_in_source'], time.time() - T0))
    sys.exit(0)


if __name__ == '__main__':
    main()
