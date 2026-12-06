#!/usr/bin/env python3
# SIT-BIP-0002 R6.5.M4: freeze the SLH-DSA-128s charge of record after R6.5.M3.
# M3 (T2094) repriced SLH to >= 7,976 WU from one live run whose receipt was never archived.
# M4 runs M3's unchanged source twice back to back, reprices each run's k* independently with M2's
# rule, and freezes C_SLH = max(run prices, 7,976). ML-DSA-44 is frozen the same way (floor 3,256).
# Z3 checks the frozen joint record (Falcon 1471, FE-1 1641, ML, SLH) at the worst k* across runs.
# It also lists files that still carry the stale 7,859 SLH literal for the Release Editor.
# Consensus delta: one constant (C_SLH); 0 witness bytes.
# Fix (rev 2): M3's receipt is located inside stdout with a JSON raw decoder, so library banners or
# native output around it no longer make a passing run look unparseable. Extra stdout is recorded,
# and a failed parse saves stdout and stderr for diagnosis.
import os, sys, re, json, time, hashlib, subprocess, importlib.util
from fractions import Fraction as Fr

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
M2_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py')
M3_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_m3_slh_contended_reprice.py')
N_RUNS = int(os.environ.get('R65M4_RUNS', '2'))
RUN_TIMEOUT = 300
ARCH_SLH = Fr(1177911, 1000000)
ARCH_ML = Fr(942333, 1000000)
SLH_FLOOR_M3 = 7976
NL = chr(10)
M3_RECEIPT_KEYS = ('record_in', 'checks', 'fails', 'rule')

def log(msg):
    sys.stderr.write('[0002-m4 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()

_spec = importlib.util.spec_from_file_location('r65m2_m4', M2_PATH)
m2 = importlib.util.module_from_spec(_spec)
sys.modules['r65m2_m4'] = m2
_spec.loader.exec_module(m2)

def k_trig(c, w):
    return 1 + (Fr(c) * m2.ALPHA / w - 1) / m2.SPREAD

def works(k_ml, k_slh):
    return dict(m2.WK, ML=m2.W_ML * m2.factor(k_ml), SLH=m2.W_SLH * m2.factor(k_slh))

def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()

checks = {}
checks['S1_record_in'] = (m2.C_FA, m2.C_FE, m2.C_ML, m2.C_SLH) == (1471, 1641, 3256, 7859)
checks['S2_arch_prices_7976'] = m2.creq(ARCH_SLH, m2.W_SLH) == SLH_FLOOR_M3
checks['S3_arch_ml_within_3256'] = m2.creq(ARCH_ML, m2.W_ML) <= 3256
receipt = {'rule': 'C_SLH := max(7,859, 7,976, price(k*_run_i) for each M3 rerun); C_ML := max(3,256, price(k*_ML_run_i)); price(k) = ceil((2306/H)*(1+1.05*(k-1))/alpha)',
           'sources_sha256': {'m2': sha(M2_PATH), 'm3': sha(M3_PATH)}, 'runs': []}

def parse_m3(out):
    # Return (receipt, summary_line, noise_text) for the last M3 receipt object in stdout, else None.
    dec = json.JSONDecoder()
    best = None
    for m in re.finditer(r'(?m)^\{', out):
        try:
            obj, end = dec.raw_decode(out, m.start())
        except ValueError:
            continue
        if isinstance(obj, dict) and all(k in obj for k in M3_RECEIPT_KEYS):
            best = (obj, m.start(), end)
    if best is None:
        return None
    obj, start, end = best
    tail_lines = [ln.strip() for ln in out[end:].splitlines() if ln.strip()]
    summary = next((ln for ln in tail_lines if ln.startswith(('PASS: R6.5.M3', 'FAIL: R6.5.M3'))), None)
    noise = out[:start] + NL.join(ln for ln in tail_lines if ln != summary)
    return obj, summary, noise.strip()

def k_from(rc, alg):
    src = (rc.get('k_star_source') or {}).get(alg)
    if src == 'm2_archive':
        return ARCH_SLH if alg == 'SLH' else ARCH_ML
    return Fr(rc['k_star'][alg])

runs = []
for i in range(N_RUNS):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, M3_PATH], cwd=ROOT, capture_output=True, text=True, timeout=RUN_TIMEOUT)
        rc_code, out, err = p.returncode, p.stdout or '', p.stderr or ''
    except subprocess.TimeoutExpired as e:
        rc_code = 'timeout'
        out = e.stdout.decode('utf-8', 'replace') if isinstance(e.stdout, bytes) else (e.stdout or '')
        err = e.stderr.decode('utf-8', 'replace') if isinstance(e.stderr, bytes) else (e.stderr or '')
    parsed = parse_m3(out) if out else None
    rec = {'run': i, 'rc': rc_code, 'seconds': round(time.time() - t, 1), 'stdout_chars': len(out)}
    if parsed:
        rc, summary, noise = parsed
        rec['summary_line'] = summary
        rec['stdout_noise'] = {'chars': len(noise), 'head': noise[:300], 'tail': noise[-300:]} if noise else None
        rec['verdict'] = rc.get('verdict')
        rec['fails'] = rc.get('fails')
        rec['k_star'] = rc.get('k_star')
        rec['k_star_source'] = rc.get('k_star_source')
        rec['worst_hi95_by_arm'] = rc.get('worst_hi95_by_arm')
        rec['m3_price'] = rc.get('price_of_record')
        rec['pairs_used'] = len(rc.get('pairs_used') or [])
        if rc.get('k_star') and rc.get('price_of_record'):
            k_s, k_m = k_from(rc, 'SLH'), k_from(rc, 'ML')
            rec['indep_price'] = {'slh': max(m2.C_SLH, m2.creq(k_s, m2.W_SLH)), 'ml': max(m2.C_ML, m2.creq(k_m, m2.W_ML))}
            rec['_k'] = (k_s, k_m)
    else:
        rec['parse_error'] = 'no M3 receipt object found in stdout'
        rec['stdout_head'] = out[:600]
        rec['stdout_tail'] = out[-600:]
        rec['stderr_tail'] = err[-600:]
    runs.append(rec)
    log('run %d rc %s | %s | k* %s | m3 price %s | indep %s | noise %s | %.1fs' % (i, rc_code, rec.get('verdict'), json.dumps(rec.get('k_star')), json.dumps(rec.get('m3_price')), json.dumps(rec.get('indep_price')), (rec.get('stdout_noise') or {}).get('chars', 0), rec['seconds']))
    if 'parse_error' in rec:
        log('run %d stdout tail: %s' % (i, rec['stdout_tail'][-300:].replace(NL, ' | ')))
        log('run %d stderr tail: %s' % (i, rec['stderr_tail'][-300:].replace(NL, ' | ')))

good = [r for r in runs if r['rc'] == 0 and '_k' in r and not str(r.get('verdict', '')).startswith('R65M3_UNRESOLVED')]
checks['L1_all_runs_pass'] = len(good) == N_RUNS
checks['L1b_m3_receipt_self_consistent'] = all((r.get('fails') == []) and str(r.get('summary_line') or '').startswith('PASS: R6.5.M3') for r in good)
checks['L2_indep_price_matches_m3'] = all(r['indep_price']['slh'] == r['m3_price']['slh_dsa_128s'] and r['indep_price']['ml'] == r['m3_price']['ml_dsa_44'] for r in good)

if good:
    k_slh_all = max(max(r['_k'][0] for r in good), ARCH_SLH)
    k_ml_all = max(max(r['_k'][1] for r in good), ARCH_ML)
    c_slh = max([m2.C_SLH, SLH_FLOOR_M3] + [r['indep_price']['slh'] for r in good])
    c_ml = max([m2.C_ML] + [r['indep_price']['ml'] for r in good])
    rec_new = dict(m2.CH, ML=c_ml, SLH=c_slh)
    wk = works(k_ml_all, k_slh_all)
    Z = {'Z1_frozen_record_at_worst_k': m2.z3_joint(rec_new, wk),
         'Z2_old_record_at_worst_k': m2.z3_joint(m2.CH, wk),
         'Z3_slh_only_c_minus_1': m2.z3_joint({'SLH': c_slh - 1}, {'SLH': wk['SLH']})}
    checks['P1_frozen_unsat'] = Z['Z1_frozen_record_at_worst_k'] == 'unsat'
    checks['P2_old_7859_breaks'] = Z['Z2_old_record_at_worst_k'] == 'sat'
    checks['P3_covers_every_run'] = all(r['_k'][0] <= k_trig(c_slh, m2.W_SLH) for r in good)
    checks['P4_at_least_7976'] = c_slh >= SLH_FLOOR_M3
    live_slh = [float(r['_k'][0]) for r in good if (r.get('k_star_source') or {}).get('SLH') == 'live']
    receipt['frozen_record'] = {'falcon_512': m2.C_FA, 'fe1_0xc4': m2.C_FE, 'ml_dsa_44': c_ml, 'slh_dsa_128s': c_slh}
    receipt['worst_k'] = {'SLH': float(k_slh_all), 'ML': float(k_ml_all)}
    receipt['slh_run_to_run_spread'] = (max(live_slh) - min(live_slh)) if len(live_slh) >= 2 else None
    receipt['slh_reopen_trigger_k'] = float(k_trig(c_slh, m2.W_SLH))
    receipt['slh_headroom_k'] = float(k_trig(c_slh, m2.W_SLH) - k_slh_all)
    receipt['ml_reopen_trigger_k'] = float(k_trig(c_ml, m2.W_ML))
    receipt['slh_block_density'] = {'at_7859': m2.BLOCK // 7859, 'at_frozen': m2.BLOCK // c_slh}
    receipt['slh_surcharge_wu_per_check'] = c_slh - 7859
    receipt['z3'] = Z
    receipt['ml_handoff'] = 'none: ML-DSA-44 stays 3,256' if c_ml == m2.C_ML else ('ML-DSA-44 rises to %d: W3.4 ML-binding ceilings and SR-1 carrier charge must be recomputed' % c_ml)
    receipt['verdict'] = 'R65M4_SLH_FROZEN_%d_ML_%d' % (c_slh, c_ml)

stale = []
pat = re.compile('(?<![0-9,])7,?859(?![0-9])')
skip = {os.path.basename(M2_PATH), os.path.basename(M3_PATH), os.path.basename(__file__)}
for base in ('specs/drafts', 'specs/proposals', 'implementation'):
    d = os.path.join(ROOT, base)
    for dp, _, fs in os.walk(d):
        for f in fs:
            if f in skip or not f.endswith(('.py', '.typ', '.json', '.md')):
                continue
            fp = os.path.join(dp, f)
            try:
                if pat.search(open(fp, encoding='utf-8', errors='ignore').read()):
                    stale.append(os.path.relpath(fp, ROOT))
            except Exception:
                pass
stale.sort()
receipt['stale_7859_literal_files'] = {'count': len(stale), 'first_25': stale[:25]}

for r in runs:
    r.pop('_k', None)
receipt['runs'] = runs
fails = [k for k, v in checks.items() if not v]
receipt['checks'] = checks
receipt['fails'] = fails
if fails:
    receipt['verdict'] = 'R65M4_FAIL'
receipt['scope'] = ['x86-64 pod; M3 source unchanged (sha recorded); runs are sequential on the same core layout',
                    'run-to-run spread is from 2 runs only; T-119S federation shards supply cross-CPU coverage',
                    'Falcon grinding stays priced by F6/S3 at 1,471 WU; FE-1 at 1,641 WU',
                    'M3 receipt is located in stdout by JSON raw-decode; any surrounding stdout is reported per run as stdout_noise']
receipt['runtime_s'] = round(time.time() - T0, 1)
print(json.dumps(receipt, indent=1, default=str))
print(('PASS' if not fails else 'FAIL') + ': R6.5.M4 | ' + str(receipt.get('verdict')) + ' | frozen ' + json.dumps(receipt.get('frozen_record')) + ' | worst k ' + json.dumps(receipt.get('worst_k')) + ' | spread ' + str(receipt.get('slh_run_to_run_spread')) + ' | headroom ' + str(receipt.get('slh_headroom_k')) + ' | z3 ' + json.dumps(receipt.get('z3')) + ' | stale ' + str(len(stale)) + ' | failed ' + str(fails) + ' | ' + str(receipt['runtime_s']) + ' s')
sys.exit(1 if fails else 0)
