#!/usr/bin/env python3
# SIT-BIP-0501 R9.24: same-run ratio qualification for the frozen SR-1H constants (answers SR1-F53).
# R9.22-c qualified hosts in microseconds against the historical P = 209.77 ms (Turn 1712). Turn 1710
# measured that block at 232.88 ms, so R9.22's 1.05x margin was smaller than the drift between runs.
# R9.24 keeps every constant and replaces the evidence format with dimensionless same-run ratios:
#   r_h = max(c_cover,h, c_chain,h) / H*_h <= 1.2 * 1,664 / 4,000,000     = 4.992e-4
#   e_h = t_env,h / H*_h                   <= 1.2 * 1,280,000 / 4,000,000 = 0.384
# with the numerator and H*_h timed in one pinned run on host h. Z3 proves, with every cost written as a
# fraction of H*, that these caps keep every block <= 1.2 H* on any host (no absolute time appears), and
# that each cap is tight. The live host panel comes from Red-Team's F53 audit, run unchanged.
# 0 wire bytes, 0 constant changes. Surcharges are block space paid to miners, not a burn. v0.9 unaffected.
import json, os, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4000000
D, U_STAR, U_CHAIN, CLAIM, NMAX, STD = 1280000, 1425, 1664, 239, 255, 23
SIX5 = Fr(6, 5)
R_MAX = SIX5 * U_CHAIN / B
ENV_MAX = SIX5 * D / B
FILL_MAX = SIX5 / B
P_T1712_MS = Fr('209.77')
P_T1710_MS = Fr('232.88')
T_ENV_R920_MS = Fr('78.605')
T1835 = {'hstar_ms': '214.98', 'claim_cover_us': '99.30', 'chain_step_us': '28.25'}
F53 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r922_f53_same_run_reference_anchor_audit.py'
EPS = Fr(1, 10000)
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=6):
    return round(float(x), nd)


def find_json(s, key):
    dec = json.JSONDecoder()
    i = 0
    while True:
        i = s.find('{', i)
        if i < 0:
            return None
        try:
            j, _ = dec.raw_decode(s[i:])
            if isinstance(j, dict) and key in j:
                return j
        except ValueError:
            pass
        i += 1


need(CLAIM + U_STAR == U_CHAIN, 'claim charge 239+U* no longer equals U_chain')


# 1. Universal lemmas. Every cost is a fraction of the same-run H*, so H* cancels and the result is host-free.
#    Envelope charged exactly D (attacker-favourable); filler priced at the 1.2 ceiling density (over-approximates
#    every honest class, whose density is <= H*/B by the definition of H* as the max honest block).
def exceeds(cc, ch, env, fill, nmax=NMAX):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= 0, n >= e, n <= nmax * e, leg >= 0)
    s.add(D * e + (CLAIM + U_STAR) * n + U_CHAIN * e + leg <= B)
    R = z3.ToReal
    work = q(env) * R(e) + q(cc) * R(n) + q(ch) * R(e) + q(fill) * R(leg)
    s.add(work > q(SIX5))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'filler_wu': m[leg].as_long()}
    return out


lemmas = {
    'U1_ratio_caps_hold_every_host': exceeds(R_MAX, R_MAX, ENV_MAX, FILL_MAX),
    'U2_ratio_caps_hold_std23_carriers': exceeds(R_MAX, R_MAX, ENV_MAX, FILL_MAX, STD),
}
for k, v in lemmas.items():
    need(v['result'] == 'unsat', k + ' not unsat')
tight = {
    'T1_claim_cap_plus_1e-4': exceeds(R_MAX * (1 + EPS), R_MAX, ENV_MAX, FILL_MAX),
    'T2_chain_cap_plus_1e-4': exceeds(R_MAX, R_MAX * (1 + EPS), ENV_MAX, FILL_MAX),
    'T3_env_cap_plus_1e-4': exceeds(R_MAX, R_MAX, ENV_MAX * (1 + EPS), FILL_MAX),
}
for k, v in tight.items():
    need(v['result'] == 'sat', k + ' not sat (cap not tight)')

# 2. Host panel: Red-Team F53 run unchanged (same-run H*, claim cover inside bitcoind, chain step).
f53, src = None, 'published_T1835'
if os.environ.get('SITOSHI_SKIP_F53') != '1' and F53.exists():
    try:
        r = subprocess.run([sys.executable, str(F53)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
        j = find_json(r.stdout, 'audit')
        if r.returncode == 0 and j is not None and j.get('status') == 'PASS':
            f53, src = j, 'live_F53'
        else:
            notes.append('F53 rc=%d status=%s; using Turn 1835 published median' % (r.returncode, j.get('status') if j else None))
    except Exception as ex:
        notes.append('F53 unavailable (%s); using Turn 1835 published median' % type(ex).__name__)
else:
    notes.append('F53 skipped or missing; using Turn 1835 published median')


def host_panel(label, hstar_ms, cover_us, chain_us):
    h = Fr(str(hstar_ms)) * 10**6
    cc = Fr(str(cover_us)) * 1000
    ch = Fr(str(chain_us)) * 1000
    rh = max(cc, ch) / h
    return {'label': label, 'hstar_ms': f(h / 10**6, 4), 'claim_cover_us': f(cc / 1000, 3), 'chain_step_us': f(ch / 1000, 3),
            'r_cover': f(cc / h, 8), 'r_chain': f(ch / h, 8), 'r_h': f(rh, 8), 'r_max': f(R_MAX, 8),
            'qualifies': rh <= R_MAX, 'headroom_x': f(R_MAX / rh, 4),
            'hstar_floor_ms': f(max(cc, ch) / R_MAX / 10**6, 3)}


panels = {}
same_run = False
if f53:
    same_run = str(f53.get('claim_cover_source', '')).startswith('F51 live')
    for key in ('median', 'stress'):
        p = f53['panels'][key]
        d = host_panel(p['label'], p['hstar_ms'], p['claim_cover_us'], p['chain_step_us'])
        d['f53_frozen_holds'] = bool(p['frozen_holds'])
        need(not (d['qualifies'] and not d['f53_frozen_holds']), key + ': ratio qualifies but F53 Z3 found an overrun')
        panels[key] = d
    floor_f53 = Fr(str(f53['frozen_holds_while_hstar_ms_at_least']))
    need(abs(Fr(str(panels['stress']['hstar_floor_ms'])) - floor_f53) <= Fr(1, 10),
         'H* floor %.3f ms disagrees with F53 %.3f ms' % (panels['stress']['hstar_floor_ms'], float(floor_f53)))
    if not same_run:
        notes.append('F53 claim cover was a fallback, not same-run; host panel is diagnostic only')
else:
    panels['median'] = host_panel('Turn 1835 published median', T1835['hstar_ms'], T1835['claim_cover_us'], T1835['chain_step_us'])
host_qualified = same_run and all(p['qualifies'] for p in panels.values())

# 3. Envelope ratio e_h = t_env / H*. D was priced from R9.20's 78.605 ms against historical P.
e_hist = T_ENV_R920_MS / P_T1712_MS
need(e_hist <= ENV_MAX, 'historical t_env/P exceeds 0.384; D under-covers even on its own basis')
env = {'cap': f(ENV_MAX, 4), 't_env_ms_R920': float(T_ENV_R920_MS),
       'e_vs_P_T1712': f(e_hist, 5), 'headroom_vs_P_T1712_x': f(ENV_MAX / e_hist, 4),
       'P_drift_T1710_over_T1712': f(P_T1710_MS / P_T1712_MS, 4),
       'status': 'PENDING_G4_SAME_RUN'}
if f53:
    hl = Fr(str(f53['panels']['median']['hstar_ms']))
    env['e_vs_live_Hstar_cross_run'] = f(T_ENV_R920_MS / hl, 5)
    env['headroom_vs_live_Hstar_cross_run_x'] = f(ENV_MAX / (T_ENV_R920_MS / hl), 4)
notes.append('D headroom vs historical P is %.4fx, thinner than the 1.05x R9.22 margin; G4 must time t_env and H* in one run' % float(ENV_MAX / e_hist))

rule_text = {
    'R9.24-a': 'R9.22-c qualification is restated as same-run ratios. On host h, in one pinned run, time H*_h = max over the W1 honest blocks (1,024 ML-DSA-44, 2,306 Falcon-padded-512, 496 SLH-DSA-128s), the per-claim cover c_cover,h (CKDpub + BIP-86 taptweak + script compare, libsecp256k1), the shared chain step c_chain,h and the full SR-1H receiver t_env,h.',
    'R9.24-b': 'Host h qualifies iff r_h = max(c_cover,h, c_chain,h)/H*_h <= 1.2*1,664/4,000,000 = 4.992e-4 and e_h = t_env,h/H*_h <= 1.2*1,280,000/4,000,000 = 0.384. No absolute microsecond figure and no historical P enters the test.',
    'R9.24-c': 'Under these caps no block within 4,000,000 charged WU exceeds 1.2*H*_h on any host (Z3 U1/U2 unsat, homogeneous in H*). Each cap is exact: raising any one by 1e-4 admits an overrun (T1-T3 sat). A host that fails raises the constants before activation per R9.22-c.',
    'R9.24-d': 'Constants D=1,280,000, U*=1,425, U_chain=1,664 and every wire byte are unchanged and remain frozen for v0.10. The SR-1H pricing loop is closed. Further SR-1H work is the verifier gates G4 (same-run receiver at n=255) and F36 (independent end-to-end verifier).',
}

verdict = ('SR1-F53 counter-fix adopted as R9.24. Host panel (%s): r_h median %s vs cap %.6g%s.' % (
    src, panels['median']['r_h'], float(R_MAX),
    ('; stress %s' % panels['stress']['r_h']) if 'stress' in panels else ''))
status = 'PASS' if not fails else 'FAIL'
out = {
    'rule': 'SIT-BIP-0501 R9.24 same-run ratio qualification (answers SR1-F53; 0 bytes, 0 constant changes)',
    'caps': {'r_max': f(R_MAX, 8), 'env_max': f(ENV_MAX, 4), 'filler_density_model': '1.2/B (attacker-favourable)'},
    'lemmas': lemmas,
    'tightness': tight,
    'host_panel_source': src,
    'same_run_certificate': same_run,
    'host_panels': panels,
    'host_qualified': host_qualified,
    'envelope_ratio': env,
    'rule_text': rule_text,
    'remaining_gates': ['G4 same-run SR-1H receiver at n=255 (e_h)', 'F36 independent end-to-end verifier',
                        'consumer-host shards reporting r_h and e_h (V2 T-0501-RH)'],
    'verdict': verdict,
    'scope': 'Reference RunPod host via F53 (one server core; Falcon/SLH through the liboqs Python binding inflates H*, which favours the rule). The universal lemmas are host-free. No consumer CPUs measured here. v0.9 unaffected.',
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: R9.24 r_max=%.6g env_max=0.384 | U1 %s U2 %s | T1 %s T2 %s T3 %s | src=%s same_run=%s r_h(med)=%s qualified=%s | D headroom vs P %.4fx' % (
    status, float(R_MAX), lemmas['U1_ratio_caps_hold_every_host']['result'], lemmas['U2_ratio_caps_hold_std23_carriers']['result'],
    tight['T1_claim_cap_plus_1e-4']['result'], tight['T2_chain_cap_plus_1e-4']['result'], tight['T3_env_cap_plus_1e-4']['result'],
    src, same_run, panels['median']['r_h'], host_qualified, float(ENV_MAX / e_hist)))
sys.exit(0 if status == 'PASS' else 1)
