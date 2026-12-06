#!/usr/bin/env python3
# SIT-BIP-0304 R6.10.1 / SIT-BIP-0002 R6.5.F6 closure: Falcon 1,471 WU and FE-1 1,641 WU charges of record.
# Static, exact-rational, Z3-checked. 0 consensus bytes. No timing gate is rerun here.
# Lists Red-Team / release-lane files whose charge constants still carry superseded values.
import json, re, sys, time, hashlib
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path
import z3

T0 = time.time()
SELF = Path(__file__).resolve()
ROOT = SELF.parents[2]
ALPHA = Fr(3459, 5000000)
BLOCK = 4000000
LIM = BLOCK * ALPHA
FE_ANCHOR = 1602
C_FALCON = 1471
C_FE = 1641
D_MAX = Fr(163978, 10000000)
MARGIN = Fr(105, 100)

def gmix(c):
    return c * ALPHA - 1

def fe_rule(cf):
    return FE_ANCHOR + ceil(Fr(3, 2) * gmix(cf) / ALPHA)

def fe_work(cf):
    return FE_ANCHOR * ALPHA + Fr(3, 2) * gmix(cf)

def only_block(charge, work):
    n = BLOCK // charge
    return n, n * work

def pct(x):
    return round(float(x) * 100, 5)

checks = {}
falcon_work = 1 + MARGIN * D_MAX
few = fe_work(C_FALCON)
checks['A0_lim_2767_2'] = LIM == Fr(27672, 10)
checks['A1_gmix_1471_exact'] = gmix(C_FALCON) == Fr(88189, 5000000)
checks['A2_fe_rule_1468_gives_1636'] = fe_rule(1468) == 1636
checks['A3_fe_rule_1471_gives_1641'] = fe_rule(C_FALCON) == C_FE
checks['A4_falcon_1471_covers_dmax'] = MARGIN * D_MAX <= gmix(C_FALCON)
checks['A5_falcon_1470_fails_dmax'] = MARGIN * D_MAX > gmix(1470)
n1641, w1641 = only_block(C_FE, few)
n1640, w1640 = only_block(C_FE - 1, few)
n1636, w1636 = only_block(1636, few)
nf1471, wf1471 = only_block(C_FALCON, falcon_work)
nf1470, wf1470 = only_block(1470, falcon_work)
checks['A6_fe_only_1641_fits'] = w1641 <= LIM
checks['A7_fe_only_1640_breaks'] = w1640 > LIM
checks['A8_fe_1636_superseded'] = w1636 > LIM
checks['A9_falcon_only_1471_fits'] = wf1471 <= LIM
checks['A10_falcon_only_1470_breaks'] = wf1470 > LIM
checks['A11_per_item_work_le_charge_alpha'] = (falcon_work <= C_FALCON * ALPHA) and (few <= C_FE * ALPHA)

def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)

def z3_mixed():
    s = z3.Solver()
    nF, nE = z3.Ints('nF nE')
    wO = z3.Real('wO')
    s.add(nF >= 0, nE >= 0, wO >= 0)
    s.add(z3.ToReal(nF) * C_FALCON + z3.ToReal(nE) * C_FE + wO <= BLOCK)
    s.add(z3.ToReal(nF) * q(falcon_work) + z3.ToReal(nE) * q(few) + wO * q(ALPHA) > q(LIM))
    return str(s.check())

def z3_only(charge, work):
    s = z3.Solver()
    n = z3.Int('n')
    s.add(n >= 0, n * charge <= BLOCK)
    s.add(z3.ToReal(n) * q(work) > q(LIM))
    return str(s.check())

z = {
    'Z1_mixed_falcon1471_fe1641_other_priced': z3_mixed(),
    'Z2_fe_only_1640': z3_only(1640, few),
    'Z3_fe_only_1641': z3_only(C_FE, few),
    'Z4_falcon_only_1470': z3_only(1470, falcon_work),
    'Z5_falcon_only_1471': z3_only(C_FALCON, falcon_work),
    'Z6_fe_only_1636_new_gmix': z3_only(1636, few),
}
z_expect = {
    'Z1_mixed_falcon1471_fe1641_other_priced': 'unsat',
    'Z2_fe_only_1640': 'sat',
    'Z3_fe_only_1641': 'unsat',
    'Z4_falcon_only_1470': 'sat',
    'Z5_falcon_only_1471': 'unsat',
    'Z6_fe_only_1636_new_gmix': 'sat',
}
checks['Z_as_expected'] = all(z[k] == v for k, v in z_expect.items())

def read(rel):
    p = ROOT / rel
    if not p.exists():
        return None
    return p.read_text(encoding='utf-8', errors='replace')

F6 = 'specs/drafts/sit_bip_0002_fn_dsa_f6_contended_schedule_freeze.py'
F5 = 'specs/drafts/sit_bip_0002_fn_dsa_f5_smt_contended_reprice.py'
R69 = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
src = {k: read(k) for k in (F6, F5, R69)}
checks['S1_f6_present_1471_1641'] = bool(src[F6]) and '1471' in src[F6] and '1641' in src[F6]
checks['S2_f5_present_1471_1641'] = bool(src[F5]) and '1471' in src[F5] and '1641' in src[F5]
checks['S3_r69_present_1636'] = bool(src[R69]) and '1636' in src[R69]
info_f6_dmax_literal = bool(src[F6]) and ('1.63978' in src[F6] or '163978' in src[F6])

STALE = {'1468': 'Falcon pre-F5', '1636': 'FE-1 pre-R6.10', '1625': 'FE-1 G3 threshold', '1631': 'FE-1 G2 c_req'}
PAT = re.compile(r'^[ \t]*([A-Za-z_][A-Za-z0-9_]*)[ \t]*=[ \t]*(1468|1636|1625|1631)(?![0-9.])', re.M)
KEYS = ('FALCON', 'FE', 'C_', 'CHARGE', 'WU', 'PRICE')

def scan(paths):
    out = []
    for p in paths:
        if p.resolve() == SELF:
            continue
        try:
            t = p.read_text(encoding='utf-8', errors='replace')
        except Exception:
            continue
        hits = []
        for m in PAT.finditer(t):
            name, val = m.group(1), m.group(2)
            if any(k in name.upper() for k in KEYS):
                hits.append({'name': name, 'value': int(val), 'meaning': STALE[val]})
        if hits:
            out.append({'file': str(p.relative_to(ROOT)), 'stale_constants': hits})
    return out

rt = sorted((ROOT / 'implementation/redteam').glob('*.py'))
rel = sorted((ROOT / 'implementation/formal').glob('release_*.py'))
hand_rt = scan(rt)
hand_rel = scan(rel)
KEY_GATES = ['fe1_g2_r6510_reprice_signoff_gate.py', 'fe1_t1_smt_sibling_gate_isolation_audit.py', 'fn_dsa_512_t2_self_load_smt_grinding_audit.py', 'release_sr1_fe1_joint_work_z3.py', 'release_falcon_residual_weight_and_fe1_record_z3.py']
key_gate_status = {}
for g in KEY_GATES:
    hit = [h for h in hand_rt + hand_rel if h['file'].endswith(g)]
    key_gate_status[g] = [c['name'] + '=' + str(c['value']) for c in hit[0]['stale_constants']] if hit else []

typ = read('specs/drafts/SIT-BIP-0001.typ')
typ_counts = None
if typ is not None:
    typ_counts = {}
    for lit in ('1468', '1636', '1471', '1641'):
        typ_counts[lit] = len(re.findall(lit[0] + ',?' + lit[1:] + '(?![0-9])', typ))

fails = [k for k, v in checks.items() if not v]
verdict = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED' if not fails else 'R6101_FAIL'
receipt = {
    'rule': 'C_FE = 1602 + ceil(1.5*G_MIX(C_FALCON)/alpha), G_MIX(c) = c*alpha - 1, alpha = 3459/5e6',
    'charges_of_record': {'falcon_512_wu': C_FALCON, 'fe1_tapleaf_0xc4_wu': C_FE},
    'gmix_pct': {'1468': pct(gmix(1468)), '1470': pct(gmix(1470)), '1471': pct(gmix(1471))},
    'falcon_worst_work_fu': round(float(falcon_work), 7),
    'fe1_work_fu_at_falcon_1471': round(float(few), 7),
    'blocks': {
        'fe_only_1641': [n1641, round(float(w1641), 3)],
        'fe_only_1640': [n1640, round(float(w1640), 3)],
        'fe_only_1636': [n1636, round(float(w1636), 3)],
        'falcon_only_1471': [nf1471, round(float(wf1471), 3)],
        'falcon_only_1470': [nf1470, round(float(wf1470), 3)],
        'lim': float(LIM),
    },
    'z3': z,
    'checks': checks,
    'info_f6_contains_dmax_literal': info_f6_dmax_literal,
    'handoff': {
        'redteam_files_with_stale_charge_constants': hand_rt,
        'release_files_with_stale_charge_constants': hand_rel,
        'key_gates': key_gate_status,
        'sit_bip_0001_typ_mentions': typ_counts,
        'note': 'Historical sit_bip_0304 drafts keep superseded literals by design; only live gates and release checks need edits. Red-Team owns the FE1-G2 rerun at 1641.',
    },
    'sources_sha256': {k: (hashlib.sha256(v.encode()).hexdigest() if v else None) for k, v in src.items()},
    'scope': ['static; timing evidence is T2064/T2069/T2071/T2072 receipts', 'mixed Z1 assumes ML-DSA/SLH-DSA/filler work <= charge*alpha (prior adoption)', 'x86-64 only; T-118/T-047 reopen triggers unchanged'],
    'fails': fails,
    'verdict': verdict,
    'runtime_s': round(time.time() - T0, 3),
}
print(json.dumps(receipt, indent=1, default=str))
n_rt = len(hand_rt)
n_rel = len(hand_rel)
print(('PASS' if not fails else 'FAIL') + ': 0304-R6.10.1 | ' + verdict + ' | FE ' + str(fe_rule(1471)) + ' Falcon ' + str(C_FALCON) + ' | fe1641 ' + str(round(float(w1641), 2)) + ' fe1640 ' + str(round(float(w1640), 2)) + ' fe1636 ' + str(round(float(w1636), 2)) + ' vs LIM 2767.2 | z3 ' + json.dumps(z) + ' | handoff rt ' + str(n_rt) + ' rel ' + str(n_rel) + ' | key ' + json.dumps(key_gate_status) + ' | failed ' + str(fails))
sys.exit(1 if fails else 0)
