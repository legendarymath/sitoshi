#!/usr/bin/env python3
# Red-Team FE1-C2 (SIT-BIP-0304, FE-1 tapleaf 0xc4): release lane must use one FE-1 charge.
#
# FE1-C1 (T2056) names C_FE = 1,636 WU as the charge of record. 1,636 is the largest
# price any Red-Team gate released (FE1-G2), and it reserves 1.5x the grinding trigger G_MIX.
# Two release-lane checks model FE-1 work differently:
#   release_sr1_fe1_joint_work_z3.py (T2051): W = (1602a + 1.5 G_MIX)/2306  (~1,635.74 WU-eq)
#   release_t005_five_reports_at_g3_z3.py (T2055): W = (1602a + 1.0 G_MIX)/2306 (~1,624.50 WU-eq), charged 1,625
# If FE-1 is charged 1,625 under the 1.5x work model, a block can exceed 1.2x honest work.
#
# Checks:
#   A  exact WU equivalents of both work models
#   B  Z3: breach at 1,625 under the 1.5x model (sat, with a witness), none at 1,636 (unsat),
#      none at 1,625 under the 1x model (unsat). The disagreement is the work model alone.
#   C  scan release_*.py and SIT-BIP-0001.typ for FE-1 charges in code below the charge of record
#   D  rerun the five T-005 digest rows at 1,636 WU with the 1.5x model (own code)
# Exit 0 when A, B and D give the expected math. Release-text findings are reported, not
# hidden, and drive the verdict string. Exit 1 only if the model itself breaks.
import hashlib, json, re, sys, time
from fractions import Fraction as F
from pathlib import Path
import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()


def log(m):
    print(f'[rt-fe1-c2 {time.time() - T0:6.2f}s] {m}', file=sys.stderr, flush=True)


LIM = 4_000_000
DENSITY = F(6, 5) / LIM
FALCON_H = 2306
ALPHA = F(3459, 5_000_000)
G_MIX = 1468 * ALPHA - 1
C_ANCHOR = 1602
C_RECORD = 1636           # FE1-C1 canonical (T2056)
C_G3 = 1625               # FE1-G3 release / T2055 charge
STAR = F(550467, 500000)
ANCHOR_PS = F(171367, 5) * 1000
ENV = 145706 + 3320 + 2 * 51092

W_1X = (C_ANCHOR * ALPHA + G_MIX) / FALCON_H
W_15X = (C_ANCHOR * ALPHA + F(3, 2) * G_MIX) / FALCON_H

RESERVE, CARRIER, RECEIVER_WORK = 2_560_000, 2_563_861, F(768, 1000)
REPORTS = ((354, 3200000, '1100.8310750959613'), (443, 2560000, '82.83063649898558'),
           (414, 1280000, '51507796.33698228'), (524, 40145, '4181.492353233337'),
           (396, 750000, '62.5'))

T005 = 'implementation/formal/release_t005_five_reports_at_g3_z3.py'
SR1J = 'implementation/formal/release_sr1_fe1_joint_work_z3.py'
C1 = 'implementation/redteam/fe1_c1_charge_of_record_canonicalization.py'
TYP = 'specs/drafts/SIT-BIP-0001.typ'


class ModelError(Exception):
    pass


def req(c, m):
    if not c:
        raise ModelError(m)


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def sha(rel):
    p = ROOT / rel
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def tol(c):
    return c * ALPHA - STAR - F(ENV) / ANCHOR_PS


def cmin(need):
    c = C_ANCHOR
    while tol(c) < need:
        c += 1
    return c


def wu_eq(w):
    return w / DENSITY


def check_a():
    req(FALCON_H * DENSITY == ALPHA, 'Falcon unit conversion')
    req(G_MIX == F(19453, 1250000), 'G_MIX changed')
    c_conf, c_trig = cmin(G_MIX), cmin(F(3, 2) * G_MIX)
    req((c_conf, c_trig) == (C_G3, C_RECORD), f'price derivation {c_conf}/{c_trig}')
    e1, e15 = wu_eq(W_1X), wu_eq(W_15X)
    req(1624 < e1 <= 1625, 'W_1X out of the 1,625 band')
    req(1635 < e15 <= 1636, 'W_15X out of the 1,636 band')
    return {'c_conf': c_conf, 'c_trig': c_trig,
            'wu_eq_1x': str(e1), 'wu_eq_1x_float': round(float(e1), 4),
            'wu_eq_15x': str(e15), 'wu_eq_15x_float': round(float(e15), 4),
            'underfund_per_disclosure_at_1625_wu': round(float(e15 - C_G3), 4)}


def breach(c, w):
    s = z3.Solver()
    n = z3.Int('n')
    s.add(n >= 1, n * c <= LIM, n * q(w) > q(F(6, 5)))
    r = s.check()
    wit = s.model()[n].as_long() if r == z3.sat else None
    return str(r), wit


def check_b():
    out = {}
    for label, c, w in (('trig_model_at_1625', C_G3, W_15X), ('trig_model_at_1636', C_RECORD, W_15X),
                        ('g3_model_at_1625', C_G3, W_1X), ('trig_model_at_1635', 1635, W_15X)):
        r, wit = breach(c, w)
        out[label] = {'z3': r, 'witness_n': wit}
    req(out['trig_model_at_1625']['z3'] == 'sat', 'expected breach at 1625 under 1.5x model')
    req(out['trig_model_at_1636']['z3'] == 'unsat', 'unexpected breach at 1636')
    req(out['g3_model_at_1625']['z3'] == 'unsat', 'unexpected breach under G3 model')
    req(out['trig_model_at_1635']['z3'] == 'sat', '1636 is not the minimum under 1.5x model')
    n = LIM // C_G3
    ratio = n * W_15X
    req(n * C_G3 <= LIM and ratio > F(6, 5), 'max-packed witness')
    out['max_packed_witness'] = {'n_fe1': n, 'charged_wu': n * C_G3,
                                 'work_ratio': round(float(ratio), 6),
                                 'excess_over_1p2_pct': round(float((ratio / F(6, 5) - 1) * 100), 4),
                                 'charged_wu_at_1636': n * C_RECORD,
                                 'valid_at_1636': n * C_RECORD <= LIM}
    return out


CODE_PATS = (re.compile(r"\(\s*['\"]fe-?1['\"]\s*,\s*(1[5-7]\d\d)\b", re.I),
             re.compile(r'\b(1[5-7]\d\d)\s*\*\s*fe1?\b'),
             re.compile(r'\bC_FE\w*\s*=\s*(1[5-7]\d\d)\b'))
TEXT_PAT = re.compile(r'FE-1[^.\n]{0,90}?\b(1,[5-7]\d\d)\s*WU')


def check_c():
    files = sorted((ROOT / 'implementation/formal').glob('release_*.py'))
    rows, stale = [], []
    for p in files:
        t = p.read_text(errors='ignore')
        if not re.search(r'fe1|FE-1|FE_WORK', t):
            continue
        code = sorted({int(v) for pat in CODE_PATS for v in pat.findall(t)})
        text = sorted({int(v.replace(',', '')) for v in TEXT_PAT.findall(t)})
        model = ('1.5x' if re.search(r'F\(3,\s*2\)\s*\*\s*TRIGGER|F\(3,\s*2\)\s*\*\s*G_MIX', t)
                 else '1x' if re.search(r'1602\s*\*\s*ALPHA\s*\+\s*G_MIX', t) else None)
        below = [c for c in code if C_ANCHOR < c < C_RECORD]
        row = {'file': str(p.relative_to(ROOT)), 'code_fe1_charges': code,
               'text_fe1_wu': text, 'fe1_work_model': model, 'sha256': sha(p.relative_to(ROOT))}
        rows.append(row)
        if below:
            stale.append({'file': row['file'], 'charges_below_record': below, 'work_model': model})
    typ = ROOT / TYP
    tt = typ.read_text(errors='ignore') if typ.exists() else ''
    typ_info = {'present': bool(tt), 'sha256': sha(TYP),
                't005_g3_addendum_archived': '// release-t005-five-reports-g3' in tt,
                'fe1_wu_mentions': sorted({int(v.replace(',', '')) for v in TEXT_PAT.findall(tt)}),
                'cites_1625_signoff': bool(re.search(r'FE-1 at 1,625 WU', tt))}
    return rows, stale, typ_info


def check_d():
    classes = (('falcon', 1468, (1 + G_MIX) / FALCON_H), ('fe1', C_RECORD, W_15X),
               ('ml_dsa', 3256, F(1, 1024)), ('slh_dsa', 6721, F(1, 496)))
    for name, price, w in classes:
        req(0 < w <= price * DENSITY, f'underfunded class {name} at {price}')
    req(not (W_15X <= C_G3 * DENSITY), 'fe1 1.5x should be underfunded at 1625')
    counts = [z3.Int(n) for n, _, _ in classes]
    charge = sum(n * p for n, (_, p, _) in zip(counts, classes))
    work = sum(n * q(w) for n, (_, _, w) in zip(counts, classes))
    rows = []
    for shard, wt, claim in REPORTS:
        cap = DENSITY * wt
        feas = []
        for rcv in (0, 1):
            if rcv * CARRIER > wt:
                continue
            base = [n >= 0 for n in counts] + [rcv * RESERVE + charge <= wt]
            tot = work + rcv * q(RECEIVER_WORK)
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, tot > q(cap))
            r1 = s.check()
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, tot >= q(F(claim)))
            r2 = s.check()
            req(r1 == z3.unsat, f'shard {shard} rcv {rcv} ceiling {r1}')
            req(r2 == z3.unsat, f'shard {shard} rcv {rcv} claim {r2}')
            feas.append(rcv)
        rows.append({'shard': shard, 'wu': wt, 'claim': claim, 'ceiling': str(cap),
                     'feasible_receiver_counts': feas, 'claim_excluded': True})
    carrier = [r['shard'] for r in rows if 1 in r['feasible_receiver_counts']]
    req(carrier == [354], f'carrier eligibility changed {carrier}')
    return rows, carrier


def main():
    try:
        a = check_a(); log(f"A {a['wu_eq_1x_float']} / {a['wu_eq_15x_float']} WU-eq | c_conf {a['c_conf']} c_trig {a['c_trig']}")
        b = check_b(); log(f"B {b['max_packed_witness']} | 1636 {b['trig_model_at_1636']['z3']}")
        d, carrier = check_d(); log(f'D five reports excluded at 1636/1.5x | carrier {carrier}')
    except ModelError as e:
        print(json.dumps({'receipt': 'FE1-C2', 'verdict': 'FE1_C2_MODEL_ERROR', 'error': str(e)}))
        print(f'FAIL: FE1-C2 | FE1_C2_MODEL_ERROR | {e}')
        return 1
    rows, stale, typ = check_c()
    log(f'C scanned {len(rows)} release files | stale {stale} | typ {typ}')
    findings = []
    if stale:
        findings.append({'id': 'FE1-C2-F1', 'blocking_for_release': True,
                         'what': 'release check charges FE-1 below the 1,636 WU charge of record',
                         'files': stale,
                         'fix': 'rerun with fe1 price 1636 and work (1602a + 1.5 G_MIX)/2306; section D shows the conclusions are unchanged'})
    if typ['t005_g3_addendum_archived'] or typ['cites_1625_signoff'] or any(
            C_ANCHOR < v < C_RECORD for v in typ['fe1_wu_mentions']):
        findings.append({'id': 'FE1-C2-F2', 'blocking_for_release': True,
                         'what': 'SIT-BIP-0001.typ states an FE-1 charge below 1,636 WU; an implementer reading it accepts the 2,461-disclosure block that 1,636 nodes reject',
                         'typ': typ, 'fix': 'replace with C_FE = 1,636 WU (FE1-C1) before the next PDF'})
    j15 = {r['file']: r['fe1_work_model'] for r in rows if r['fe1_work_model']}
    if len(set(j15.values())) > 1:
        findings.append({'id': 'FE1-C2-F3', 'blocking_for_release': False,
                         'what': 'release files use different FE-1 work models', 'models': j15})
    blocking = any(f['blocking_for_release'] for f in findings)
    verdict = 'FE1_C2_OPEN_RELEASE_LANE_CITES_SUB_RECORD_FE1_CHARGE' if blocking else 'FE1_C2_CLEAR_SINGLE_FE1_CHARGE_1636'
    res = {'receipt': 'FE1-C2', 'spec': 'SIT-BIP-0304 FE-1 (tapleaf 0xc4)', 'charge_of_record': C_RECORD,
           'A_work_models': a, 'B_z3_breach': b, 'C_release_scan': rows, 'C_typ': typ,
           'D_t005_at_record': d, 'findings': findings, 'verdict': verdict,
           'sources_sha256': {k: sha(k) for k in (T005, SR1J, C1, TYP)},
           'z3_version': z3.get_version_string(), 'runtime_s': round(time.time() - T0, 2),
           'scope': ['consensus verification CPU accounting only', 'no gate reruns; FE1-C1 holds those',
                     'T-005 report provenance still unconfirmed (peer_ok=0)']}
    print(json.dumps(res, indent=1, default=str))
    w = b['max_packed_witness']
    print(f"PASS: FE1-C2 | {verdict} | W 1x {a['wu_eq_1x_float']} 1.5x {a['wu_eq_15x_float']} WU-eq | "
          f"n {w['n_fe1']} @1625 {w['charged_wu']} WU ratio {w['work_ratio']} | 1636 {b['trig_model_at_1636']['z3']} | "
          f"T-005 at 1636 excluded 5/5 carrier {carrier} | findings {[f['id'] for f in findings]} | {res['runtime_s']} s")
    return 0


if __name__ == '__main__':
    sys.exit(main())
