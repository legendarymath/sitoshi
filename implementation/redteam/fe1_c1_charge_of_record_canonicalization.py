#!/usr/bin/env python3
# Red-Team FE1-C1 (SIT-BIP-0304, FE-1 tapleaf 0xc4): one charge of record.
# Two Red-Team gates can release FE-1 at two different prices:
#   FE1-G3 (T2050) reads R6.7    -> 1,625 WU
#   FE1-G2 (T2043) reads R6.5.10 -> 1,636 WU
# C_FE enters charged block weight, so two prices in deployed code is a
# consensus split. This receipt runs both gates unchanged, collects every
# released price and names exactly one canonical C_FE: the largest released
# price, the only value every releasing gate accepts. No price is hard-coded,
# so a later Architect edit cannot deadlock this receipt (R666/D2 pattern).
#
# Constants are pinned against the files that DEFINE them: the R6.7 draft
# (ALPHA_PUB, STAR, ANCHOR_NS, budget tuple) and the adoption closure ledger
# (BUDGET_PS, E_PS, B_ALLOW_PS, S_FROZEN_PS). Values are parsed and compared
# exactly; any missing or differing definition fails R1.
import hashlib, json, re, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()


def log(m):
    print(f'[rt-fe1-c1 {time.time() - T0:7.2f}s] {m}', file=sys.stderr, flush=True)


LIM = 4_000_000
ALPHA = F(3459, 5_000_000)
STAR = F(550467, 500000)
ANCHOR_PS = F(171367, 5) * 1000
B_ALLOW, E_PS, S_FROZEN = 145706, 3320, 51092
ENV = B_ALLOW + E_PS + 2 * S_FROZEN
G_MIX = 1468 * ALPHA - 1
C_ANCHOR = 1602
G3 = 'implementation/redteam/fe1_g3_r67_conformance_signoff_gate.py'
G2 = 'implementation/redteam/fe1_g2_r6510_reprice_signoff_gate.py'
GATES = [('FE1-G3', G3), ('FE1-G2', G2)]
R67 = 'specs/drafts/sit_bip_0304_r6_7_fe1_grind_priced_charge.py'
LEDGER = 'specs/drafts/sit_bip_0304_adoption_closure_ledger.py'


def tol(c):
    return c * ALPHA - STAR - F(ENV) / ANCHOR_PS


def cmin(need):
    c = C_ANCHOR
    while tol(c) < need:
        c += 1
    return c


def pct(x):
    return round(float(x) * 100, 4)


def q(x):
    x = F(x)
    return z3.Q(x.numerator, x.denominator)


def z3_breach(c, dmax):
    # n FE-1 disclosures at c WU fit in LIM; total grinding D <= n*dmax.
    # Breach: real cost n*(STAR+ENV/ANCHOR)+D exceeds the work paid for, n*c*ALPHA.
    s = z3.Solver()
    n = z3.Int('n')
    D = z3.Real('D')
    s.add(n >= 1, n * c <= LIM, D >= 0, D <= n * q(dmax))
    s.add(n * q(STAR + F(ENV) / ANCHOR_PS) + D > n * q(c * ALPHA))
    return str(s.check())


def _read(rel):
    p = ROOT / rel
    return p.read_text(errors='ignore') if p.exists() else ''


def _frac_def(src, name):
    # NAME = F(a, b)  or  NAME = F('x.y')
    m = re.search(r'^' + re.escape(name) + r"\s*=\s*F\(\s*([0-9_]+)\s*,\s*([0-9_]+)\s*\)", src, re.M)
    if m:
        return F(int(m.group(1).replace('_', '')), int(m.group(2).replace('_', '')))
    m = re.search(r'^' + re.escape(name) + r"\s*=\s*F\(\s*['\"]([0-9.]+)['\"]\s*\)", src, re.M)
    return F(m.group(1)) if m else None


def _int_def(src, name):
    m = re.search(r'^' + re.escape(name) + r'\s*=\s*([0-9_]+)\b', src, re.M)
    return int(m.group(1).replace('_', '')) if m else None


def _tuple_def(src, names):
    lhs = r'\s*,\s*'.join(re.escape(n) for n in names)
    m = re.search(r'^' + lhs + r'\s*=\s*(.+)$', src, re.M)
    if not m:
        return {}
    vals = [v.strip().replace('_', '') for v in m.group(1).split('#')[0].split(',')]
    if len(vals) != len(names) or not all(v.isdigit() for v in vals):
        return {}
    return dict(zip(names, map(int, vals)))


def pins():
    r6 = _read(R67)
    led = _read(LEDGER)
    tup = _tuple_def(r6, ['BUDGET_PS', 'E_PS', 'B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS'])
    anchor_ns = _frac_def(r6, 'ANCHOR_NS')
    ok = {
        'R67_present': bool(r6),
        'LEDGER_present': bool(led),
        'ALPHA': _frac_def(r6, 'ALPHA_PUB') == ALPHA,
        'STAR': _frac_def(r6, 'STAR') == STAR,
        'ANCHOR': anchor_ns is not None and anchor_ns * 1000 == ANCHOR_PS,
        'B_ALLOW': tup.get('B_ALLOW_PS') == B_ALLOW and _int_def(led, 'B_ALLOW_PS') == B_ALLOW,
        'E': tup.get('E_PS') == E_PS and _int_def(led, 'E_PS') == E_PS,
        'S_FROZEN': tup.get('S_FROZEN_PS') == S_FROZEN and _int_def(led, 'S_FROZEN_PS') == S_FROZEN,
        'ENV_251210': ENV == 251210 and tup.get('BUDGET_PS') == ENV and _int_def(led, 'BUDGET_PS') == ENV,
    }
    src_sha = {rel: hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
               for rel in (R67, LEDGER) if (ROOT / rel).exists()}
    return ok, src_sha


def run_gate(name, rel):
    p = ROOT / rel
    if not p.exists():
        return {'status': 'MISSING', 'released': False}
    sha = hashlib.sha256(p.read_bytes()).hexdigest()
    t = time.time()
    try:
        r = subprocess.run([sys.executable, str(p)], cwd=str(ROOT), capture_output=True,
                           text=True, timeout=900)
    except subprocess.TimeoutExpired:
        return {'status': 'TIMEOUT', 'released': False, 'sha256': sha}
    out = r.stdout + '\n' + r.stderr
    m = re.search(r'^PASS: ' + re.escape(name) + r' \| (\S+)', out, re.M)
    verdict = m.group(1) if m else None
    if verdict is None:
        pre = name.replace('-', '_') + '_'
        found = re.findall(r'"verdict":\s*"(' + pre + r'[A-Z0-9_]+)"', r.stdout)
        verdict = found[-1] if found else None
    price = None
    if verdict:
        pm = re.search(r'_SIGNS_OFF_AT_(\d+)$', verdict)
        price = int(pm.group(1)) if pm else None
    released = (r.returncode == 0 and bool(verdict) and '_RELEASED_' in verdict
                and price is not None)
    cm = re.search(r'\bc_req (\d+)', out)
    lines = [ln for ln in out.splitlines() if ln.startswith(('PASS:', 'FAIL', 'HOLD'))]
    last = lines[-1] if lines else (out.strip().splitlines()[-1] if out.strip() else '')
    return {'status': 'RUN', 'rc': r.returncode, 'verdict': verdict, 'price': price,
            'released': released, 'c_req': int(cm.group(1)) if cm else None,
            'sha256': sha, 'runtime_s': round(time.time() - t, 2),
            'summary_line': last[:400]}


def draft_literals():
    lits = {}
    for p in sorted((ROOT / 'specs/drafts').glob('sit_bip_0304_r6_*.py')):
        txt = p.read_text(errors='ignore')
        vals = sorted({int(v) for v in re.findall(r'\bC_FE\w*\s*=\s*(1[5-7]\d\d)\b', txt)})
        if vals:
            lits[p.name] = vals
    return lits


def main():
    pin, pin_src = pins()
    log(f'pins {pin}')
    c_conf = cmin(G_MIX)
    c_trig = cmin(F(3, 2) * G_MIX)
    log(f'G_MIX {pct(G_MIX)}% | c_conf {c_conf} tol {pct(tol(c_conf))}% | '
        f'c_trig {c_trig} tol {pct(tol(c_trig))}%')
    gates = {}
    for name, rel in GATES:
        g = run_gate(name, rel)
        gates[name] = g
        log(f"{name} rc {g.get('rc')} {g.get('runtime_s')}s | {g.get('verdict')} | "
            f"price {g.get('price')} released {g['released']}")
    released = {n: g['price'] for n, g in gates.items() if g['released']}
    prices = sorted(set(released.values()))
    lits = draft_literals()
    log(f'released {released} | draft C_FE literals {lits}')

    result = {
        'receipt': 'FE1-C1',
        'spec': 'SIT-BIP-0304 FE-1 (tapleaf 0xc4)',
        'constants': {'ALPHA': str(ALPHA), 'STAR': str(STAR), 'ANCHOR_PS': str(ANCHOR_PS),
                      'ENV_PS': ENV, 'G_MIX': str(G_MIX), 'G_MIX_pct': pct(G_MIX)},
        'pins': pin,
        'pin_sources_sha256': pin_src,
        'c_conformance_min': c_conf,
        'c_trigger_1p5_min': c_trig,
        'tol_pct': {str(c): pct(tol(c)) for c in sorted({c_conf - 1, c_conf, c_trig - 1, c_trig} | set(prices))},
        'gates': gates,
        'released_prices': released,
        'draft_c_fe_literals_info_only': lits,
    }
    if not prices:
        verdict = 'FE1_C1_HOLD_NO_GATE_RELEASES'
        result['verdict'] = verdict
        print(json.dumps(result, indent=1, default=str))
        print(f'HOLD: FE1-C1 | {verdict} | {round(time.time() - T0, 1)} s')
        return 1

    c_star = max(prices)
    z = {
        f'Z1_breach_at_canonical_{c_star}_gmix': z3_breach(c_star, G_MIX),
        f'Z2_breach_at_conf_minus_1_{c_conf - 1}_gmix': z3_breach(c_conf - 1, G_MIX),
    }
    for p in prices:
        z[f'Z3_breach_at_released_{p}_gmix'] = z3_breach(p, G_MIX)
    z_ok = (z[f'Z1_breach_at_canonical_{c_star}_gmix'] == 'unsat'
            and z[f'Z2_breach_at_conf_minus_1_{c_conf - 1}_gmix'] == 'sat'
            and all(z[f'Z3_breach_at_released_{p}_gmix'] == 'unsat' for p in prices))

    split = None
    if len(prices) > 1:
        lo, hi = prices[0], prices[-1]
        n = LIM // lo
        split = {'lo': lo, 'hi': hi, 'n_max_lo': LIM // lo, 'n_max_hi': LIM // hi,
                 'witness_n_fe1': n, 'charged_at_lo': n * lo, 'charged_at_hi': n * hi,
                 'valid_at_lo': n * lo <= LIM, 'valid_at_hi': n * hi <= LIM,
                 'per_disclosure_wu_delta': hi - lo,
                 'uplift_pct': round((hi - lo) / lo * 100, 3)}
        log(f'SPLIT {split}')

    rules = {
        'R1_pins': all(pin.values()),
        'R2_canonical_ge_conformance_min': c_star >= c_conf,
        'R3_every_released_price_ge_conformance_min': all(p >= c_conf for p in prices),
        'R4_z3': z_ok,
        'R5_split_witness_real_if_multiple': split is None or (split['valid_at_lo'] and not split['valid_at_hi']),
    }
    notes = {
        'canonical_le_trigger_min_no_overcharge': c_star <= c_trig,
        'canonical_meets_g2_trigger_rule': c_star >= c_trig,
        'r656_stays_1602_budget_anchor': True,
        'action': ('Architect: make R6.7 carry the canonical literal or mark it superseded by '
                   'R6.7.1/R6.5.10; release text and catalog must cite one C_FE.'),
    }
    ok = all(rules.values())
    if ok:
        sup = [p for p in prices if p != c_star]
        verdict = f'FE1_C1_CANONICAL_C_FE_{c_star}' + (
            '_SUPERSEDES_' + '_'.join(map(str, sup)) if sup else '_SINGLE_PRICE')
    else:
        verdict = 'FE1_C1_HOLD_' + '_'.join(k.split('_')[0] for k, v in rules.items() if not v)
    result.update({'canonical_c_fe': c_star, 'split': split, 'z3': z, 'rules': rules,
                   'recorded_not_gating': notes, 'verdict': verdict,
                   'z3_version': z3.get_version_string(),
                   'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(result, indent=1, default=str))
    tag = 'PASS' if ok else 'HOLD'
    sp = f"{split['lo']}->{split['hi']} n {split['witness_n_fe1']} {split['charged_at_lo']}/{split['charged_at_hi']} WU" if split else 'none'
    print(f'{tag}: FE1-C1 | {verdict} | released {released} | c_conf {c_conf} c_trig {c_trig} | '
          f'tol@C* {pct(tol(c_star))}% | split {sp} | z3 {z_ok} | {round(time.time() - T0, 1)} s')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
