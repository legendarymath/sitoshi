#!/usr/bin/env python3
# SIT-BIP-0501 R10: canonical SR-1H pricing table and v0.10 freeze (0 wire bytes, 0 constant changes).
# Directive 9 caps any sub-rule loop at 6 consecutive turns. R9.19-R9.25 took 7 Architect turns, so this
# file closes the loop. It (1) reads the R9.20-R9.25 drafts as ASTs (never executes them) and requires
# them to agree on every frozen constant, (2) states the charged-weight formula as one closed form and
# checks it against R9.23's published totals, (3) proves with one combined Z3 lemma that every block stays
# <= 1.2*H* under all caps *including* the 533 WU envelope skeleton that R9.24/R9.25 omitted, finds the
# exact maximum, and (4) declares the freeze plus the only two triggers allowed to change the table.
# Charges are block space paid to miners, not a burn. v0.9 unaffected.
import ast, json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
B = 4000000
SIX5 = Fr(6, 5)

# ------------------------------------------------------------- canonical table (normative)
CANON = {
    'D': 1280000,        # envelope debit, WU (R9.17 / R9.19, grid 40,000)
    'U_STAR': 1425,      # per-claim EC surcharge, WU (R9.22)
    'U_CHAIN': 1664,     # per-envelope shared BIP-32 chain step, WU (R9.22)
    'CLAIM': 239,        # raw claim bytes, WU (R9.3)
    'SKEL': 533,         # envelope skeleton, WU (R9.14)
    'NMAX': 255,         # max claims per envelope
    'STD': 23,           # standard carrier claim count
    'GRID': 40000,       # D grid step (R9.25-d fallback only)
    'E_BYTES': 453891,   # proof bytes; D >= E
}
T_ENV_MS = Fr('78.6051')  # R9.25-a exact evidence figure (27.7651 + 63.12 - 12.28)
PUBLISHED_R923 = {1: 1283861, 23: 1320469, 255: 1706517}

fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


# ------------------------------------------------------------- (1) static cross-draft scan
ALIASES = {'D_WU': 'D', 'CLAIM_WU': 'CLAIM', 'MAX_CLAIMS': 'NMAX', 'STD_CLAIMS': 'STD'}


def lit(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float, str)):
        return node.value
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ('Fr', 'F', 'Fraction')
            and len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str)):
        return Fr(node.args[0].value)
    return None


def module_consts(path):
    tree = ast.parse(path.read_text(), filename=str(path))
    out = {}
    for st in tree.body:
        if not isinstance(st, ast.Assign) or len(st.targets) != 1:
            continue
        t, v = st.targets[0], st.value
        if isinstance(t, ast.Name):
            x = lit(v)
            if x is not None:
                out[t.id] = x
        elif isinstance(t, ast.Tuple) and isinstance(v, ast.Tuple) and len(t.elts) == len(v.elts):
            for a, b in zip(t.elts, v.elts):
                if isinstance(a, ast.Name):
                    x = lit(b)
                    if x is not None:
                        out[a.id] = x
    return {ALIASES.get(k, k): val for k, val in out.items()}


DRAFTS = ['sit_bip_0501_r9_20_per_claim_derivation_surcharge.py', 'sit_bip_0501_r9_21_libsecp_claim_surcharge.py',
          'sit_bip_0501_r9_22_frozen_claim_surcharge.py', 'sit_bip_0501_r9_23_anchor_reconciliation_freeze.py',
          'sit_bip_0501_r9_24_same_run_ratio_qualification.py', 'sit_bip_0501_r9_25_f36_receiver_budget_contract.py']
scan, checked = {}, 0
for name in DRAFTS:
    p = DR / name
    if not p.exists():
        fails.append('missing draft ' + name)
        continue
    c = module_consts(p)
    row = {}
    for k, want in CANON.items():
        if k in c:
            row[k] = c[k]
            checked += 1
            need(c[k] == want, '%s: %s = %s, canonical %s' % (name, k, c[k], want))
    scan[name] = {k: (str(v) if isinstance(v, Fr) else v) for k, v in row.items()}
need('D' in scan.get(DRAFTS[0], {}) and 'D' in scan.get(DRAFTS[-1], {}), 'D not found in R9.20 or R9.25')
for name in DRAFTS[2:]:
    need({'U_STAR', 'U_CHAIN'} <= set(scan.get(name, {})), name + ': U*/U_chain not declared')
c25 = module_consts(DR / DRAFTS[-1]) if (DR / DRAFTS[-1]).exists() else {}
t_env_25 = c25.get('T_R916_MS', Fr(0)) + c25.get('X_C12_MS', Fr(0)) - c25.get('X_AES_MS', Fr(0))
need(t_env_25 == T_ENV_MS, 'R9.25 t_env components sum to %s, canonical %s' % (t_env_25, T_ENV_MS))
need(checked >= 20, 'too few constants cross-checked (%d)' % checked)

# ------------------------------------------------------------- (2) closed-form charge
D, US, UC, CL, SK, NM = (CANON[k] for k in ('D', 'U_STAR', 'U_CHAIN', 'CLAIM', 'SKEL', 'NMAX'))
need(CL + US == UC, 'CLAIM + U* != U_chain; closed form invalid')
need(D >= CANON['E_BYTES'] and D % CANON['GRID'] == 0, 'D off grid or below E')


def charge(n):
    # Consensus charged weight of one SR-1H carrier with n claims (integer, host-free).
    return D + SK + UC + n * (CL + US)


for n, w in PUBLISHED_R923.items():
    need(charge(n) == w, 'charge(%d) = %d, R9.23 published %d' % (n, charge(n), w))
    need(charge(n) == D + SK + UC * (n + 1), 'closed form D+533+1664(n+1) fails at n=%d' % n)
cap = {n: B // charge(n) for n in (1, 2, 8, 23, 30, 31, 64, 128, 255)}
n3 = max(n for n in range(1, NM + 1) if 3 * charge(n) <= B)
n2 = max(n for n in range(1, NM + 1) if 2 * charge(n) <= B)
need(n3 == 30 and cap[23] == 3 and cap[31] == 2 and cap[255] == 2, 'capacity table moved: n3=%d' % n3)
need(n2 == NM, 'two carriers per block no longer fit at n=255')


# ------------------------------------------------------------- (3) combined host-free Z3 lemma
# Work in units of the same-run H*: envelope receiver <= 1.2*D/B (R9.24-b / R9.25-b),
# per claim and per chain step <= 1.2*U_chain/B (R9.24-b), filler at the 1.2/B ceiling density.
def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


ENV_MAX, R_MAX, FILL = SIX5 * D / B, SIX5 * UC / B, SIX5 / B


def block(bound, strict, emin=0, skel=SK):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= emin, n >= e, n <= NM * e, leg >= 0)
    s.add((D + skel + UC) * e + (CL + US) * n + leg <= B)
    R = z3.ToReal
    work = q(ENV_MAX) * R(e) + q(R_MAX) * R(n) + q(R_MAX) * R(e) + q(FILL) * R(leg)
    s.add(work > q(bound) if strict else work >= q(bound))
    r = s.check()
    out = {'result': str(r)}
    if r == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'claims': m[n].as_long(), 'filler_wu': m[leg].as_long()}
    return out


WMAX = SIX5 * (B - SK) / B
lem = {
    'F1_all_caps_le_1p2': block(SIX5, True),
    'F2_with_envelope_gt_1p2(1-533/B)': block(WMAX, True, emin=1),
    'F3_with_envelope_attains_1p2(1-533/B)': block(WMAX, False, emin=1),
    'F4_R924_model_no_skeleton_attains_1p2': block(SIX5, False, emin=1, skel=0),
}
need(lem['F1_all_caps_le_1p2']['result'] == 'unsat', 'F1 sat: frozen caps admit a block > 1.2 H*')
need(lem['F2_with_envelope_gt_1p2(1-533/B)']['result'] == 'unsat', 'F2 sat')
need(lem['F3_with_envelope_attains_1p2(1-533/B)']['result'] == 'sat', 'F3 unsat: maximum not attained')
need(lem['F4_R924_model_no_skeleton_attains_1p2']['result'] == 'sat', 'F4: R9.24 model no longer tight')
slack = {'per_envelope_wu': SK, 'per_envelope_hstar_fraction': float(SIX5 * SK / B),
         'max_block_ratio_with_envelope': float(WMAX),
         'note': 'R9.24/R9.25 lemmas charge an envelope exactly D (no skeleton). Safety (unsat) carries over; '
                 "'each cap is exact' (R9.24-c T1-T3) holds only in that model. With the 533 WU skeleton "
                 'charged, each envelope leaves 1.599e-4 H* unused. No constant changes: the slack is not reallocated.'}

# ------------------------------------------------------------- (4) freeze and gate assignment
rule_text = {
    'R10-a': 'Canonical SR-1H charge. A carrier with n claims (1 <= n <= 255) is charged D + 533 + 1,664*(n+1) WU, '
             'with D = 1,280,000, U* = 1,425, U_chain = 1,664 and CLAIM = 239 (CLAIM + U* = U_chain). The charge is an '
             'integer function of the transaction; no timing enters consensus.',
    'R10-b': 'Capacity. 3 carriers per block for n <= %d; 2 per block for 31 <= n <= 255.' % n3,
    'R10-c': 'Safety. Under the R9.24-b claim/chain cap and the R9.25-b receiver cap (ks_h + np_h <= 0.384), every block '
             'is <= 1.2*H*_h; with at least one carrier the exact maximum is 1.2*(1 - 533/4,000,000)*H*_h (Z3 F1-F3).',
    'R10-d': 'Freeze. R10-a is frozen for v0.10. It may change before activation only through (i) the pre-registered '
             'R9.25-d fallback D_prime when an F36/G4 host exceeds ks_h + np_h <= 0.384, or (ii) a Red-Team block that '
             'exceeds 1.2*H* under R10-a. The Architect opens no further R9.x pricing revisions.',
    'R10-e': 'Supersedes the constant statements of R9.17-R9.25. Those files remain evidence; this file is the rule.',
}
gates = [
    {'gate': 'F36 end-to-end receiver: time np_h in the same run as H*', 'lane': '03 Benchmarker / 04 Red-Team', 'decides': 'R9.25-b pass, else R9.25-d'},
    {'gate': 'G4 same-run receiver at n=255', 'lane': '03 Benchmarker', 'decides': 'e_h <= 0.384 at max claims'},
    {'gate': 'T-0501-RH consumer-host shards (r_h, ks_h, np_h)', 'lane': 'V2 federation', 'decides': 'pre-activation qualification'},
]

status = 'PASS' if not fails else 'FAIL'
out = {
    'rule': 'SIT-BIP-0501 R10 canonical freeze (0 bytes, 0 constant changes)',
    'canonical': dict(CANON, T_ENV_MS=str(T_ENV_MS)),
    'cross_draft_scan': {'drafts': scan, 'constants_checked': checked, 'method': 'ast, not executed'},
    'charge_wu': {str(n): charge(n) for n in (1, 23, 30, 31, 255)},
    'carriers_per_block': {str(k): v for k, v in cap.items()},
    'max_claims_for_3_per_block': n3,
    'lemmas': lem,
    'skeleton_slack': slack,
    'rule_text': rule_text,
    'open_gates': gates,
    'scope': 'Static consistency plus host-free algebra. No timing measured here. v0.9 unaffected.',
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: R10 freeze | %d constants agree across %d drafts | charge(n)=D+533+1664(n+1) matches R9.23 | 3/block n<=%d | F1 %s F2 %s F3 %s | max %.6f H* | R9.24 no-skel tight F4 %s' % (
    status, checked, len(scan), n3, lem['F1_all_caps_le_1p2']['result'], lem['F2_with_envelope_gt_1p2(1-533/B)']['result'],
    lem['F3_with_envelope_attains_1p2(1-533/B)']['result'], float(WMAX), lem['F4_R924_model_no_skeleton_attains_1p2']['result']))
sys.exit(0 if status == 'PASS' else 1)
