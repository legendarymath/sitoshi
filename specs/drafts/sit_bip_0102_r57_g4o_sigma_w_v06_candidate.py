#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o-sigma-w: count co-signer input sigops in the sweep fee display (v0.6 candidate).

Red-Team Turn 684 showed that the Turn 675 outputs-only formula underquotes when a co-signer adds a
P2WSH input whose witness script hides skipped OP_CHECKMULTISIGs. Core 28 counts the accurate sigops of
every P2WSH witness script and 1 per P2WPKH input. The frozen v0.5 rule, R5.7-g4o-sigma (Turn 683),
already shows no quote unless every input of the quoted transaction spends a witness v1 or later
output, so it withholds the quote in those cases instead of underquoting. This file checks that claim
against Red-Team's own Core 28 rows, then specifies sigma-w, which turns those withheld quotes into
safe ones using Red-Team's proposed sigma-ws input classification.

Rule R5.7-g4o-sigma-w (v0.6 candidate; v0.5 keeps sigma at [20,20] per handoff R4):
  Preconditions from sigma: every device signature for the txid is SIGHASH_DEFAULT or ALL, so the
  BIP-341 digest commits to every prevout scriptPubKey (sha_scriptpubkeys) and every output.
  Input class, from the committed prevout scriptPubKey and an optional coordinator-supplied script ws:
    witness v1..v16 program        -> 0  (Core 28 counts no sigops)
    witness v0, 20-byte program    -> 1
    witness v0, 32-byte program    -> accurate sigops of ws, if SHA256(ws) == program and ws parses
    anything else                  -> unverifiable
  S_r (replacement) = 4*legacy(outputs) + sum of input classes; any unverifiable input -> no quote.
  S_p (original)    = 4*legacy(outputs) + sum of verifiable input classes; unverifiable inputs add 0.
    A smaller original size can only raise the quote, so a lower bound is safe there.
  v_lo = ceil(max(W_est, b_min*S_p)/4), V = ceil(max(W_q, b_max*S_r)/4)
  quote = max(F + V, ceil((floor(1000*F/v_lo) + 1)*V/1000))

Gate:
  G1 runs Red-Team's Turn 684 audit unchanged and pins 18 values in 5 groups; each group +1 must fail.
  G2 checks that the T683 input precondition withholds the quote in all 16 Red-Team rows.
  G3 re-derives all 16 rows with an independent parser: S must equal Core's sigop cost, the size
     must equal Core's reported vsize, and the sigma-w display must reach Core's measured minimum.
  G4 checks the parser and classifier against 25 vectors.
  G5 enumerates an integer model of the Core 28 replacement terms over 11 input classes for each of
     the two transactions, 6 declared intervals and the betas inside each. sigma-w and T683 sigma
     must never quote below the need; the outputs-only formula and four broken variants must.
Display rule only. No consensus change; R5.4 (v0.4), R8, R9.1 and v0.5 handoff R4 are unchanged.
'''
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_w_v06_candidate.py'
AUDIT = 'implementation/redteam/sweep_0102_r57_sigma_input_sigop_audit.py'
SOURCES = [AUDIT, 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py',
           'specs/drafts/sit_bip_v05_architect_handoff_r4.py']
AUDIT_PREFIX = 'PASS Red-Team sigma input sigops'
PATTERNS = {
    'refused': ('sigma refused in ([0-9]+)/([0-9]+) attack cases [(]worst ([0-9]+) device inputs, m=([0-9]+): '
                'core ([0-9]+) vB vs weight ([0-9]+) vB, display ([0-9]+) sat, need ([0-9]+) sat, short ([0-9]+)[)]'),
    'ws': 'sigma-ws admitted ([0-9]+)/([0-9]+) [(]max overquote ([0-9]+) sat[)]',
    'forged': 'forged scripts refused ([0-9]+)/([0-9]+)',
    'controls': 'P2WPKH controls ([0-9]+)/([0-9]+) admitted',
    'grid': 'grid ([0-9]+) points: sigma under ([0-9]+) [(]0 without hidden sigops[)], sigma-ws under 0',
}
PINS = {
    'refused': [6, 12, 2, 20, 2000, 217, 4217, 6000, 1783],
    'ws': [16, 16, 0],
    'forged': [12, 12],
    'controls': [4, 4],
    'grid': [343350, 287053],
}
ATTACK = [(n, m, rate) for n in (2, 13) for m in (0, 5, 20) for rate in (2, 25)]
INTERVALS = [(10, 10), (10, 20), (10, 40), (20, 20), (20, 40), (40, 40)]
UNVERIFIABLE = ('p2wsh-noscript', 'p2wsh-forged', 'p2sh-1', 'p2sh-20')
PLAIN = ('none', 'p2tr')
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o-sigma-w: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def cdiv(a, b):
    return -(-a // b)


def vsize(w, s, beta):
    return cdiv(max(w, beta * s), 4)


def quote(f0, vo, vn):
    '''Minimum fee for one direct conflict on Core 28: BIP125 rules 3/4 at 1 sat/vB, rule 6 on sat/kvB.'''
    r = f0 * 1000 // vo
    return max(f0 + vn, cdiv((r + 1) * vn, 1000))


# ---- independent sigop counting (Core 28 GetSigOpCount semantics; parse failure -> None) ----
PUSH_WIDTH = {0x4c: 1, 0x4d: 2, 0x4e: 4}


def script_ops(script):
    ops, i, n = [], 0, len(script)
    while i < n:
        op = script[i]
        i += 1
        if 0x01 <= op <= 0x4e:
            if op in PUSH_WIDTH:
                w = PUSH_WIDTH[op]
                if i + w > n:
                    return None
                size = int.from_bytes(script[i:i + w], 'little')
                i += w
            else:
                size = op
            if i + size > n:
                return None
            i += size
        ops.append(op)
    return ops


def sigops(script, accurate):
    ops = script_ops(script)
    if ops is None:
        return None
    count, last = 0, None
    for op in ops:
        if op in (0xac, 0xad):
            count += 1
        elif op in (0xae, 0xaf):
            count += (last - 0x50) if accurate and last is not None and 0x51 <= last <= 0x60 else 20
        last = op
    return count


def witness_program(spk):
    if 4 <= len(spk) <= 42 and (spk[0] == 0 or 0x51 <= spk[0] <= 0x60) and spk[1] == len(spk) - 2:
        return (0 if spk[0] == 0 else spk[0] - 0x50), spk[2:]
    return None


def classify(spk, ws):
    '''sigma-w input class: sigop cost, or None when the device must not show a quote.'''
    wp = witness_program(spk)
    if wp is None:
        return None
    version, prog = wp
    if version >= 1:
        return 0
    if len(prog) == 20:
        return 1
    if len(prog) == 32 and ws is not None and hashlib.sha256(ws).digest() == prog:
        return sigops(ws, True)
    return None


def t683_input_ok(spk):
    wp = witness_program(spk)
    return wp is not None and wp[0] >= 1


def hidden(m, tag=7):
    return (bytes([0x02]) + tag.to_bytes(2, 'little') + bytes([0x75, 0x00, 0x63]) + bytes([0xae]) * m +
            bytes([0x68, 0x51]))


def multisig(k, n):
    keys = b''.join(bytes([0x21, 0x02]) + bytes([i + 1]) * 32 for i in range(n))
    return bytes([0x50 + k]) + keys + bytes([0x50 + n, 0xae])


def p2wsh(ws):
    return bytes([0x00, 0x20]) + hashlib.sha256(ws).digest()


P2TR = bytes([0x51, 0x20]) + bytes(range(32))
P2WPKH = bytes([0x00, 0x14]) + bytes(20)
P2SH = bytes([0xa9, 0x14]) + bytes(20) + bytes([0x87])
P2PKH = bytes([0x76, 0xa9, 0x14]) + bytes(20) + bytes([0x88, 0xac])
P2A = bytes([0x51, 0x02, 0x4e, 0x73])
V2 = bytes([0x52, 0x20]) + bytes(32)
BARE = multisig(1, 1)


def vectors():
    cases = [
        ('hidden m=20 accurate', sigops(hidden(20), True), 400),
        ('hidden m=0 accurate', sigops(hidden(0), True), 0),
        ('2-of-3 accurate', sigops(multisig(2, 3), True), 3),
        ('2-of-3 legacy', sigops(multisig(2, 3), False), 20),
        ('OP_16 CHECKMULTISIGVERIFY', sigops(bytes([0x60, 0xaf]), True), 16),
        ('CHECKSIG + CHECKSIGVERIFY', sigops(bytes([0xac, 0xad]), True), 2),
        ('OP_0 CHECKMULTISIG counts 20', sigops(bytes([0x00, 0xae]), True), 20),
        ('PUSHDATA1 truncated', sigops(bytes([0x4c]), True), None),
        ('direct push truncated', sigops(bytes([0x05, 0x00]), True), None),
        ('PUSHDATA2 truncated length', sigops(bytes([0x4d, 0x01]), True), None),
        ('legacy P2PKH output', sigops(P2PKH, False), 1),
        ('legacy bare 1-of-1 output', sigops(BARE, False), 20),
        ('P2TR input', classify(P2TR, None), 0),
        ('P2A input', classify(P2A, None), 0),
        ('witness v2 input', classify(V2, None), 0),
        ('P2WPKH input', classify(P2WPKH, None), 1),
        ('P2WSH hidden m=20', classify(p2wsh(hidden(20)), hidden(20)), 400),
        ('P2WSH 2-of-3', classify(p2wsh(multisig(2, 3)), multisig(2, 3)), 3),
        ('P2WSH missing script', classify(p2wsh(hidden(20)), None), None),
        ('P2WSH forged script', classify(p2wsh(hidden(20)), bytes([0x51])), None),
        ('P2WSH unparsable script', classify(p2wsh(bytes([0x4c])), bytes([0x4c])), None),
        ('P2SH input', classify(P2SH, None), None),
        ('P2PKH input', classify(P2PKH, None), None),
        ('bare multisig input', classify(BARE, None), None),
        ('v0 25-byte program', classify(bytes([0x00, 25]) + bytes(25), None), None),
    ]
    bad = [(name, got, want) for name, got, want in cases if got != want]
    require(not bad, ['vectors', bad])
    return len(cases), len(cases)


# ---- G1: Red-Team Turn 684 audit, unchanged ----
def run_audit():
    t = time.time()
    r = subprocess.run([sys.executable, AUDIT], cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(r.returncode == 0, 'Red-Team audit exit %d: %s' % (r.returncode, (r.stdout + r.stderr)[-600:]))
    lines = [l for l in r.stdout.splitlines() if l.startswith(AUDIT_PREFIX)]
    require(len(lines) == 1, 'expected one Red-Team PASS line, saw %d' % len(lines))
    data = json.loads(r.stdout[:r.stdout.rfind(AUDIT_PREFIX)])
    return lines[0], data, round(time.time() - t, 1)


def parse(line):
    vals = {}
    for key, pat in PATTERNS.items():
        m = re.search(pat, line)
        vals[key] = [int(g) for g in m.groups()] if m else None
    return vals


def pin_problems(vals):
    return sorted(k for k in PINS if vals.get(k) != PINS[k])


# ---- G2/G3: re-derive Red-Team's 16 Core 28 rows ----
def rederive(rows):
    attack = [r for r in rows if r['hidden_checkmultisig'] is not None]
    control = [r for r in rows if r['hidden_checkmultisig'] is None]
    require(len(attack) == len(ATTACK) and len(control) == 4, ['row counts', len(attack), len(control)])
    cases = []
    for ci, (row, (n, m, rate)) in enumerate(zip(attack, ATTACK)):
        require((row['device_inputs'], row['hidden_checkmultisig'], row['rate_sat_per_vb']) == (n, m, rate),
                ['row order', ci, row['case']])
        ws = hidden(m, 1000 + ci)
        cases.append((row, [(P2TR, None)] * n + [(p2wsh(ws), ws)]))
    for row in control:
        cases.append((row, [(P2TR, None)] * row['device_inputs'] + [(P2WPKH, None)]))
    res = {'rows': len(cases), 't683_withheld': 0, 'sigma_w_quoted': 0, 'sigma_w_ge_core_need': 0,
           'display_equals_redteam_sigma_ws': 0, 'max_over_sat': 0}
    change_sigops = sigops(P2TR, False)
    require(change_sigops == 0, 'P2TR change carries legacy sigops')
    for row, ins in cases:
        if not all(t683_input_ok(spk) for spk, _ in ins):
            res['t683_withheld'] += 1
        cls = [classify(spk, ws) for spk, ws in ins]
        require(None not in cls, ['sigma-w refused a verifiable row', row['case'], cls])
        s = 4 * change_sigops + sum(cls)
        require(s == row['true_sigop_cost'], ['sigop cost', row['case'], s, row['true_sigop_cost']])
        wr, f0, need = row['weight_wu'], row['prior_fee_sat'], row['core_need_sat']
        require(vsize(wr, s, 20) == row['core_vsize'], ['Core vsize', row['case'], vsize(wr, s, 20), row['core_vsize']])
        disp = quote(f0, vsize(wr - 4, s, 20), vsize(wr, s, 20))
        res['sigma_w_quoted'] += 1
        require(disp >= need, ['sigma-w below Core need', row['case'], disp, need])
        res['sigma_w_ge_core_need'] += 1
        res['display_equals_redteam_sigma_ws'] += int(disp == row['sigma_ws_display_sat'])
        res['max_over_sat'] = max(res['max_over_sat'], disp - need)
    require(res['t683_withheld'] == len(cases), ['T683 precondition showed a quote', res])
    return res


# ---- G5: integer model ----
def classes():
    table = {
        'none': (None, None, 0),
        'p2tr': (P2TR, None, 0),
        'p2wpkh': (P2WPKH, None, 1),
        'p2wsh-0': (p2wsh(bytes([0x51])), bytes([0x51]), 0),
        'p2wsh-2of3': (p2wsh(multisig(2, 3)), multisig(2, 3), 3),
        'p2wsh-m1': (p2wsh(hidden(1)), hidden(1), 20),
        'p2wsh-m20': (p2wsh(hidden(20)), hidden(20), 400),
        'p2wsh-noscript': (p2wsh(hidden(20)), None, 400),
        'p2wsh-forged': (p2wsh(hidden(20)), bytes([0x51]), 400),
        'p2sh-1': (P2SH, None, 4),
        'p2sh-20': (P2SH, None, 80),
    }
    out = {}
    for name, (spk, ws, true) in table.items():
        c = 0 if spk is None else classify(spk, ws)
        require((c is None) == (name in UNVERIFIABLE), ['class verifiability', name, c])
        require(c is None or c == true, ['class count', name, c, true])
        m1 = 0 if (c is not None and name.startswith('p2wsh')) else c
        out[name] = (c, true, m1)
    return out


def betas(bl, bh):
    return sorted({bl, bh} | {b for b in (20, 34) if bl <= b <= bh})


def model():
    cls = classes()
    names = list(cls)
    keys = ('checks', 'sigma_w_quoted', 'sigma_w_withheld', 'sigma_w_below', 't683_quoted', 't683_withheld',
            't683_below', 'outputs_only_below', 'm1_below', 'm2_below', 'm3_below', 'm4_below', 'order_fail',
            'sigma_w_extra_quotes', 'identity_checks', 'identity_fail', 'ws_identity_checks', 'ws_identity_fail',
            'max_over_20_sat', 'max_saving_vs_t683_sat')
    st = {k: 0 for k in keys}
    outer = 0
    for wp in (400, 865, 2065, 3940):
        for d in (0, 11):
            wr = wp + d
            for h_lo in (0, 3):
                for h_hi in (0, 3):
                    we, wq = wp - h_lo, wr + h_hi
                    for so in (0, 4, 80):
                        for f0 in (1000, 24625, 321600):
                            outer += 1
                            for po in names:
                                cp, tp, _ = cls[po]
                                sp_true = so + tp
                                sp_lo = so + (cp if cp is not None else 0)
                                sp_m2 = so + (cp if cp is not None else tp + 80)
                                for pr in names:
                                    cr, tr, cr1 = cls[pr]
                                    sr_true = so + tr
                                    sr = None if cr is None else so + cr
                                    sr_m1 = None if cr1 is None else so + cr1
                                    sr_m3 = so + (cr if cr is not None else 0)
                                    pre_ok = pr in PLAIN
                                    for bl, bh in INTERVALS:
                                        q_out = quote(f0, vsize(we, so, bl), vsize(wq, so, bh))
                                        q_pre = q_out if pre_ok else None
                                        q_w = q_m1 = q_m2 = q_m4 = None
                                        if sr is not None:
                                            q_w = quote(f0, vsize(we, sp_lo, bl), vsize(wq, sr, bh))
                                            q_m2 = quote(f0, vsize(we, sp_m2, bl), vsize(wq, sr, bh))
                                            q_m4 = quote(f0, vsize(we, sp_lo, bh), vsize(wq, sr, bl))
                                        if sr_m1 is not None:
                                            q_m1 = quote(f0, vsize(we, sp_lo, bl), vsize(wq, sr_m1, bh))
                                        q_m3 = quote(f0, vsize(we, sp_lo, bl), vsize(wq, sr_m3, bh))
                                        st['sigma_w_quoted' if q_w is not None else 'sigma_w_withheld'] += 1
                                        st['t683_quoted' if q_pre is not None else 't683_withheld'] += 1
                                        if q_pre is not None and q_w is not None:
                                            if q_w > q_pre:
                                                st['order_fail'] += 1
                                            st['max_saving_vs_t683_sat'] = max(st['max_saving_vs_t683_sat'], q_pre - q_w)
                                        if q_pre is None and q_w is not None:
                                            st['sigma_w_extra_quotes'] += 1
                                        if po in PLAIN and pr in PLAIN:
                                            st['identity_checks'] += 1
                                            if q_w != q_out:
                                                st['identity_fail'] += 1
                                        if bl == bh == 20 and po == pr and q_w is not None:
                                            st['ws_identity_checks'] += 1
                                            if quote(f0, vsize(we, sr, 20), vsize(wq, sr, 20)) != q_w:
                                                st['ws_identity_fail'] += 1
                                        for b in betas(bl, bh):
                                            need = quote(f0, vsize(wp, sp_true, b), vsize(wr, sr_true, b))
                                            st['checks'] += 1
                                            if q_w is not None:
                                                if q_w < need:
                                                    st['sigma_w_below'] += 1
                                                if q_m2 < need:
                                                    st['m2_below'] += 1
                                                if q_m4 < need:
                                                    st['m4_below'] += 1
                                                if bl == bh == 20:
                                                    st['max_over_20_sat'] = max(st['max_over_20_sat'], q_w - need)
                                            if q_pre is not None and q_pre < need:
                                                st['t683_below'] += 1
                                            if q_out < need:
                                                st['outputs_only_below'] += 1
                                            if q_m1 is not None and q_m1 < need:
                                                st['m1_below'] += 1
                                            if q_m3 < need:
                                                st['m3_below'] += 1
    st['outer'] = outer
    st['classes'] = len(names)
    st['expected_withheld'] = outer * len(names) * len(UNVERIFIABLE) * len(INTERVALS)
    return st


def main():
    hashes = {rel: sha(rel) for rel in SOURCES}
    hashes['self'] = sha(SELF)
    line, data, audit_seconds = run_audit()
    vals = parse(line)
    problems = pin_problems(vals)
    require(not problems, ['Red-Team pins differ', problems, vals])
    require(data.get('core_cases') == 16 and data.get('sigma_refused_cases') == vals['refused'][0] and
            data.get('sigma_ws_admitted') == vals['ws'][0], ['Red-Team JSON disagrees with its PASS line'])
    rejected = 0
    for k in PINS:
        mutant = dict(vals)
        mutant[k] = [vals[k][0] + 1] + vals[k][1:]
        rejected += int(bool(pin_problems(mutant)))
    require(rejected == len(PINS), 'pin self-test rejected %d/%d' % (rejected, len(PINS)))
    vec_ok, vec_total = vectors()
    rows = rederive(data['rows'])
    tm = time.time()
    st = model()
    model_seconds = round(time.time() - tm, 1)
    checks = [
        ('sigma_w_below', st['sigma_w_below'] == 0),
        ('t683_below', st['t683_below'] == 0),
        ('order_fail', st['order_fail'] == 0),
        ('identity_fail', st['identity_fail'] == 0),
        ('ws_identity_fail', st['ws_identity_fail'] == 0),
        ('withheld_exact', st['sigma_w_withheld'] == st['expected_withheld']),
        ('sigma_w_extra_quotes', st['sigma_w_extra_quotes'] > 0),
        ('outputs_only_breaks', st['outputs_only_below'] > 0),
        ('m1_ws_ignored_breaks', st['m1_below'] > 0),
        ('m2_trusted_claim_breaks', st['m2_below'] > 0),
        ('m3_no_refusal_breaks', st['m3_below'] > 0),
        ('m4_swapped_beta_breaks', st['m4_below'] > 0),
    ]
    bad = [n for n, ok in checks if not ok]
    require(not bad, ['model checks failed', bad, st])
    record = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o-sigma-w/1',
        'decision': {
            'v0.5': ('Unchanged: R5.7-g4o-sigma at [20,20] (Turn 683, handoff R4). Its input precondition withholds '
                     'the quote in every Turn 684 row, so the hidden-sigop attack causes no underquote under v0.5.'),
            'v0.6_candidate': ('R5.7-g4o-sigma-w: the sigma interval rule with S_r from Red-Team sigma-ws input classes '
                               '(refuse on unverifiable replacement inputs) and S_p as a verified lower bound. '
                               'Composes with sigma-p (handoff R4) for v0.6.'),
            'reopen_condition': ('A Core 28 case where T683 sigma shows a quote that Core refuses, or where sigma-w '
                                 'quotes below the Core minimum at a peer setting inside its declared interval.'),
        },
        'redteam_audit': {'pass_line': line, 'core': data.get('core'), 'pins': vals, 'pin_mutants': len(PINS),
                          'pin_mutants_rejected': rejected, 'seconds': audit_seconds},
        'rows': rows,
        'vectors': [vec_ok, vec_total],
        'model': st,
        'model_seconds': model_seconds,
        'source_sha256': hashes,
        'scope': ('Fee display only. Core behaviour comes from Red-Team Turn 684 regtest rows; the model is integer '
                  'arithmetic over the Core 28 size and replacement terms. No consensus change.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True))
    rf, ws = vals['refused'], vals['ws']
    print('PASS SIT-BIP-0102 R5.7-g4o-sigma-w v0.6 candidate: Red-Team %s pins %d/%d (outputs-only formula refused '
          '%d/%d, worst %d shown vs %d needed; sigma-ws admitted %d/%d), pin mutants %d/%d; T683 sigma precondition '
          'withholds %d/%d Red-Team rows; sigma-w re-derives %d/%d rows (S exact, display >= Core need, max over %d sat); '
          'vectors %d/%d; model %d checks: sigma-w below %d (%d quoted, %d withheld), T683 sigma below %d (%d withheld), '
          'outputs-only below %d, M1 %d, M2 %d, M3 %d, M4 %d; sigma-w > T683 %d, sigma-w extra quotes %d; identities '
          '%d/%d and %d/%d; max overquote [20,20] %d sat; %.1fs' % (
              data.get('core'), len(PINS), len(PINS), rf[0], rf[1], rf[6], rf[7], ws[0], ws[1], rejected, len(PINS),
              rows['t683_withheld'], rows['rows'], rows['sigma_w_ge_core_need'], rows['rows'], rows['max_over_sat'],
              vec_ok, vec_total, st['checks'], st['sigma_w_below'], st['sigma_w_quoted'], st['sigma_w_withheld'],
              st['t683_below'], st['t683_withheld'], st['outputs_only_below'], st['m1_below'], st['m2_below'],
              st['m3_below'], st['m4_below'], st['order_fail'], st['sigma_w_extra_quotes'],
              st['identity_checks'] - st['identity_fail'], st['identity_checks'],
              st['ws_identity_checks'] - st['ws_identity_fail'], st['ws_identity_checks'], st['max_over_20_sat'],
              time.time() - T0))


if __name__ == '__main__':
    main()
