#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F3: the timing-free charge table written as fixed consensus integers.

Normative rule (R6.5, proposed for v1.5). For a priced algorithm a, |sig(a)| and |pk(a)| are fixed by
a's named parameter set:
  * key-reference check (pk omitted):  the witness signature must be exactly |sig(a)| bytes;
        charge = FROZEN_REF[a]
  * first-spend check (pk disclosed):  the signature must be exactly |sig(a)| bytes and the key exactly
        |pk(a)| bytes; charge = FROZEN_FIRST[a] = max(cs(|sig|)+|sig|+cs(|pk|)+|pk|, FROZEN_REF[a])
  * any other length, or any algorithm missing from the table (including QRUOV-1q31L3-aes and
    QRUOV-1q31L3-shake): the script fails.
  cs(n) is the Bitcoin CompactSize length of n. Every consensus input is a fixed integer, and no
  timing run feeds any charge.

Policy note: a first spend must also fit the standard transaction weight limit of 400,000 WU. An
uncompressed OV-Is first spend carries 412,262 witness bytes, so it is valid under consensus but not
standard. Wallets must use OV-Is-pkc instead: 66,678 WU for the same 96-byte signature.

F3 exits 0 only if every one of these holds:
  1. FROZEN_REF matches E4's FROZEN_REF and E6's EXPECT_T2302, both read by AST;
  2. FROZEN_FIRST matches the F2 formula recomputed from liboqs parameter sizes, for all 10;
  3. a separate C++17 coding, compiled with g++, gives the same answer as the Python rule on every
     vector: exact sizes, sizes off by one byte, a key-reference with a key attached, and unpriced names;
  4. Z3 shows that any mix of the 20 charged checks within 4,000,000 WU also has at most 4,000,000
     witness bytes. A control that charges one witness byte less is sat;
  5. the standardness screen finds exactly one first spend over the limit: OV-Is.
Price-only. Adds 0 consensus bytes, enables nothing, and leaves q31 unpriced.
'''
import ast, hashlib, json, os, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
E6 = D / 'sit_bip_0002_r6_5_e6_frozen_charge_rtq3d4_rrmax_freeze.py'
F2 = D / 'sit_bip_0002_r6_5_f2_timing_free_first_spend_rule.py'
RT5 = ROOT / 'implementation' / 'redteam' / 'rt_q3d5_e4_floor_first_closure_gate.py'

# ---- normative constants (WU) ----
FROZEN_REF = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
              'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
              'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
FROZEN_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
                'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
                'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}
UNPRICED = ('QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake', 'NOT-AN-ALG')
BLOCK_WU = 4000000
MAX_STANDARD_TX_WEIGHT = 400000
# Smallest 1-input/1-output segwit spend outside the PQ witness items: base 94 B x 4 + marker/flag 2
# + witness item count 1. This is a lower bound, so the standardness screen is conservative.
MIN_TX_OVERHEAD_WU = 94 * 4 + 2 + 1
EXPECT_NONSTANDARD_FIRST = ['OV-Is']

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def literal(path, name):
    try:
        tree = ast.parse(Path(path).read_text(encoding='utf-8'))
    except Exception:
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name):
            try:
                return ast.literal_eval(node.value)
            except Exception:
                return None
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def charge(sizes, alg, mode, sig_len, pk_len):
    '''Python reference rule. Returns the charge in WU, or -1 if the script fails.'''
    if alg not in FROZEN_REF or alg not in sizes:
        return -1
    s, p = sizes[alg]
    if sig_len != s:
        return -1
    if mode == 'R':
        if pk_len != 0:
            return -1
        return FROZEN_REF[alg] if FROZEN_REF[alg] >= cs(s) + s else -2
    if mode == 'F':
        if pk_len != p:
            return -1
        return max(cs(s) + s + cs(p) + p, FROZEN_REF[alg])
    return -1


CPP_TEMPLATE = r'''
#include <cstdio>
#include <cstring>
struct Row { const char* n; long s; long p; long r; };
static const Row T[] = {
@ROWS@
};
static long cs(long n) { return n < 253 ? 1 : (n <= 0xFFFF ? 3 : 5); }
int main() {
  char a[128], m[4]; long s, p;
  while (std::scanf("%127s %3s %ld %ld", a, m, &s, &p) == 4) {
    long out = -1;
    for (const Row& row : T) {
      if (std::strcmp(row.n, a) != 0) continue;
      if (s != row.s) break;
      if (m[0] == 'R' && m[1] == 0) {
        if (p != 0) break;
        long w = cs(s) + s;
        out = row.r >= w ? row.r : -2;
      } else if (m[0] == 'F' && m[1] == 0) {
        if (p != row.p) break;
        long w = cs(s) + s + cs(p) + p;
        out = w > row.r ? w : row.r;
      }
      break;
    }
    std::printf("%ld\n", out);
  }
  return 0;
}
'''


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F3 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-F3 (fixed-integer timing-free charge table)',
              'rule': 'R: |sig| exact, pk absent -> FROZEN_REF; F: |sig|,|pk| exact -> FROZEN_FIRST = max(cs+sig+cs+pk, FROZEN_REF); else fail',
              'source_sha256_16': {k: sha(v) for k, v in {'E4': E4, 'E6': E6, 'F2': F2, 'RTQ3D5': RT5}.items()}}
    ck('sources_present', all(report['source_sha256_16'].values()), report['source_sha256_16'])

    e4 = literal(E4, 'FROZEN_REF')
    e6 = literal(E6, 'EXPECT_T2302')
    ck('ref_equals_e4', e4 == FROZEN_REF, e4)
    ck('ref_equals_e6', e6 == FROZEN_REF, e6)
    ck('tables_same_keys_10', sorted(FROZEN_REF) == sorted(FROZEN_FIRST) and len(FROZEN_REF) == 10)
    ck('no_q31_priced', not any(a in FROZEN_REF for a in UNPRICED))

    import oqs
    en = set(oqs.get_enabled_sig_mechanisms())
    ck('all_enabled', all(a in en for a in FROZEN_REF), [a for a in FROZEN_REF if a not in en])
    if FAILS:
        report['verdict'] = 'F3_INPUT_INVALID'
        finish(report, T0)
    sizes, ext_sizes = {}, {}
    for a in list(FROZEN_REF) + [u for u in UNPRICED if u in en]:
        with oqs.Signature(a) as s:
            d = s.details
        (sizes if a in FROZEN_REF else ext_sizes)[a] = (int(d['length_signature']), int(d['length_public_key']))

    table, first_mismatch = {}, []
    for a in sorted(FROZEN_REF, key=FROZEN_REF.get):
        s, p = sizes[a]
        wr = cs(s) + s
        wf = wr + cs(p) + p
        derived = max(wf, FROZEN_REF[a])
        if derived != FROZEN_FIRST[a]:
            first_mismatch.append((a, FROZEN_FIRST[a], derived))
        ck('ref_covers_sig_witness:' + a, FROZEN_REF[a] >= wr, (FROZEN_REF[a], wr))
        table[a] = {'sig_B': s, 'pk_B': p, 'witness_ref_B': wr, 'witness_first_B': wf,
                    'C_ref_wu': FROZEN_REF[a], 'C_first_wu': FROZEN_FIRST[a],
                    'binding': 'bytes' if wf > FROZEN_REF[a] else 'frozen_ref',
                    'first_tx_min_weight_wu': wf + MIN_TX_OVERHEAD_WU,
                    'first_standard': wf + MIN_TX_OVERHEAD_WU <= MAX_STANDARD_TX_WEIGHT,
                    'ref_saving_wu': FROZEN_FIRST[a] - FROZEN_REF[a]}
    ck('first_literal_equals_f2_formula_10_of_10', not first_mismatch, first_mismatch)
    ck('first_ge_ref_all', all(FROZEN_FIRST[a] >= FROZEN_REF[a] for a in FROZEN_REF))

    # ---- test vectors ----
    vec = []
    for a, (s, p) in sorted(sizes.items()):
        vec += [(a, 'F', s, p), (a, 'R', s, 0), (a, 'F', s + 1, p), (a, 'F', s - 1, p), (a, 'F', s, p - 1),
                (a, 'F', s, p + 1), (a, 'R', s - 1, 0), (a, 'R', s + 1, 0), (a, 'R', s, p), (a, 'F', s, 0)]
    for u in UNPRICED:
        s, p = ext_sizes.get(u, (100, 100))
        vec += [(u, 'F', s, p), (u, 'R', s, 0)]
    py_out = [charge(sizes, *v) for v in vec]
    exact_ok = all(py_out[i] == (FROZEN_FIRST[v[0]] if v[1] == 'F' else FROZEN_REF[v[0]])
                   for i, v in enumerate(vec) if v[0] in sizes and v[2] == sizes[v[0]][0]
                   and ((v[1] == 'F' and v[3] == sizes[v[0]][1]) or (v[1] == 'R' and v[3] == 0)))
    ck('python_exact_vectors_hit_table', exact_ok)
    n_reject = sum(1 for o in py_out if o == -1)
    n_accept = sum(1 for o in py_out if o > 0)
    ck('python_vector_counts', n_accept == 20 and n_reject == len(vec) - 20 and -2 not in py_out,
       {'accept': n_accept, 'reject': n_reject, 'total': len(vec)})
    canon = json.dumps([list(v) + [o] for v, o in zip(vec, py_out)], separators=(',', ':'))
    report['vectors'] = {'count': len(vec), 'accepted': n_accept, 'rejected': n_reject,
                         'sha256': hashlib.sha256(canon.encode()).hexdigest()}

    # ---- independent C++17 coding ----
    rows = ',\n'.join('  {%s, %dL, %dL, %dL}' % (json.dumps(a), sizes[a][0], sizes[a][1], FROZEN_REF[a])
                      for a in sorted(sizes))
    cpp_out, cpp_err = None, None
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, 'r65_charge.cpp')
        binp = os.path.join(td, 'r65_charge')
        Path(src).write_text(CPP_TEMPLATE.replace('@ROWS@', rows))
        c = subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-o', binp, src], capture_output=True, text=True)
        if c.returncode == 0:
            inp = '\n'.join('%s %s %d %d' % v for v in vec) + '\n'
            r = subprocess.run([binp], input=inp, capture_output=True, text=True, timeout=60)
            try:
                cpp_out = [int(x) for x in r.stdout.split()]
            except Exception as e:
                cpp_err = str(e)
        else:
            cpp_err = c.stderr[-300:]
    ck('cpp_compiled_and_ran', cpp_out is not None, cpp_err)
    cpp_mis = [] if cpp_out is None else [(vec[i], py_out[i], cpp_out[i]) for i in range(len(vec))
                                          if i >= len(cpp_out) or cpp_out[i] != py_out[i]]
    ck('cpp_equals_python_all_vectors', cpp_out is not None and len(cpp_out) == len(vec) and not cpp_mis,
       cpp_mis[:5])

    # ---- Z3: charged block limit implies serialized witness limit ----
    import z3
    items = [(a, 'F', FROZEN_FIRST[a], table[a]['witness_first_B']) for a in table] + \
            [(a, 'R', FROZEN_REF[a], table[a]['witness_ref_B']) for a in table]

    def mix(charges):
        sv = z3.Solver()
        ns = [z3.Int('n_%d' % i) for i in range(len(items))]
        for n in ns:
            sv.add(n >= 0)
        sv.add(z3.Sum([n * c for n, c in zip(ns, charges)]) <= BLOCK_WU)
        sv.add(z3.Sum([n * it[3] for n, it in zip(ns, items)]) > BLOCK_WU)
        return str(sv.check())
    main_res = mix([it[2] for it in items])
    ctl_i = min(range(len(items)), key=lambda i: items[i][3])
    ctl_charges = [it[2] for it in items]
    ctl_charges[ctl_i] = items[ctl_i][3] - 1
    ctl_res = mix(ctl_charges)
    ck('z3_charge_implies_bytes_unsat', main_res == 'unsat', main_res)
    ck('z3_control_sat', ctl_res == 'sat', (items[ctl_i][:2], ctl_res))
    report['z3'] = {'block_charge_implies_witness_bytes': main_res,
                    'control': [items[ctl_i][0], items[ctl_i][1], ctl_charges[ctl_i], ctl_res],
                    'version': z3.get_version_string()}

    # ---- standardness screen ----
    nonstd = sorted(a for a, t in table.items() if not t['first_standard'])
    ck('nonstandard_first_is_exactly_OV-Is', nonstd == EXPECT_NONSTANDARD_FIRST, nonstd)
    ck('pkc_alternative_standard', table.get('OV-Is-pkc', {}).get('first_standard') is True
       and table['OV-Is-pkc']['sig_B'] == table['OV-Is']['sig_B'])

    report.update({
        'verdict': 'F3_LITERAL_TABLE_CONSENSUS_READY' if not FAILS else 'F3_NOT_READY',
        'table': table, 'FROZEN_REF': FROZEN_REF, 'FROZEN_FIRST': FROZEN_FIRST,
        'unpriced_rejected': list(UNPRICED),
        'nonstandard_first_spends': nonstd,
        'policy_note': 'OV-Is first spend exceeds MAX_STANDARD_TX_WEIGHT; consensus-valid, policy-nonstandard; wallets use OV-Is-pkc',
        'scope': 'Deterministic: liboqs parameter sizes, fixed integer constants, a g++ C++17 second coding, and Z3 over all 20 charged checks. No timing run; RT-Q3D.5 closure inherited from F2 (T2321). Price-only; 0 consensus bytes; enables nothing; q31 unpriced.'})
    report['line'] = 'first literal==formula %d/10 | cpp==py %s/%d vectors | z3 %s control %s | nonstandard first %s' % (
        10 - len(first_mismatch), 'all' if (cpp_out is not None and not cpp_mis) else 'NOT', len(vec),
        main_res, ctl_res, nonstd)
    finish(report, T0)


if __name__ == '__main__':
    main()
