#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F8: a raise-only price rule, applied once to F7's drift rows, then frozen.

F7 (T2356, 11/11 checks) timed all 12 F6 rows against the QRUOV-q127 anchor (3,424 WU). Three rows came in
below 1.05x their anchor-relative need: OV-Is cov 0.7372, QRUOV-q31-aes 0.9475, QRUOV-q31-shake 0.9916.
F7's Z3 block mix at that work was sat, so F6 does not cover the work measured in that run.

F8 does no new timing. It defines one rule R and applies it to F7's printed report:
  work_a      = report.prices[a] / (report.cov[a] - 0.00005)      (0.00005 guards the 4-dp rounding)
  new_ref_a   = max(table_ref_a, ceil(work_a))
  new_first_a = max(cs(sig)+sig+cs(pk)+pk, new_ref_a)
Prices only rise. The anchor (absolute cover from RT-Q3D.9: 1.0884) and the ML-DSA-44 control are outside R.
R accepts a report only if the report's price table hashes to a known table (F6 or F8). R is a max, so it is
idempotent and gives the same result in any report order. Both properties are checked below.

Directive 9 closure: after F8, no Architect turn edits R6.5 rows by hand. Cross-CPU reports from T-R65-F7-XCPU
change prices only through R, and only after a Core-pod rerun of the F7 gate reproduces them, because an
unverified report could otherwise raise prices without limit (a griefing vector).

Hard checks (exit 1 on any failure): F6 literal sha; F6 first-spend formula against liboqs sizes; R reproduces
F7's printed drift prices exactly; exactly the 3 drift rows change; F8 >= F6 on every row; idempotence;
order-freedom; no raise when every cov > 1; rejection of a report priced against an unknown table; Z3 unsat
for the 11-row mix at F7 work under F8 and sat under F6; T2354's four block boundaries reproduced by one
constant-overhead model, which is then re-evaluated at F8 prices. 0 consensus bytes.
'''
import hashlib, json, math, sys, time
from fractions import Fraction as Fr

F6_REF = {'OV-Ip': 1146, 'OV-Is': 1203, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424,
          'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 3605, 'QRUOV-1q31L3-shake': 28139}
F6_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28139}
F6_SHA = 'f4dc88111a1dd5387478be698b11bc71360952cc202cf8d76807381eb1e0f2c1'
F6_SIZES = {'OV-Ip': (135, 321300), 'OV-Is': (96, 412160), 'MAYO-2': (239, 2928), 'MAYO-1': (464, 1456),
            'OV-Ip-pkc': (135, 46591), 'OV-Ip-pkc-skc': (135, 46591), 'OV-Is-pkc': (96, 66576),
            'OV-Is-pkc-skc': (96, 66576), 'QRUOV-1q127L3-aes': (200, 24256), 'MAYO-3': (681, 2986),
            'QRUOV-1q31L3-aes': (157, 23641), 'QRUOV-1q31L3-shake': (157, 23641)}
ANCHOR, CTRL = 'QRUOV-1q127L3-aes', 'ML-DSA-44'
QA, QS, M2 = 'QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake', 'MAYO-2'
B = 4000000
GUARD = Fr(5, 100000)

# T2356 F7 printed report (cov relative to the F6 table; F7_REF == F6_REF).
F7_COV = {'OV-Ip': 1.2436, 'OV-Is': 0.7372, 'MAYO-2': 1.2335, 'MAYO-1': 1.2774, 'OV-Ip-pkc': 1.2116,
          'OV-Ip-pkc-skc': 1.2319, 'OV-Is-pkc': 1.26, 'OV-Is-pkc-skc': 1.2539, 'MAYO-3': 1.2817,
          'QRUOV-1q31L3-aes': 0.9475, 'QRUOV-1q31L3-shake': 0.9916}
F7_DRIFT_PRICE = {'OV-Is': 1632, 'QRUOV-1q31L3-aes': 3805, 'QRUOV-1q31L3-shake': 28379}
F7_REPORT = {'F7_REF': dict(F6_REF), 'cov_vs_f6_price': F7_COV}

# T2354 mined boundary blocks: (label, aes, shake, mayo2, charged_WU, fits)
T2354 = [('aes_last_fit', 148, 0, 108, 3981052, True), ('aes_first_over', 149, 0, 107, 4001683, False),
         ('shake_last_fit', 0, 123, 133, 3998728, True), ('shake_first_over', 0, 124, 132, 4023696, False)]

CHECKS, FAILS = [], []
SIZES = dict(F6_SIZES)


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def sha(ref, first):
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def firsts(ref):
    return {a: max(cs(SIZES[a][0]) + SIZES[a][0] + cs(SIZES[a][1]) + SIZES[a][1], ref[a]) for a in ref}


def liboqs_sizes():
    try:
        import warnings
        warnings.simplefilter('ignore')
        import oqs
        out = {}
        for a in F6_REF:
            with oqs.Signature(a) as s:
                d = s.details
                out[a] = (int(d['length_signature']), int(d['length_public_key']))
        return out, 'liboqs'
    except Exception as e:
        return dict(F6_SIZES), 'F6_printed_sizes (oqs unavailable: %s)' % type(e).__name__


def report_work(rep, known):
    prices = rep.get('prices', rep.get('F7_REF'))
    cov = rep.get('cov', rep.get('cov_vs_f6_price'))
    if prices is None or cov is None:
        raise ValueError('report lacks prices/cov')
    h = sha(prices, firsts(prices))
    if h not in known:
        raise ValueError('report priced against unknown table %s' % h[:16])
    work = {}
    for a, c in cov.items():
        if a in (ANCHOR, CTRL):
            continue
        if a not in prices:
            raise ValueError('row %s not in table' % a)
        lo = Fr(str(c)) - GUARD
        if lo <= 0:
            raise ValueError('cov at or below guard for %s' % a)
        work[a] = Fr(prices[a]) / lo
    return work


def ratchet(ref, reports, known):
    new = dict(ref)
    for rep in reports:
        for a, w in report_work(rep, known).items():
            new[a] = max(new[a], math.ceil(w))
    return new, firsts(new)


def z3_mix(prices, work):
    import z3
    rows = sorted(work)
    s = z3.Solver()
    ns = [z3.Int('n%d' % i) for i in range(len(rows))]
    for n in ns:
        s.add(n >= 0)
    s.add(z3.Sum([n * prices[a] for n, a in zip(ns, rows)]) <= B)
    s.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (work[a].numerator, work[a].denominator))
                  for n, a in zip(ns, rows)]) > B)
    return str(s.check()), z3.get_version_string()


def finish(rep, T0):
    if FAILS:
        rep['token'] = 'F8_GATE_FAILED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if not FAILS:
        print('F8_REF = %r' % rep['F8_REF'])
        print('F8_FIRST = %r' % rep['F8_FIRST'])
    print('%s: SIT-BIP-0002 R6.5-F8 | %s | changed=%s | sha16=%s | %d/%d checks' % (
        'PASS' if not FAILS else 'FAIL', rep.get('token'), rep.get('changed_rows'),
        str(rep.get('f8_table_sha256', ''))[:16], len(CHECKS) - len(FAILS), len(CHECKS)))
    return 0 if not FAILS else 1


def main():
    global SIZES
    T0 = time.time()
    SIZES, src = liboqs_sizes()
    rep = {'gate': 'SIT-BIP-0002 R6.5-F8 (raise-only rule applied once to the F7 report; then frozen)',
           'rule': 'new_ref = max(ref, ceil(price/(cov-0.00005))); first = max(cs+sig+cs+pk, ref); anchor+control excluded',
           'sizes_source': src}
    if src == 'liboqs':
        ck('liboqs_sizes_match_f6', SIZES == F6_SIZES, {a: SIZES[a] for a in SIZES if SIZES[a] != F6_SIZES[a]})
    ck('f6_first_formula', firsts(F6_REF) == F6_FIRST)
    ck('f6_literal_sha', sha(F6_REF, F6_FIRST) == F6_SHA, sha(F6_REF, F6_FIRST))
    if FAILS:
        return finish(rep, T0)
    known = {F6_SHA: F6_REF}
    f8_ref, f8_first = ratchet(F6_REF, [F7_REPORT], known)
    changed = {a: [F6_REF[a], f8_ref[a]] for a in F6_REF if f8_ref[a] != F6_REF[a]}
    ck('exactly_f7_drift_rows_changed', set(changed) == set(F7_DRIFT_PRICE), changed)
    ck('f7_drift_prices_reproduced', all(f8_ref[a] == p for a, p in F7_DRIFT_PRICE.items()),
       {a: (f8_ref[a], p) for a, p in F7_DRIFT_PRICE.items()})
    ck('monotone_ref_and_first', all(f8_ref[a] >= F6_REF[a] and f8_first[a] >= F6_FIRST[a] for a in F6_REF))
    f8_sha = sha(f8_ref, f8_first)
    known[f8_sha] = f8_ref
    ck('idempotent', ratchet(f8_ref, [F7_REPORT], known)[0] == f8_ref)
    rep_b = {'prices': dict(F6_REF), 'cov': {'MAYO-3': 0.9, 'OV-Is': 0.8, 'OV-Ip': 1.5}}
    ck('order_free', ratchet(F6_REF, [F7_REPORT, rep_b], known) == ratchet(F6_REF, [rep_b, F7_REPORT], known))
    calm = {'prices': dict(f8_ref), 'cov': {a: 1.001 for a in f8_ref}}
    ck('no_raise_when_all_cov_above_1', ratchet(f8_ref, [calm], known)[0] == f8_ref)
    forged = {'prices': dict(F6_REF, **{'OV-Is': 1}), 'cov': {'OV-Is': 0.01}}
    try:
        ratchet(F6_REF, [forged], known)
        rejected = False
    except ValueError:
        rejected = True
    ck('unknown_table_report_rejected', rejected)
    work = report_work(F7_REPORT, known)
    ck('eleven_rows_priced_by_work', len(work) == 11 and ANCHOR not in work, sorted(work))
    try:
        z_f8, zver = z3_mix(f8_ref, work)
        z_f6, _ = z3_mix(F6_REF, work)
    except Exception as e:
        z_f8, z_f6, zver = 'error', 'error', repr(e)
    ck('z3_f8_mix_unsat', z_f8 == 'unsat', z_f8)
    ck('z3_f6_control_sat', z_f6 == 'sat', z_f6)
    ohs = [ch - (a * F6_FIRST[QA] + s * F6_FIRST[QS] + m * F6_FIRST[M2]) for _, a, s, m, ch, _f in T2354]
    oh = ohs[0]
    ck('t2354_constant_overhead', len(set(ohs)) == 1, ohs)
    ck('t2354_fit_flags', all((ch <= B) == f for _, _a, _s, _m, ch, f in T2354))

    def block(first, a, s):
        return oh + a * first[QA] + s * first[QS] + (256 - a - s) * first[M2]

    def max_fill(first, kind):
        return max(x for x in range(257) if block(first, x if kind == 'aes' else 0, x if kind == 'shake' else 0) <= B)

    def splits148(first):
        return sum(1 for x in range(149) if block(first, 148 - x, x) <= B)

    cap = {'F6': {'aes': max_fill(F6_FIRST, 'aes'), 'shake': max_fill(F6_FIRST, 'shake'), 'splits148': splits148(F6_FIRST)},
           'F8': {'aes': max_fill(f8_first, 'aes'), 'shake': max_fill(f8_first, 'shake'), 'splits148': splits148(f8_first)}}
    ck('model_reproduces_t2354', cap['F6'] == {'aes': 148, 'shake': 123, 'splits148': 5}, cap['F6'])
    ck('aes_relay_panel_unchanged', f8_first[QA] == F6_FIRST[QA] and cap['F8']['aes'] == 148, cap['F8'])
    rep.update({
        'changed_rows': changed,
        'work_wu_from_f7': {a: round(float(w), 2) for a, w in sorted(work.items())},
        'z3': {'f8_mix11': z_f8, 'f6_ctrl': z_f6, 'version': zver},
        'block_model': {'overhead_WU': oh, 'capacity': cap,
                        'note': 'Linear model fitted to T2354 mined boundaries; F8 capacities are model values, not mined.'},
        'F8_REF': f8_ref, 'F8_FIRST': f8_first, 'f8_table_sha256': f8_sha,
        'token': 'F8_RATCHET_FROZEN',
        'red_team_handoff': 'Retime F8 (sha above) once with the RT-Q3D.8 harness incl. q31 rows; later prices change only via R on Core-reproduced T-R65-F7-XCPU reports.',
        'scope': 'Deterministic; no timing. Work from F7 printed cov (one host, anchor-relative). Raise-only. 0 consensus bytes.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())
