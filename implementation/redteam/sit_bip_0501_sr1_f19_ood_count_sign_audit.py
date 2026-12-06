#!/usr/bin/env python3
'''Red-Team SR1-F19: SIT-BIP-0501 R7.11 conforms() accepts negative or NaN counts.

R7.11 (Turn 1293) closes SR1-F17: the trace-mask gate is now
h >= |S|*(4q + 10k). This audit re-derives it with an independent exact-rank
toy over E = F_p[w]/(w^10 - 11) and replays R7.11's own controls.

R7.11 conforms() does not check the type or sign of ood_points or trace_masks.
(a) ood_points = -1 lowers the gate to 2*(484 - 10) = 948. A verifier loop over
    range(k) samples no OOD point, so the real need is 968: 20 private trace
    combinations leak.
(b) ood_points = -49 gives a gate of -12, so trace_masks = 0 conforms and all
    968 opened trace values per column leak.
(c) NaN compares false both ways: trace_masks = NaN, or ood_points = NaN or
    -inf with trace_masks = 0, returns 'ok'. descriptor_hash() serialises NaN.
Fix: require exact non-negative integers (type(x) is int, x >= 0) and hash with
json.dumps(allow_nan=False). The patched gate agrees with R7.11 on every
non-negative integer descriptor tested and never accepts a leaking one.
SR1-F18 is unchanged: the descriptor has no trace-width field, and the
reference profile opens >= 968 points per column (>= 61,952 B at 512 bits/row).
'''
import hashlib
import importlib.util
import json
import math
import os
import random
import sys

import z3

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
R711 = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_11_extension_weighted_ood_gate.py')
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load():
    spec = importlib.util.spec_from_file_location('sit_r711', R711)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


M = load()
P = M.P
EDEG = M.EDEG

CONTROLS = (
    ('k0_968', dict(trace_masks=968)),
    ('k0_967', dict(trace_masks=967)),
    ('f17_k1_970', dict(trace_masks=970, ood_points=1)),
    ('k1_987', dict(trace_masks=987, ood_points=1)),
    ('k1_988', dict(trace_masks=988, ood_points=1)),
    ('k2_1007', dict(trace_masks=1007, ood_points=2)),
    ('k2_1008', dict(trace_masks=1008, ood_points=2)),
    ('k1_ood_in_Fp', dict(ood_points=1, ood_field_degree=1)),
    ('k0_ood_degree_mismatch', dict(ood_field_degree=5)),
    ('f16_contiguous_17', dict(offsets=list(range(17)))),
    ('t1280_offsets', dict(offsets=[0, 1, 9, 14, 16])),
    ('r79_484', dict(trace_masks=484)),
    ('trace_masks_8193', dict(trace_masks=8193)),
    ('mask_field_base', dict(mask_field='base')),
    ('leaf_order_bitrev', dict(leaf_order='bitrev')),
    ('k1_8192', dict(ood_points=1)))

INT_KEYS = ('trace_masks', 'ood_points', 'ood_field_degree', 'queries', 'degree_bound', 'blowup',
            'field_degree', 'grind_bits')


def conforms_patched(d):
    for key in INT_KEYS:
        if type(d[key]) is not int:
            return 'type'
    offs = d['offsets']
    if not isinstance(offs, list) or any(type(o) is not int for o in offs):
        return 'type'
    if not offs:
        return 'offset'
    if d['ood_points'] < 0 or d['trace_masks'] < 0 or min(offs) < 0:
        return 'range'
    return M.conforms(d)


def rank(rows):
    if not rows or not rows[0]:
        return 0
    A = [[v % P for v in r] for r in rows]
    nr, nc = len(A), len(A[0])
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if A[i][c]:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(nr):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(a - f * b) % P for a, b in zip(A[i], A[r])]
        r += 1
        if r == nr:
            break
    return r


def toy_leak(n, blow, q_pos, shifts, h, k_sampled, tag):
    n0 = n * blow
    cos = n0 // 4
    w = pow(M.GEN, (P - 1) // n0, P)
    g = pow(w, blow, P)
    need(pow(g, n, P) == 1 and pow(g, n // 2, P) != 1, 'toy trace generator order')
    pts = sorted({((j + s * blow) % cos) + a * cos for j in q_pos for s in shifts for a in range(4)})
    rows = []
    for i in pts:
        x = M.GEN * pow(w, i, P) % P
        zx = (pow(x, n, P) - 1) % P
        need(zx != 0, 'toy Z vanishes at base point')
        rows.append([pow(x, e, P) for e in range(n)] + [zx * pow(x, e, P) % P for e in range(h)])
    width = max(n, h)
    for j in range(k_sampled):
        d = hashlib.sha512(b'SR1-F19 toy OOD' + tag + bytes([j])).digest()
        z = [int.from_bytes(d[4 * i:4 * i + 4], 'little') % P for i in range(EDEG)]
        need(any(z[1:]), 'toy OOD point in F_p')
        for s in shifts:
            gs = pow(g, s, P)
            zs = [gs * c % P for c in z]
            pw = [M.e_one()]
            for _ in range(1, width):
                pw.append(M.e_mul(pw[-1], zs))
            zn = M.e_mul(pw[n - 1], zs)
            Zz = [(zn[0] - 1) % P] + zn[1:]
            need(any(Zz), 'toy Z vanishes at OOD point')
            zp = [M.e_mul(Zz, pw[e]) for e in range(h)]
            for c in range(EDEG):
                rows.append([pw[e][c] for e in range(n)] + [zp[e][c] for e in range(h)])
    X = len(pts) + EDEG * len(shifts) * k_sampled
    leak = rank(rows) - rank([r[n:] for r in rows])
    return X, leak


def f17_close():
    res = {}
    for k in range(4):
        hm = M.h_min(2, M.Q, k)
        a = M.conforms(dict(M.REF, ood_points=k, trace_masks=hm))
        b = M.conforms(dict(M.REF, ood_points=k, trace_masks=hm - 1))
        need(a == 'ok' and b == 'mask', 'F17 gate k=%d: %s/%s' % (k, a, b))
        res['k%d' % k] = dict(gate=hm, at_gate=a, one_below=b)
    need([res['k%d' % k]['gate'] for k in range(3)] == [968, 988, 1008], 'R7.11 gate values changed')
    del M.FAILS[:]
    ctl = M.controls()
    need(not M.FAILS, 'R7.11 own controls fail: %s' % M.FAILS)
    res['r711_controls_passed'] = len(ctl)
    return res


def toy():
    qp, S = [9, 50], [0, 1]
    cases = (('E_k1_h36_r711_gate', 36, 1, 0), ('E_k1_h35_one_short', 35, 1, 1),
             ('neg_k_exploit_h0', 0, 0, 16), ('neg_k_exploit_h12', 12, 0, 4))
    out = {}
    for label, h, k, want in cases:
        X, leak = toy_leak(16, 16, qp, S, h, k, label.encode())
        need(leak == want, 'toy %s: leak %d want %d' % (label, leak, want))
        need(leak == M.leak_formula(X, 16, h), 'toy %s: leak != formula' % label)
        out[label] = dict(h=h, ood_points_sampled=k, opened_dims=X, leak=leak)
    g = M.h_min(2, 2, -1)
    need(g == -4, 'toy declared k=-1 gate %d' % g)
    out['toy_gate_declared_k_minus1'] = g
    out['toy_conforms_h0_h12_under_k_minus1'] = bool(0 >= g and 12 >= g)
    return out


def attacks():
    S = list(M.NORMATIVE_S)
    xb_fix = [len(M.opened(M.fixture_pos(s), S, M.N0, M.BLOW)) for s in range(1, 5)]
    rng = random.Random(1919)
    xb_rand = [len(M.opened([rng.randrange(M.COS) for _ in range(M.Q)], S, M.N0, M.BLOW)) for _ in range(2000)]
    cases = (('neg_k1_h948', dict(ood_points=-1, trace_masks=948)),
             ('neg_k49_h0', dict(ood_points=-49, trace_masks=0)),
             ('nan_trace_masks', dict(trace_masks=float('nan'))),
             ('nan_ood_points_h0', dict(ood_points=float('nan'), trace_masks=0)),
             ('neg_inf_ood_points_h0', dict(ood_points=float('-inf'), trace_masks=0)))
    out = {}
    for label, chg in cases:
        d = dict(M.REF)
        d.update(chg)
        got, pat = M.conforms(d), conforms_patched(d)
        need(got == 'ok', 'attack %s: R7.11 returned %s (finding not reproduced)' % (label, got))
        need(pat != 'ok', 'attack %s: patched gate accepts' % label)
        row = dict(r711=got, patched=pat)
        k, h = chg.get('ood_points', 0), chg.get('trace_masks')
        if type(k) is int and type(h) is int:
            keff = max(0, k)
            row['gate_r711'] = M.h_min(2, M.Q, k)
            row['true_need_k_sampled'] = M.h_min(2, M.Q, keff)
            lf = [M.leak_formula(x + 20 * keff, M.N, h) for x in xb_fix]
            lr = [M.leak_formula(x + 20 * keff, M.N, h) for x in xb_rand]
            row.update(fixture_leaks=lf, random_worst_leak=max(lr), random_leaking=sum(1 for v in lr if v))
        out[label] = row
    need(out['neg_k1_h948']['gate_r711'] == 948 and out['neg_k49_h0']['gate_r711'] == -12, 'gate arithmetic')
    need(out['neg_k1_h948']['random_worst_leak'] == 20, 'neg_k1 worst leak %s' % out['neg_k1_h948']['random_worst_leak'])
    need(out['neg_k49_h0']['random_worst_leak'] == 968, 'neg_k49 worst leak %s' % out['neg_k49_h0']['random_worst_leak'])
    nd = dict(M.REF, trace_masks=float('nan'))
    hx = M.descriptor_hash(nd)
    rt = json.loads(json.dumps(nd))
    need(math.isnan(rt['trace_masks']) and M.conforms(rt) == 'ok', 'NaN JSON round trip not accepted')
    strict = 'rejected'
    try:
        json.dumps(nd, allow_nan=False)
        strict = 'accepted'
    except ValueError:
        pass
    need(strict == 'rejected', 'strict JSON accepts NaN')
    out['nan_descriptor'] = dict(r711_descriptor_hash=hx, json_roundtrip_conforms=M.conforms(rt),
                                 strict_json_allow_nan_false=strict)
    out['fixture_base_openings'] = xb_fix
    out['random_base_openings_min_max'] = [min(xb_rand), max(xb_rand)]
    return out, xb_fix, xb_rand


def patched_sweep(xb_max):
    agree = accepted = 0
    max_k = -1
    for k in range(0, 400):
        hm = M.h_min(2, M.Q, k)
        for h in sorted({hm - 1, hm, hm + 1, M.HMAX, M.HMAX + 1}):
            if h < 0:
                continue
            d = dict(M.REF, ood_points=k, trace_masks=h)
            a, b = M.conforms(d), conforms_patched(d)
            need(a == b, 'patched disagrees k=%d h=%d: %s vs %s' % (k, h, a, b))
            agree += 1
            if b == 'ok':
                accepted += 1
                max_k = max(max_k, k)
                need(M.leak_formula(xb_max + 20 * k, M.N, h) == 0, 'patched accepts leaking k=%d h=%d' % (k, h))
    for label, chg in CONTROLS:
        d = dict(M.REF)
        d.update(chg)
        need(conforms_patched(d) == M.conforms(d), 'patched disagrees on control %s' % label)
    need(max_k == 361, 'max accepted k %d' % max_k)
    return dict(integer_descriptors_compared=agree, accepted=accepted, max_accepted_k=max_k,
                r711_controls_matched=len(CONTROLS), accepted_leaks=0)


def z3_facts():
    k, h = z3.Ints('k h')
    ok = z3.And(h <= M.HMAX, h >= 2 * (4 * M.Q + 10 * k), h >= 0)
    keff = z3.If(k > 0, k, 0)
    needh = 2 * (4 * M.Q + 10 * keff)

    def chk(*c):
        s = z3.Solver()
        s.add(*c)
        return s, s.check()
    res = {}
    s, r = chk(ok, h < needh)
    res['leak_possible_any_k'] = str(r)
    if r == z3.sat:
        m = s.model()
        res['leak_witness'] = dict(k=m[k].as_long(), h=m[h].as_long())
    res['leak_possible_k_nonneg'] = str(chk(ok, k >= 0, h < needh)[1])
    res['zero_masks_any_k'] = str(chk(ok, h == 0)[1])
    res['zero_masks_k_nonneg'] = str(chk(ok, k >= 0, h == 0)[1])
    need(res['leak_possible_any_k'] == 'sat' and res['leak_possible_k_nonneg'] == 'unsat', 'z3 leak facts')
    need(res['zero_masks_any_k'] == 'sat' and res['zero_masks_k_nonneg'] == 'unsat', 'z3 zero-mask facts')
    return res


def f18_carry(xb_fix, xb_rand):
    ref_ok = M.conforms(dict(M.REF))
    has_width = any(key in M.REF for key in ('trace_columns', 'trace_width', 'row_bits', 'opening_bytes'))
    floor_fix = [x * 64 for x in xb_fix]
    floor_rand_min = min(xb_rand) * 64
    need(ref_ok == 'ok' and not has_width, 'F18 carry: descriptor state changed')
    need(min(floor_fix + [floor_rand_min]) > 30720, 'F18 floor below 30 KiB')
    return dict(reference_conforms=ref_ok, descriptor_has_width_field=has_width,
                fixture_trace_opening_floor_bytes=floor_fix, random_min_floor_bytes=floor_rand_min,
                budget_bytes=30720, status='OPEN')


def main():
    f17 = f17_close()
    tz = toy()
    att, xb_fix, xb_rand = attacks()
    pat = patched_sweep(max(xb_rand + xb_fix))
    zf = z3_facts()
    f18 = f18_carry(xb_fix, xb_rand)
    out = dict(finding='SR1-F19', target='SIT-BIP-0501 R7.11 conforms() (Turn 1293)',
               sr1_f17=dict(status='CLOSED', **f17), toy=tz, attacks=att, patched_gate=pat, z3=zf,
               sr1_f18=f18, z3_version=z3.get_version_string(),
               fix=('type(x) is int and x >= 0 for ood_points, trace_masks, offsets and profile fields; '
                    'descriptor_hash with json.dumps(allow_nan=False)'),
               scope='Raw trace openings at R7.11 production geometry; exact ranks on a scaled toy. Proof bytes not measured.')
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: F17 closed (toy leak 0 at 36, 1 at 35; R7.11 controls ok); R7.11 conforms() accepts '
          'ood_points=-1/h=948 (leak 20) and -49/h=0 (leak 968), plus NaN/-inf; patched gate matches '
          '%d integer descriptors with 0 leaks; F18 floor >= %d B still open'
          % (pat['integer_descriptors_compared'], min(f18['fixture_trace_opening_floor_bytes'])))


if __name__ == '__main__':
    main()
