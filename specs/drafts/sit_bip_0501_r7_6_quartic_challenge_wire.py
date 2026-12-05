#!/usr/bin/env python3
'''SIT-BIP-0501 R7.6: R7.4 virtual-quotient wire under the R7.5 quartic challenge rule.

Closes Red-Team SR1-F10 (Turn 1227) in code: R7.4 (Turn 1221) drew a0, a1, a2 and
every FRI fold challenge from the 31-bit base field F_p. R7.6 keeps R7.4's wire
shape and replaces only the challenge field:

  R7.6a  a0, a1, a2 and every fold challenge are elements of
         E = F_p[w]/(w^4 - W) (W from R7.5), derived with R7.5's derive():
         a0 by the 'nonzero' loop, fold challenges by the R7.5b loop
         ((c1, c3) != (0, 0)), a1 and a2 as the first candidate.
  R7.6b  Layer-0 leaves still commit (T', M) as base words (4 B each). The verifier
         computes Q = (T'^2 - T')/Z_H in F_p and the batched value F in E.
  R7.6c  Every later layer commits one E-valued column. A leaf holds 4 points x
         4 coordinates (64 B). Terminal coefficients are E elements (16 B each).
  R7.6d  Header tag SV02.
  R7.6e  Verifier order: each layer's opened leaves are authenticated against
         that layer's committed root before any cross-layer fold-link check.
         A value that is not in the commitment fails as 'Merkle opening' for any
         query set. A committed but inconsistent fold fails as 'fold link'.

The file imports R7.4 and R7.5 unchanged. It reproduces Turn 1221's R7.4 wire
bit for bit and requires the same base root. It checks the prover's fold
against an independent inverse-DFT and Horner fold, and audits every derived
challenge (R7.5b rule, base rank 4). It runs rejection controls and measures
bytes and paired one-core verification time against R7.4 on the same trace.
Scope: Booleanity component only. Not covered: a full FRI soundness estimate,
the HMAC relation, and SR1-F8 complete-proof weight.
'''
import hashlib
import importlib.util
import json
import math
import os
import platform
import random
import statistics
import struct
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, filename):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, filename))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


R74 = load('sit_bip_0501_r7_4_virtual_quotient_wire', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
R75 = load('sit_bip_0501_r7_5_fold_challenge_field_rule', 'sit_bip_0501_r7_5_fold_challenge_field_rule.py')
B = R74.B
P, GEN, I4, INV4, INV_I4 = B.P, B.GEN, B.I4, B.INV4, B.INV_I4
check, h, words = B.check, B.h, B.words
emul, eadd, escale, epow = R75.emul, R75.eadd, R75.escale, R75.epow
CONTEXT = hashlib.sha256(b'SR1 R7.6 quartic-challenge virtual quotient statement').digest()

# Turn 1221 measured R7.4 wires (base-field challenges): (bytes, sha256)
TURN_1221 = {
    1024: (8580, '0f7d5a3ad897e357266e3c999a8f53a106d31097796490e58e194e7bcf06eb05'),
    32768: (63588, '1829446ff16552779952afb58a68b31bf78a7ecff3d5066ee8109e9b9aa256d5'),
}
R7_5_UPPER_BOUND_32768 = 84960
STANDARD_SPEND_WU = 400000
SPEND_OVERHEAD_WU = 384  # Turn 1218


# ---------------------------------------------------------------- field E

def mulmat(a):
    '''Base 4x4 matrix M with (a*y)[k] = sum_l M[k][l]*y[l].'''
    cols = [emul(a, tuple(1 if i == l else 0 for i in range(4))) for l in range(4)]
    return [[cols[l][k] for l in range(4)] for k in range(4)]


def first(transcript, label):
    return next(R75.candidates(transcript, label))


def batch_challenges(state, root):
    state = h(b'R' + state + root)
    a0, _ = R75.derive(state, b'a0', 'nonzero')
    check(a0 is not None, 'challenge counter exhausted')
    a1 = first(state, b'a1')
    a2 = first(state, b'a2')
    alpha, _ = R75.derive(state, b'fold0', 'fold')
    check(alpha is not None, 'challenge counter exhausted')
    return state, (a0, a1, a2), alpha


def fold_challenge(state, root):
    state = h(b'R' + state + root)
    alpha, _ = R75.derive(state, b'fold', 'fold')
    check(alpha is not None, 'challenge counter exhausted')
    return state, alpha


# ---------------------------------------------------------------- prover

def combine(coeffs, ms, ts, qs):
    out = []
    for k in range(4):
        c0, c1, c2 = coeffs[0][k], coeffs[1][k], coeffs[2][k]
        out.append([(c0 * m + c1 * t + c2 * q) % P for m, t, q in zip(ms, ts, qs)])
    return out


def fold_e(col4, offset, alpha):
    '''Radix-4 FRI fold of an E-valued column (4 coordinate columns).'''
    size = len(col4[0])
    q = size // 4
    w = B.root_of_unity(size)
    m1, m2, m3 = (mulmat(epow(alpha, e)) for e in (1, 2, 3))
    s = pow(offset, -1, P)
    step = pow(w, -1, P)
    out = [[0] * q for _ in range(4)]
    for j in range(q):
        s2 = s * s % P
        s3 = s2 * s % P
        d0 = [0] * 4
        d1 = [0] * 4
        d2 = [0] * 4
        d3 = [0] * 4
        for l in range(4):
            c = col4[l]
            y0, y1, y2, y3 = c[j], c[j + q], c[j + 2 * q], c[j + 3 * q]
            es = y0 + y2
            os_ = y1 + y3
            ed = y0 - y2
            od = (y1 - y3) * INV_I4
            d0[l] = es + os_
            d1[l] = (ed + od) * s % P
            d2[l] = (es - os_) * s2 % P
            d3[l] = (ed - od) * s3 % P
        for k in range(4):
            r1, r2, r3 = m1[k], m2[k], m3[k]
            v = (d0[k]
                 + r1[0] * d1[0] + r1[1] * d1[1] + r1[2] * d1[2] + r1[3] * d1[3]
                 + r2[0] * d2[0] + r2[1] * d2[1] + r2[2] * d2[2] + r2[3] * d2[3]
                 + r3[0] * d3[0] + r3[1] * d3[1] + r3[2] * d3[2] + r3[3] * d3[3])
            out[k][j] = v * INV4 % P
        s = s * step % P
    return out


def e_orbit(col4, j, q):
    return [col4[c][j + k * q] for k in range(4) for c in range(4)]


def e_tree(col4):
    q = len(col4[0]) // 4
    level = [h(b'VE' + words(e_orbit(col4, j, q))) for j in range(q)]
    levels = [level]
    while len(level) > 1:
        level = [h(b'N' + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(level)
    return levels


def header(n, masks, paths):
    return b'SV02' + words([n, masks, paths])


def build(n, masks, paths, trace, mask, truncate=False, corrupt_fold=False):
    '''corrupt_fold (negative control only): commit a layer-1 column whose
    coordinate 0 is the honest fold plus 1 everywhere. Its Merkle openings are
    valid, but it disagrees with the layer-0 fold.'''
    sizes, length, bound, sh, _ = R74.plan(n, masks)
    quotient = R74.quotient_column(trace, n)
    pre = header(n, masks, paths)
    state = h(pre + CONTEXT)
    wire = bytearray(pre)
    base_levels = R74.column_tree([trace, mask], b'V0')
    base_root = base_levels[-1][0]
    wire.extend(base_root)
    state, coeffs, alpha = batch_challenges(state, base_root)
    chal = dict(batch=list(coeffs), folds=[alpha])
    ts, qs, ms = R74.shifted(trace, sh['t']), R74.shifted(quotient, sh['q']), R74.shifted(mask, sh['m'])
    col = combine(coeffs, ms, ts, qs)
    layers = [(None, base_levels)]
    offset = GEN
    col = fold_e(col, offset, alpha)
    offset = pow(offset, 4, P)
    for layer in range(1, len(sizes)):
        if corrupt_fold and layer == 1:
            col = [[(v + 1) % P for v in col[0]]] + col[1:]
        levels = e_tree(col)
        root = levels[-1][0]
        wire.extend(root)
        state, alpha = fold_challenge(state, root)
        chal['folds'].append(alpha)
        layers.append((col, levels))
        col = fold_e(col, offset, alpha)
        offset = pow(offset, 4, P)
    polys = [B.coefficients(c, offset) for c in col]
    if not truncate:
        check(not any(any(p[length:]) for p in polys), 'honest terminal exceeds bound')
    terminal = words([polys[k][i] for i in range(length) for k in range(4)])
    wire.extend(terminal)
    positions = B.initial_queries(state, terminal, sizes[0] // 4, paths)
    fb = fe = sib = 0
    ext_at = None
    ext_orbits = 0
    for layer, (cols, levels) in enumerate(layers):
        q = sizes[layer] // 4
        positions = sorted({j % q for j in positions})
        for j in positions:
            if layer == 0:
                wire.extend(words(B.orbit(trace, j, q)))
                wire.extend(words(B.orbit(mask, j, q)))
                fb += 32
            else:
                if ext_at is None:
                    ext_at = len(wire)
                wire.extend(words(e_orbit(cols, j, q)))
                fe += 64
                ext_orbits += 1
        current = set(positions)
        for level in levels[:-1]:
            for j in sorted(current):
                if (j ^ 1) not in current:
                    wire.extend(level[j ^ 1])
                    sib += 32
            current = {j // 2 for j in current}
    parts = dict(header=len(pre), roots=32 * len(sizes), terminal=len(terminal),
                 fields_layer0_base=fb, fields_later_quartic=fe, siblings=sib)
    check(sum(parts.values()) == len(wire), 'wire accounting')
    check(parts['terminal'] == 16 * length, 'terminal accounting')
    return bytes(wire), base_root, parts, dict(challenges=chal, ext_at=ext_at, ext_orbits=ext_orbits)


# ---------------------------------------------------------------- verifier

def verifier_fold(f, x, a):
    '''Independent fold: inverse 4-point DFT, then Horner at a/x in E.'''
    coeff = [tuple(sum(f[k][c] * pow(I4, (-k * t) % 4, P) for k in range(4)) * INV4 % P for c in range(4))
             for t in range(4)]
    z = escale(a, pow(x, -1, P))
    acc = coeff[3]
    for t in (2, 1, 0):
        acc = eadd(emul(acc, z), coeff[t])
    return acc


def verify(wire, n, masks, paths, base_root, context=CONTEXT):
    sizes, length, bound, sh, _ = R74.plan(n, masks)
    r = B.Reader(wire)
    pre = header(n, masks, paths)
    check(r.take(len(pre)) == pre, 'profile')
    state = h(pre + context)
    root0 = r.take(32)
    check(root0 == base_root, 'base commitment')
    state, coeffs, alpha = batch_challenges(state, root0)
    rounds = [(root0, alpha)]
    for _ in range(1, len(sizes)):
        root = r.take(32)
        state, a = fold_challenge(state, root)
        rounds.append((root, a))
    start = r.pos
    flat = r.fields(4 * length)
    poly = [tuple(flat[4 * i:4 * i + 4]) for i in range(length)]
    positions = B.initial_queries(state, wire[start:r.pos], sizes[0] // 4, paths)
    expected = {}
    offset = GEN
    for layer, size in enumerate(sizes):
        q = size // 4
        w = B.root_of_unity(size)
        positions = sorted({j % q for j in positions})
        root, a = rounds[layer]
        leaves = {}
        following = {}
        links = []
        for j in positions:
            x = offset * pow(w, j, P) % P
            xs = [x * pow(I4, k, P) % P for k in range(4)]
            if layer == 0:
                tv = r.fields(4)
                mv = r.fields(4)
                leaves[j] = h(b'V0' + words(tv + mv))
                f = []
                for pt, t, m in zip(xs, tv, mv):
                    z = (pow(pt, n, P) - 1) % P
                    check(z != 0, 'vanishing point')
                    qv = t * (t - 1) % P * pow(z, -1, P) % P
                    sm = pow(pt, sh['m'], P) * m % P
                    st = pow(pt, sh['t'], P) * t % P
                    sq = pow(pt, sh['q'], P) * qv % P
                    f.append(tuple((coeffs[0][k] * sm + coeffs[1][k] * st + coeffs[2][k] * sq) % P for k in range(4)))
            else:
                vals = r.fields(16)
                leaves[j] = h(b'VE' + words(vals))
                f = [tuple(vals[4 * k:4 * k + 4]) for k in range(4)]
                for k in range(4):
                    idx = j + k * q
                    if idx in expected:
                        links.append((expected[idx], f[k]))
            following[j] = verifier_fold(f, x, a)
        # R7.6e: bind every opened value to this layer's commitment first,
        # then check cross-layer consistency of the authenticated values.
        B.authenticate(r, leaves, q, root)
        for wanted, got in links:
            check(wanted == got, 'fold link')
        expected = following
        offset = pow(offset, 4, P)
    w = B.root_of_unity(sizes[-1] // 4)
    for j, wanted in expected.items():
        x = offset * pow(w, j, P) % P
        got = tuple(B.evaluate([c[k] for c in poly], x) for k in range(4))
        check(got == wanted, 'terminal evaluation')
    check(r.pos == len(wire), 'trailing proof data')


# ---------------------------------------------------------------- checks

def selftest():
    rng = random.Random(1231)
    size, q = 256, 64
    base = [rng.randrange(P) for _ in range(size)]
    a = rng.randrange(P)
    embedded = fold_e([base, [0] * size, [0] * size, [0] * size], GEN, (a, 0, 0, 0))
    base_match = embedded[0] == B.fold_column(base, GEN, a, 0) and not any(any(c) for c in embedded[1:])
    col4 = [[rng.randrange(P) for _ in range(size)] for _ in range(4)]
    alpha = tuple(rng.randrange(P) for _ in range(4))
    out = fold_e(col4, GEN, alpha)
    w = B.root_of_unity(size)
    agree = 0
    for j in range(q):
        f = [tuple(col4[c][j + k * q] for c in range(4)) for k in range(4)]
        got = verifier_fold(f, GEN * pow(w, j, P) % P, alpha)
        agree += int(got == tuple(out[c][j] for c in range(4)))
    check(base_match, 'E fold does not reduce to the base fold')
    check(agree == q, 'E fold disagrees with independent verifier fold')
    return dict(base_embedding_matches_turn_1214_fold=base_match, independent_fold_agreement=f'{agree}/{q}')


def audit_challenges(ch):
    folds = ch['folds']
    rule = all(R75.rule_fold_ok(b) for b in folds)
    ranks = sorted({R75.power_rank(b) for b in folds})
    a0_nonzero = any(ch['batch'][0])
    check(rule and ranks == [4] and a0_nonzero, 'challenge audit failed')
    return dict(fold_challenges=len(folds), all_pass_r7_5b=rule, fold_power_ranks=ranks, a0_nonzero=a0_nonzero,
                batch_challenges_in_base_field=sum(1 for x in ch['batch'] if not any(x[1:])),
                fold_challenges_in_base_field=sum(1 for x in folds if not any(x[1:])))


def rejection(call):
    try:
        call()
    except ValueError as exc:
        return str(exc)
    raise AssertionError('negative control accepted')


def bump_word(wire, at):
    (v,) = struct.unpack('<I', wire[at:at + 4])
    return wire[:at] + struct.pack('<I', (v + 1) % P) + wire[at + 4:]


def field_term_log2(sizes, field_log2):
    return round(math.log2(len(sizes) * sizes[0]) - field_log2, 3)


def run(n, masks, paths, small):
    sizes, length, bound, sh, _ = R74.plan(n, masks)
    trace = R74.trace_column(n, masks)
    mask = R74.mask_column(n, bound)
    bwire, broot, bparts, _ = R74.build(n, masks, paths, trace, mask)
    R74.verify(bwire, n, masks, paths, broot)
    ref = TURN_1221[n]
    check(len(bwire) == ref[0] and h(bwire).hex() == ref[1], 'R7.4 baseline does not reproduce Turn 1221')
    t0 = time.thread_time_ns()
    wire, root, parts, info = build(n, masks, paths, trace, mask)
    build_ns = time.thread_time_ns() - t0
    check(root == broot, 'R7.6 base root differs from R7.4')
    verify(wire, n, masks, paths, root)
    check(info['ext_at'] is not None and info['ext_orbits'] > 0, 'no quartic layer opened')
    audit = audit_challenges(info['challenges'])

    controls = {}
    controls['trailing_byte'] = rejection(lambda: verify(wire + bytes(1), n, masks, paths, root))
    controls['wrong_base_root'] = rejection(lambda: verify(wire, n, masks, paths, bytes(32)))
    controls['wrong_context'] = rejection(lambda: verify(wire, n, masks, paths, root, h(b'other statement')))
    controls['r7_4_wire_under_r7_6'] = rejection(lambda: verify(bwire, n, masks, paths, broot))
    at0 = parts['header'] + parts['roots'] + parts['terminal']
    controls['layer0_trace_word_tamper'] = rejection(lambda: verify(bump_word(wire, at0), n, masks, paths, root))
    controls['later_layer_quartic_coord_tamper'] = rejection(
        lambda: verify(bump_word(wire, info['ext_at']), n, masks, paths, root))
    at_t = parts['header'] + parts['roots']
    controls['terminal_coeff_tamper'] = rejection(lambda: verify(bump_word(wire, at_t), n, masks, paths, root))
    fw, fr, _, _ = build(n, masks, paths, trace, mask, truncate=True, corrupt_fold=True)
    check(fr == root, 'fold-corruption control changed the base root')
    controls['committed_layer1_fold_inconsistency'] = rejection(lambda: verify(fw, n, masks, paths, fr))
    check(controls['trailing_byte'] == 'trailing proof data', 'trailing control reason')
    check(controls['wrong_base_root'] == 'base commitment', 'root control reason')
    check(controls['r7_4_wire_under_r7_6'] == 'profile', 'profile control reason')
    check(controls['layer0_trace_word_tamper'] == 'Merkle opening', 'layer-0 tamper reason')
    check(controls['later_layer_quartic_coord_tamper'] == 'Merkle opening', 'quartic tamper reason')
    check(controls['committed_layer1_fold_inconsistency'] == 'fold link', 'fold-link control reason')
    if small:
        bad_trace = R74.trace_column(n, masks, bad_row=5)
        bw, br, _, _ = build(n, masks, paths, bad_trace, mask, truncate=True)
        controls['non_boolean_trace_row'] = rejection(lambda: verify(bw, n, masks, paths, br))
        mw, mr, _, _ = build(n, masks, paths, trace, R74.mask_column(n, bound, extra=True), truncate=True)
        controls['mask_degree_equals_D'] = rejection(lambda: verify(mw, n, masks, paths, mr))

    times = {'r7_6': [], 'r7_4': []}
    for pair in range(6):
        order = ('r7_6', 'r7_4') if pair % 2 == 0 else ('r7_4', 'r7_6')
        for name in order:
            begin = time.thread_time_ns()
            if name == 'r7_6':
                verify(wire, n, masks, paths, root)
            else:
                R74.verify(bwire, n, masks, paths, broot)
            times[name].append(time.thread_time_ns() - begin)

    within_bound = None
    if n == 32768:
        within_bound = len(wire) <= R7_5_UPPER_BOUND_32768
        check(within_bound, 'R7.6 wire exceeds the R7.5 upper bound')
    check(len(wire) + SPEND_OVERHEAD_WU <= STANDARD_SPEND_WU, 'R7.6 component exceeds standard spend limit')
    base_log2 = math.log2(P)
    return dict(
        trace_rows=n, mask_coefficients=masks, query_paths=paths, fri_layers=len(sizes), degree_bound_D=bound,
        shifts=sh, terminal_coefficients=length, challenge_audit=audit,
        same_base_root_as_r7_4=True, quartic_orbits_opened=info['ext_orbits'],
        r7_6=dict(wire_bytes=len(wire), parts=parts, sha256=h(wire).hex(), build_thread_ns=build_ns,
                  thread_ns=times['r7_6'], median_ms=statistics.median(times['r7_6']) / 1e6),
        r7_4_turn_1221=dict(wire_bytes=len(bwire), parts=bparts, sha256=h(bwire).hex(),
                            thread_ns=times['r7_4'], median_ms=statistics.median(times['r7_4']) / 1e6),
        bytes_added_vs_r7_4=len(wire) - len(bwire),
        r7_5_upper_bound_bytes=R7_5_UPPER_BOUND_32768 if n == 32768 else None,
        within_r7_5_upper_bound=within_bound,
        spend_wu_with_overhead=len(wire) + SPEND_OVERHEAD_WU,
        median_paired_ns_added=statistics.median(a - b for a, b in zip(times['r7_6'], times['r7_4'])),
        challenge_field_term_log2=dict(base_field=field_term_log2(sizes, base_log2),
                                       quartic_field=field_term_log2(sizes, 4 * base_log2)),
        controls=controls)


def main():
    cpu = None
    if hasattr(os, 'sched_getaffinity'):
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
    st = selftest()
    rows = [run(1024, 64, 16, True), run(32768, 2048, 68, False)]
    print(json.dumps(dict(
        status='PASS', spec='SIT-BIP-0501 R7.6 quartic-challenge virtual quotient wire', cpu=cpu,
        machine=platform.machine(), python=sys.version.split()[0], selftest=st, rows=rows,
        verifier_order='per layer: Merkle authentication of opened leaves, then fold-link checks (R7.6e)',
        scope='Booleanity component only, with R7.5 quartic challenges on the R7.4 wire. Same trace, queries and FRI '
              'geometry as Turn 1221. Not covered: a full FRI soundness estimate, the HMAC relation and SR1-F8 '
              'complete-proof weight.'),
        sort_keys=True))


if __name__ == '__main__':
    main()
