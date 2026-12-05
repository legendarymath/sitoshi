"""SIT-BIP-0501 R7.4: virtual Booleanity quotient under the R7.3 FRI mask.

Rule (wire format SV01, research profile):
  * Round-1 leaf at orbit j commits only the masked trace T' and the R7.3 mask M.
  * No quotient oracle exists. At every opened layer-0 point x the verifier computes
        Q(x) = (T'(x)^2 - T'(x)) / (x^n - 1)
    and the batched FRI input
        F(x) = a0*x^sM*M(x) + a1*x^sT*T'(x) + a2*x^sQ*Q(x),
    where a0 != 0, a1 and a2 are drawn after the round-1 root and every shift aligns
    that component's exact degree bound to the common bound D.
  * Later rounds commit one folded column each, so there is one Merkle path per round.

The file compares measured bytes and one-core verification time with Turn 1214's
joint encoding, using that module unchanged on the same trace evaluations.
Challenges are drawn from the 31-bit base field, as in the baseline. A production
profile draws them from the quartic extension (Turn 1196). This file does not
estimate soundness or privacy. R7.3's lemma covers privacy because F at the
openings is a function of T'(X) and M(X).
"""
import hashlib
import importlib.util
import json
import os
import platform
import statistics
import struct
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
BASE_PATH = os.path.join(ROOT, 'implementation', 'crypto', 'sr1_joint_trace_share_degree_wire.py')


def load_base():
    spec = importlib.util.spec_from_file_location('sr1_joint_trace_share_degree_wire', BASE_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


B = load_base()
P, GEN, I4, INV4 = B.P, B.GEN, B.I4, B.INV4
check, h, words = B.check, B.h, B.words
CONTEXT = hashlib.sha256(b'SR1 R7.4 virtual quotient benchmark statement').digest()


def trace_column(n, masks, bad_row=None):
    """Same construction as Turn 1214's fixture trace, with an optional non-bit row."""
    bits = [v & 1 for v in hashlib.shake_256(b'trace').digest(n)]
    if bad_row is not None:
        bits[bad_row] = 2
    poly = B.coefficients(bits, 1) + [0] * masks
    for j, value in enumerate(B.public_words(b'public trace mask', masks)):
        poly[j] = (poly[j] - value) % P
        poly[n + j] = value
    return B.evaluate_domain(poly, 8 * n)


def plan(n, masks):
    sizes = []
    size = 8 * n
    while size > 64:
        sizes.append(size)
        size //= 4
    divisor = 4 ** len(sizes)
    count_t = n + masks
    count_q = n + 2 * masks - 1
    length = (max(count_t, count_q) + divisor - 1) // divisor
    bound = length * divisor
    check(length < size, 'terminal degree exceeds domain')
    shifts = dict(t=bound - count_t, q=bound - count_q, m=0)
    return sizes, length, bound, shifts, count_q


def quotient_column(trace, n):
    size = len(trace)
    w = B.root_of_unity(size)
    period = size // n
    inv = []
    for j in range(period):
        z = (pow(GEN * pow(w, j, P) % P, n, P) - 1) % P
        check(z != 0, 'vanishing polynomial is zero on the domain')
        inv.append(pow(z, -1, P))
    return [v * (v - 1) % P * inv[j % period] % P for j, v in enumerate(trace)]


def mask_column(n, bound, extra=False):
    count = bound + (1 if extra else 0)
    return B.evaluate_domain(B.public_words(b'SR1 R7.4 public fixture mask M', count), 8 * n)


def header(n, masks, paths):
    return b'SV01' + words([n, masks, paths])


def batch_challenges(state, root):
    state = h(b'R' + state + root)
    out = []
    counter = 0
    while len(out) < 4:
        v = int.from_bytes(h(b'A' + state + words([counter])), 'little') % P
        counter += 1
        if not out and v == 0:
            continue  # R7.3 requires a0 != 0
        out.append(v)
    return state, out[:3], out[3]


def fold_challenge(state, root):
    state = h(b'R' + state + root)
    return state, int.from_bytes(h(b'C' + state), 'little') % P


def shifted(col, s):
    if s == 0:
        return col
    w = B.root_of_unity(len(col))
    return B.scale(col, pow(GEN, s, P), pow(w, s, P))


def column_tree(cols, tag):
    q = len(cols[0]) // 4
    level = [h(tag + words([v for c in cols for v in B.orbit(c, j, q)])) for j in range(q)]
    levels = [level]
    while len(level) > 1:
        level = [h(b'N' + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(level)
    return levels


def build(n, masks, paths, trace, mask, truncate=False):
    sizes, length, bound, sh, _ = plan(n, masks)
    quotient = quotient_column(trace, n)
    pre = header(n, masks, paths)
    state = h(pre + CONTEXT)
    wire = bytearray(pre)
    base_levels = column_tree([trace, mask], b'V0')
    base_root = base_levels[-1][0]
    wire.extend(base_root)
    state, coeffs, alpha = batch_challenges(state, base_root)
    check(coeffs[0] != 0, 'a0 is zero')
    ts, qs, ms = shifted(trace, sh['t']), shifted(quotient, sh['q']), shifted(mask, sh['m'])
    col = [(coeffs[0] * m + coeffs[1] * t + coeffs[2] * q) % P for m, t, q in zip(ms, ts, qs)]
    layers = [([trace, mask], base_levels)]
    offset = GEN
    col = B.fold_column(col, offset, alpha, 0)
    offset = pow(offset, 4, P)
    for _ in range(1, len(sizes)):
        levels = column_tree([col], b'VF')
        root = levels[-1][0]
        wire.extend(root)
        state, alpha = fold_challenge(state, root)
        layers.append(([col], levels))
        col = B.fold_column(col, offset, alpha, 0)
        offset = pow(offset, 4, P)
    poly = B.coefficients(col, offset)
    if not truncate:
        check(not any(poly[length:]), 'honest terminal exceeds bound')
    terminal = words(poly[:length])
    wire.extend(terminal)
    positions = B.initial_queries(state, terminal, sizes[0] // 4, paths)
    field_bytes = 0
    sibling_bytes = 0
    for layer, (cols, levels) in enumerate(layers):
        q = sizes[layer] // 4
        positions = sorted({j % q for j in positions})
        for j in positions:
            for c in cols:
                wire.extend(words(B.orbit(c, j, q)))
                field_bytes += 16
        current = set(positions)
        for level in levels[:-1]:
            for j in sorted(current):
                if (j ^ 1) not in current:
                    wire.extend(level[j ^ 1])
                    sibling_bytes += 32
            current = {j // 2 for j in current}
    parts = dict(header=len(pre), roots=32 * len(sizes), terminal=len(terminal), fields=field_bytes, siblings=sibling_bytes)
    check(sum(parts.values()) == len(wire), 'wire accounting')
    return bytes(wire), base_root, parts, coeffs[0]


def verify(wire, n, masks, paths, base_root, context=CONTEXT):
    sizes, length, bound, sh, _ = plan(n, masks)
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
    poly = r.fields(length)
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
                    f.append((coeffs[0] * pow(pt, sh['m'], P) * m + coeffs[1] * pow(pt, sh['t'], P) * t + coeffs[2] * pow(pt, sh['q'], P) * qv) % P)
            else:
                f = r.fields(4)
                leaves[j] = h(b'VF' + words(f))
                for k in range(4):
                    idx = j + k * q
                    if idx in expected:
                        check(expected[idx] == f[k], 'fold link')
            coeff = [sum(f[k] * pow(I4, (-k * t) % 4, P) for k in range(4)) * INV4 % P for t in range(4)]
            following[j] = B.evaluate(coeff, a * pow(x, -1, P) % P)
        B.authenticate(r, leaves, q, root)
        expected = following
        offset = pow(offset, 4, P)
    w = B.root_of_unity(sizes[-1] // 4)
    for j, wanted in expected.items():
        x = offset * pow(w, j, P) % P
        check(B.evaluate(poly, x) == wanted, 'terminal evaluation')
    check(r.pos == len(wire), 'trailing proof data')


def rejection(call):
    try:
        call()
    except ValueError as exc:
        return str(exc)
    raise AssertionError('negative control accepted')


def run(n, masks, paths, small):
    sizes, length, bound, sh, count_q = plan(n, masks)
    columns = B.fixture(n, masks)
    trace = trace_column(n, masks)
    check(trace == columns[0], 'trace differs from Turn 1214 fixture')
    mask = mask_column(n, bound)
    wire, root, parts, a0 = build(n, masks, paths, trace, mask)
    verify(wire, n, masks, paths, root)
    jwire, jroots, jparts = B.build(1, n, masks, paths, columns)
    B.verify(jwire, 1, n, masks, paths, jroots)
    controls = {}
    controls['trailing_byte'] = rejection(lambda: verify(wire + bytes(1), n, masks, paths, root))
    controls['wrong_base_root'] = rejection(lambda: verify(wire, n, masks, paths, bytes(32)))
    controls['wrong_context'] = rejection(lambda: verify(wire, n, masks, paths, root, h(b'other statement')))
    at = parts['header'] + parts['roots'] + parts['terminal']
    (v,) = struct.unpack('<I', wire[at:at + 4])
    tampered = wire[:at] + struct.pack('<I', (v + 1) % P) + wire[at + 4:]
    controls['layer0_trace_word_tamper'] = rejection(lambda: verify(tampered, n, masks, paths, root))
    check(controls['trailing_byte'] == 'trailing proof data', 'trailing control reason')
    check(controls['wrong_base_root'] == 'base commitment', 'root control reason')
    check(controls['layer0_trace_word_tamper'] == 'Merkle opening', 'tamper control reason')
    quotient_degree = None
    if small:
        qpoly = B.coefficients(quotient_column(trace, n), GEN)
        check(not any(qpoly[count_q:]) and qpoly[count_q - 1] != 0, 'virtual quotient degree bound not tight')
        bad_trace = trace_column(n, masks, bad_row=5)
        bad_q = B.coefficients(quotient_column(bad_trace, n), GEN)
        check(any(bad_q[count_q:]), 'non-Boolean quotient unexpectedly low degree')
        quotient_degree = dict(count_q=count_q, honest_tight=True, non_boolean_exceeds=True)
        bw, br, _, _ = build(n, masks, paths, bad_trace, mask, truncate=True)
        controls['non_boolean_trace_row'] = rejection(lambda: verify(bw, n, masks, paths, br))
        mw, mr, _, _ = build(n, masks, paths, trace, mask_column(n, bound, extra=True), truncate=True)
        controls['mask_degree_equals_D'] = rejection(lambda: verify(mw, n, masks, paths, mr))
    times = {'virtual': [], 'joint': []}
    for pair in range(6):
        order = ('virtual', 'joint') if pair % 2 == 0 else ('joint', 'virtual')
        for name in order:
            begin = time.thread_time_ns()
            if name == 'virtual':
                verify(wire, n, masks, paths, root)
            else:
                B.verify(jwire, 1, n, masks, paths, jroots)
            times[name].append(time.thread_time_ns() - begin)
    joint_plus_mask = len(jwire) + 16 * paths  # R7.3: one extra field word per opened layer-0 point, 4 points per orbit
    return dict(
        trace_rows=n, mask_coefficients=masks, query_paths=paths, fri_layers=len(sizes), degree_bound_D=bound,
        shifts=sh, terminal_coefficients=length, a0_nonzero=a0 != 0, quotient_degree_check=quotient_degree,
        virtual=dict(wire_bytes=len(wire), parts=parts, sha256=h(wire).hex(), thread_ns=times['virtual'], median_ms=statistics.median(times['virtual']) / 1e6),
        joint_turn_1214=dict(wire_bytes=len(jwire), parts=jparts, sha256=h(jwire).hex(), thread_ns=times['joint'], median_ms=statistics.median(times['joint']) / 1e6),
        joint_plus_r7_3_mask_bytes_computed=joint_plus_mask,
        bytes_saved_vs_joint=len(jwire) - len(wire),
        bytes_saved_vs_joint_plus_mask=joint_plus_mask - len(wire),
        median_paired_ns_saved=statistics.median(j - v for v, j in zip(times['virtual'], times['joint'])),
        controls=controls)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = [run(1024, 64, 16, True), run(32768, 2048, 68, False)]
    for row in rows:
        check(row['bytes_saved_vs_joint'] > 0, 'virtual encoding is not smaller than Turn 1214 joint')
    print(json.dumps(dict(
        status='PASS', spec='SIT-BIP-0501 R7.4 virtual Booleanity quotient under the R7.3 mask', cpu=cpu,
        machine=platform.machine(), python=sys.version.split()[0], baseline_source=os.path.relpath(BASE_PATH, ROOT),
        rows=rows,
        scope='Serialized Booleanity component with the R7.3 mask column and a verifier-computed quotient. Same trace, query count and FRI geometry as Turn 1214. Base-field challenges, as in that baseline. No full HMAC relation, wallet linkage, soundness estimate or new privacy measurement; R7.3 covers privacy.'),
        sort_keys=True))


if __name__ == '__main__':
    main()
