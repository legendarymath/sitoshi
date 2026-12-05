#!/usr/bin/env python3
'''SIT-BIP-0501 R5 (Turn 1174): Red-Team finding SR1-F5 -- the Booleanity FRI opens the unmasked trace.

Claim under test. R5 counts proof bytes for the Turn 1163 prover, whose first oracle is the
low-degree extension of the raw HMAC-SHA512 trace T (30,408 secret bits, zero padded to n = 32,768).
The prover uses no randomness. Every opened layer-0 value is T(x) at a public coset point x, so

    T(x) = sum_j L_j(x) * t_j  (mod p),   L_j(x) = (x^n - 1)/n * w^j/(x - w^j)

is a linear equation with public coefficients in the secret trace bits t_j. At R5's live point
(rate 1/8, q = 68, g = 20) a proof opens 4*68 = 272 such values. Three 251-bit values already exceed
the 512-bit seed by 128 bits, so a published proof determines the seed information-theoretically and
the proof is not zero-knowledge. The trace root is likewise an unsalted function of the seed.

This audit (1) checks the linear identity on real opened values, (2) shows the transcript is
byte-identical across runs, and (3) measures the matched cost of the standard repair: commit
T' = T + Z_H * R with Z_H = X^n - 1 and deg R < h = 2048. T' equals T on H, so (T'^2 - T')/Z_H stays a
polynomial and Booleanity soundness is unchanged; the FRI degree bound becomes 2n at the same rate.
R is drawn from a labelled hash so the run is reproducible; a wallet must use fresh OS randomness.
The hiding condition used (h >= revealed field elements) is the usual Z_H*R masking heuristic; the
quadratic quotient mixing means it is not a full zero-knowledge proof.
'''
import hashlib
import importlib.util
import json
import statistics
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC_1163 = ROOT / 'implementation' / 'crypto' / 'sr1_fri_boolean_trace_openings.py'
SRC_R5 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r5_fri_query_rule.py'
RATE = 8
GRIND = 20
NONCE = 8
H_MASK = 2048
LEAK_ROWS = 4
T1174_WIRE = 100008
SEED_BITS = 512
MARGIN = 128
FIELD_BITS = 251
BUDGET = 29999
TRACE_BITS = 30408
START = time.time()


def log(msg):
    print('[f5 %7.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def setup(tag):
    m = load('f5_1163_' + tag, SRC_1163)
    r5 = load('f5_r5_' + tag, SRC_R5)
    m.RATE = RATE
    m.QUERIES = r5.queries(RATE, GRIND, False)
    box = r5.install_r5(m, GRIND)
    return m, r5, box


def rejects(call):
    try:
        call()
    except Exception as error:
        return type(error).__name__ + ': ' + str(error)
    raise RuntimeError('tampered or invalid proof accepted')


def batch_inv(xs, p):
    pref = [1] * (len(xs) + 1)
    for i, x in enumerate(xs):
        pref[i + 1] = pref[i] * x % p
    inv = pow(pref[-1], -1, p)
    out = [0] * len(xs)
    for i in range(len(xs) - 1, -1, -1):
        out[i] = inv * pref[i] % p
        inv = inv * xs[i] % p
    return out


def commit_z(m, values, nz, allow_invalid=False):
    # Turn 1163 commit() with the Booleanity vanishing polynomial X^nz - 1 decoupled from the degree bound.
    p = m.P
    big_n = len(values)
    length = m.RATE * big_n
    m.require(pow(m.GEN, length, p) != 1, 'coset overlaps trace domain')
    m.require(big_n % nz == 0, 'vanishing set must divide the domain')
    coeff = m.scale(m.fft(values, True), m.GEN)
    vals = m.fft(coeff + [0] * (length - big_n))
    bound, shift, state = big_n, m.GEN, m.initial(big_n)
    layers = []
    while bound > m.FINAL:
        w = m.field_root(length)
        stride = length // 4
        rows = list(zip(vals[:stride], vals[stride:2 * stride], vals[2 * stride:3 * stride], vals[3 * stride:]))
        levels = m.tree(rows)
        state = m.digest(state + levels[-1][0])
        alpha = m.challenge(state, b'fold')
        inv_i = pow(w, -stride, p)
        inv_w = pow(w, -1, p)
        t = alpha * pow(shift, -1, p) % p
        first = not layers
        if first:
            beta = m.challenge(state, b'quotient')
            period = length // nz
            inv_z = [pow((pow(shift * pow(w, j, p) % p, nz, p) - 1) % p, -1, p) for j in range(period)]
        folded = []
        for j, row in enumerate(rows):
            if first:
                row = m.initial_mix(row, beta, [inv_z[(j + k * stride) % period] for k in range(4)])
            folded.append(m.fold(row, t, inv_i))
            t = t * inv_w % p
        layers.append((rows, levels))
        vals = folded
        length, bound, shift = stride, bound // 4, pow(shift, 4, p)
    terminal = m.scale(m.fft(vals, True), pow(shift, -1, p))
    if not allow_invalid:
        m.require(not any(terminal[bound:]), 'terminal degree')
    rem = b''.join(m.enc(x) for x in terminal[:bound])
    pos = m.positions(m.digest(state + rem), m.RATE * big_n)
    return layers, rem, pos


def verify_z(m, wire, big_n, nz, expected_root):
    # Turn 1163 verify(shared=True) with the vanishing exponent nz instead of the degree bound.
    p = m.P
    offset = 0

    def read(count):
        nonlocal offset
        m.require(offset + count <= len(wire), 'short packet')
        out = wire[offset:offset + count]
        offset += count
        return out

    def scalar():
        x = int.from_bytes(read(32), 'little')
        m.require(x < p, 'noncanonical scalar')
        return x

    shapes = []
    bound, length, shift, state = big_n, m.RATE * big_n, m.GEN, m.initial(big_n)
    while bound > m.FINAL:
        root = read(32)
        if not shapes:
            m.require(root == expected_root, 'statement commitment')
        state = m.digest(state + root)
        shapes.append((length, shift, root, state))
        length, bound, shift = length // 4, bound // 4, pow(shift, 4, p)
    coeff = [scalar() for _ in range(bound)]
    pos = m.positions(m.digest(state + b''.join(map(m.enc, coeff))), big_n * m.RATE)
    needed = {}
    for level, (size, base, root, transcript) in enumerate(shapes):
        stride = size // 4
        indexes = sorted({i % stride for i in pos})
        rows = {i: [scalar() for _ in range(4)] for i in indexes}
        for i, prior in needed.items():
            m.require(rows[i % stride][i // stride] == prior, 'layer link')
        nodes = {i: m.leaf(rows[i]) for i in indexes}
        width = stride
        while width > 1:
            for i in m.siblings(nodes):
                nodes[i] = read(32)
            nodes = {i // 2: m.parent(nodes[i], nodes[i + 1]) for i in nodes if i % 2 == 0}
            width //= 2
        m.require(nodes[0] == root, 'Merkle path')
        alpha, beta = m.challenge(transcript, b'fold'), m.challenge(transcript, b'quotient')
        w = m.field_root(size)
        iota = pow(w, stride, p)
        needed = {}
        for i, row in rows.items():
            x = base * pow(w, i, p) % p
            if level == 0:
                den = [pow((pow(x * pow(iota, k, p) % p, nz, p) - 1) % p, -1, p) for k in range(4)]
                row = m.initial_mix(row, beta, den)
            needed[i] = m.fold(row, alpha * pow(x, -1, p) % p, pow(iota, -1, p))
        pos = indexes
    w = m.field_root(length)
    for i, expected in needed.items():
        x, value = shift * pow(w, i, p) % p, 0
        for c in reversed(coeff):
            value = (value * x + c) % p
        m.require(expected == value, 'remainder mismatch')
    m.require(offset == len(wire), 'trailing bytes')


def prove(m, box, values, nz=None, allow_invalid=False):
    box['mode'] = 'prove'
    t0 = time.thread_time_ns()
    if nz is None:
        inst = m.commit(values, allow_invalid)
    else:
        inst = commit_z(m, values, nz, allow_invalid)
    ms = (time.thread_time_ns() - t0) / 1e6
    body, parts = m.serialize(inst, True)
    wire = box['nonce'].to_bytes(NONCE, 'little') + body
    return inst, wire, parts, inst[0][0][1][-1][0], ms


def verify(m, box, wire, big_n, nz, root):
    m.require(len(wire) >= NONCE, 'short packet')
    box['nonce'] = int.from_bytes(wire[:NONCE], 'little')
    box['mode'] = 'verify'
    try:
        if nz == big_n:
            m.verify(wire[NONCE:], big_n, root, True)
        else:
            verify_z(m, wire[NONCE:], big_n, nz, root)
    finally:
        box['mode'] = 'prove'


def timed_verify(m, box, wire, big_n, nz, root, reps=3):
    times = []
    for _ in range(reps):
        t0 = time.thread_time_ns()
        verify(m, box, wire, big_n, nz, root)
        times.append(time.thread_time_ns() - t0)
    return round(statistics.median(times) / 1e6, 2)


def mask_values(m, coords, h, seed):
    # Evaluations on the 2n-point subgroup of T' = T + (X^n - 1) * R, deg R < h.
    p = m.P
    n = len(coords)
    tc = m.fft(coords, True)
    mask = [int.from_bytes(hashlib.shake_256(seed + i.to_bytes(4, 'little')).digest(40), 'little') % p for i in range(h)]
    c = list(tc) + [0] * n
    for k, r in enumerate(mask):
        c[k] = (c[k] - r) % p
        c[n + k] = (c[n + k] + r) % p
    vals = m.fft(c)
    require(all(vals[2 * i] == coords[i] % p for i in range(n)), 'masked trace must equal the trace on H')
    return vals, mask


def leak_check(m, inst, coords, big_n, mask=None):
    # Recompute each opened layer-0 value as sum_j L_j(x) t_j from public x and the secret bits.
    p = m.P
    n = len(coords)
    om = m.field_root(n)
    pts = [1] * n
    for j in range(1, n):
        pts[j] = pts[j - 1] * om % p
    ninv = pow(n, -1, p)
    ones = [j for j in range(n) if coords[j]]
    length = m.RATE * big_n
    w = m.field_root(length)
    stride = length // 4
    rows0 = inst[0][0][0]
    out = []
    for i in inst[2][:LEAK_ROWS]:
        for k in range(4):
            x = m.GEN * pow(w, i + k * stride, p) % p
            opened = rows0[i][k]
            zx = (pow(x, n, p) - 1) % p
            invs = batch_inv([(x - pts[j]) % p for j in ones], p)
            lin = zx * ninv % p * (sum(pts[j] * iv for j, iv in zip(ones, invs)) % p) % p
            rec = {'row': i, 'coset_slot': k, 'linear_form_matches': lin == opened}
            if mask is not None:
                rx = 0
                for c in reversed(mask):
                    rx = (rx * x + c) % p
                rec['mask_identity'] = (lin + zx * rx) % p == opened
            out.append(rec)
    return out


def revealed(parts, inst):
    return parts['field_openings'] // 32 + len(inst[1]) // 32


def w_unmasked(tag, leak):
    m, r5, box = setup(tag)
    values, n, mac = r5.fixture(m)
    inst, wire, parts, root, ms = prove(m, box, values)
    out = {'wire_bytes': len(wire), 'sha256': sha(wire), 'trace_root': root.hex(), 'prove_thread_ms': round(ms, 1),
           'verify_thread_ms_median': timed_verify(m, box, wire, n, n, root),
           'parts_bytes': dict(parts, grinding_nonce=NONCE), 'queries': len(inst[2]), 'fri_layers': len(inst[0]),
           'layer0_opened_values': 4 * len(inst[2]), 'revealed_field_elements': revealed(parts, inst),
           'degree_bound': n, 'vanishing_degree': n, 'fixture_hmac': mac.hex()}
    if leak:
        out['tamper_last_byte'] = rejects(lambda: verify(m, box, wire[:-1] + bytes([wire[-1] ^ 1]), n, n, root))
        out['leak'] = leak_check(m, inst, values, n)
    return out


def w_masked(tag, label, leak):
    m, r5, box = setup(tag)
    values, n, mac = r5.fixture(m)
    t0 = time.thread_time_ns()
    vals2, mask = mask_values(m, values, H_MASK, b'Sitoshi/RedTeam/SR1-F5/audit-mask/' + label)
    mask_ms = (time.thread_time_ns() - t0) / 1e6
    big_n = 2 * n
    inst, wire, parts, root, ms = prove(m, box, vals2, nz=n)
    out = {'wire_bytes': len(wire), 'sha256': sha(wire), 'trace_root': root.hex(),
           'mask_thread_ms': round(mask_ms, 1), 'prove_thread_ms': round(ms + mask_ms, 1),
           'verify_thread_ms_median': timed_verify(m, box, wire, big_n, n, root),
           'parts_bytes': dict(parts, grinding_nonce=NONCE), 'queries': len(inst[2]), 'fri_layers': len(inst[0]),
           'layer0_opened_values': 4 * len(inst[2]), 'revealed_field_elements': revealed(parts, inst),
           'degree_bound': big_n, 'vanishing_degree': n, 'mask_degree': H_MASK,
           'quotient_degree_bound': n + 2 * H_MASK, 'fixture_hmac': mac.hex()}
    if leak:
        out['controls'] = {
            'last_byte_flip': rejects(lambda: verify(m, box, wire[:-1] + bytes([wire[-1] ^ 1]), big_n, n, root)),
            'wrong_trace_root': rejects(lambda: verify(m, box, wire, big_n, n, bytes(32))),
            'stock_vanishing_x2n_minus_1': rejects(lambda: verify(m, box, wire, big_n, big_n, root)),
        }
        out['leak'] = leak_check(m, inst, values, big_n, mask)
    return out


def w_small():
    m, r5, box = setup('small')
    small = [i & 1 for i in range(128)]
    a = prove(m, box, small)
    b = prove(m, box, small, nz=len(small))
    c = prove(m, box, small)
    verify(m, box, a[1], 128, 128, a[3])
    vals2, _ = mask_values(m, small, 16, b'small-good')
    good = prove(m, box, vals2, nz=128)
    verify(m, box, good[1], 256, 128, good[3])
    vals3, _ = mask_values(m, small, 16, b'small-other')
    other = prove(m, box, vals3, nz=128)
    verify(m, box, other[1], 256, 128, other[3])
    bad = list(small)
    bad[37] = 2
    vb, _ = mask_values(m, bad, 16, b'small-bad')
    badp = prove(m, box, vb, nz=128, allow_invalid=True)
    return {'commit_z_matches_turn_1163_bytes': a[1] == b[1], 'unmasked_repeat_identical': a[1] == c[1],
            'masked_roots_differ': good[3] != other[3], 'masked_honest_accepted': True,
            'stock_vanishing_rejects_masked': rejects(lambda: verify(m, box, good[1], 256, 256, good[3])),
            'masked_nonbit_rejected': rejects(lambda: verify(m, box, badp[1], 256, 128, badp[3]))}


def z3_checks(rev_masked, n):
    out = {}
    k = z3.Int('k')
    s = z3.Solver()
    s.add(k >= 0, k <= 2, FIELD_BITS * k >= SEED_BITS + MARGIN)
    out['two_openings_pin_seed_with_margin'] = str(s.check())
    s = z3.Solver()
    s.add(k == 3, FIELD_BITS * k >= SEED_BITS + MARGIN)
    out['three_openings_pin_seed_with_margin'] = str(s.check())
    h, r, nn = z3.Ints('h r nn')
    s = z3.Solver()
    s.add(h == H_MASK, r == rev_masked, nn == n, r <= h, nn + 2 * h < 2 * nn)
    out['masked_budget_holds'] = str(s.check())
    s = z3.Solver()
    s.add(h == 0, r == rev_masked, r <= h)
    out['unmasked_hiding_condition_holds'] = str(s.check())
    return out


def main():
    log('SR1-F5: unmasked trace openings in R5; matched Z_H*R masking at rate 1/%d, g=%d' % (RATE, GRIND))
    with ProcessPoolExecutor(max_workers=5) as pool:
        jobs = {'u1': pool.submit(w_unmasked, 'u1', True), 'u2': pool.submit(w_unmasked, 'u2', False),
                'm1': pool.submit(w_masked, 'm1', b'R-1', True), 'm2': pool.submit(w_masked, 'm2', b'R-2', False),
                'small': pool.submit(w_small)}
        res = {key: job.result() for key, job in jobs.items()}
    u1, u2, m1, m2, small = (res[key] for key in ('u1', 'u2', 'm1', 'm2', 'small'))
    log('unmasked: %d B, prove %.0f ms, verify %.1f ms, %d layer-0 values' % (
        u1['wire_bytes'], u1['prove_thread_ms'], u1['verify_thread_ms_median'], u1['layer0_opened_values']))
    log('masked:   %d B, prove %.0f ms, verify %.1f ms, %d revealed field elements vs h=%d' % (
        m1['wire_bytes'], m1['prove_thread_ms'], m1['verify_thread_ms_median'], m1['revealed_field_elements'], H_MASK))
    require(u1['fixture_hmac'] == m1['fixture_hmac'], 'fixture mismatch')
    require(small['commit_z_matches_turn_1163_bytes'], 'commit_z diverges from the Turn 1163 commit')
    require(small['unmasked_repeat_identical'] and small['masked_roots_differ'], 'small determinism controls')
    require(all(r['linear_form_matches'] for r in u1['leak']), 'unmasked opening is not the public linear form')
    require(not any(r['linear_form_matches'] for r in m1['leak']), 'masked opening still equals the unmasked form')
    require(all(r['mask_identity'] for r in m1['leak']), 'masked opening differs from T + Z_H*R')
    require(u1['sha256'] == u2['sha256'], 'unmasked transcript not deterministic')
    require(m1['trace_root'] != m2['trace_root'] and m1['sha256'] != m2['sha256'], 'masked transcripts collide')
    require(m1['revealed_field_elements'] <= H_MASK, 'mask degree below revealed functionals')
    z = z3_checks(m1['revealed_field_elements'], u1['degree_bound'])
    expect = {'two_openings_pin_seed_with_margin': 'unsat', 'three_openings_pin_seed_with_margin': 'sat',
              'masked_budget_holds': 'sat', 'unmasked_hiding_condition_holds': 'unsat'}
    for key, want in expect.items():
        require(z[key] == want, 'z3 ' + key)
    delta = m1['wire_bytes'] - u1['wire_bytes']
    density = round(TRACE_BITS / (u1['layer0_opened_values'] * FIELD_BITS), 4)
    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R5 SR-1 Booleanity FRI: Red-Team SR1-F5 unmasked-trace leakage audit',
        'finding': 'Turn 1163/1174 prover commits the raw secret trace with no randomness; every opened layer-0 value is a public-coefficient linear form in the secret trace bits.',
        'sources': {'turn_1163_prover': sha(SRC_1163.read_bytes()), 'turn_1174_r5': sha(SRC_R5.read_bytes()),
                    'self': sha(Path(__file__).read_bytes())},
        'parameters': {'rate': RATE, 'grind_bits': GRIND, 'queries': u1['queries'], 'mask_degree_h': H_MASK},
        'unmasked_r5': u1,
        'unmasked_repeat_sha256': u2['sha256'],
        'reproduces_turn_1174_wire': u1['wire_bytes'] == T1174_WIRE,
        'masked_repair': m1,
        'masked_second_mask_sha256': m2['sha256'],
        'small_controls': small,
        'deltas': {'wire_bytes': delta, 'wire_ratio': round(m1['wire_bytes'] / u1['wire_bytes'], 4),
                   'prove_ratio': round(m1['prove_thread_ms'] / u1['prove_thread_ms'], 3),
                   'verify_ratio': round(m1['verify_thread_ms_median'] / u1['verify_thread_ms_median'], 3),
                   'masked_over_budget_bytes': m1['wire_bytes'] - BUDGET},
        'leakage': {'layer0_values_per_proof': u1['layer0_opened_values'],
                    'openings_needed_to_pin_512_bit_seed_with_128_bit_margin': 3,
                    'knapsack_density': density, 'lattice_dimension_estimate': TRACE_BITS + u1['layer0_opened_values'],
                    'lattice_attack_run': False},
        'z3': z,
        'z3_version': z3.get_version_string(),
        'scope': 'Booleanity component only, public fixture standing in for a secret seed. Masking hides opened T-prime values under the h >= revealed-functionals heuristic; quotient mixing is quadratic in R, so this is not a full ZK proof. A degree-corrected bound n+2h (instead of 2n) may be cheaper and is not measured. Timings are Python thread CPU on one host.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: SR1-F5 unmasked R5 proof opens %d linear trace values (16/16 identity checks); deterministic transcript; Z_H*R mask h=%d: %d -> %d B (%+d B), verify %.1f -> %.1f ms' % (
        u1['layer0_opened_values'], H_MASK, u1['wire_bytes'], m1['wire_bytes'], delta,
        u1['verify_thread_ms_median'], m1['verify_thread_ms_median']))


if __name__ == '__main__':
    main()
