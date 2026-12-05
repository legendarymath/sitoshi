# Red-Team SR1-F11: mask-cancellation grinding forgery against SIT-BIP-0501 R7.4.
#
# R7.4 (Turn 1221) runs FRI on F = a0*M + a1*x^sT*T' + a2*x^sQ*Q, where Q is
# computed by the verifier from T' and M is committed next to T'. The verifier
# never tests M on its own. A cheating prover with a non-Boolean trace T' picks
# a ratio r before committing and sets M = L - r*x^sQ*Q with deg L < D. Then
# F = a0*L + a1*x^sT*T' + (a2 - r*a0)*x^sQ*Q is a low-degree word whenever
# a2 = r*a0. With challenges in F_p that event has probability 1/p per
# Fiat-Shamir attempt, and the prover retries by editing one M value and
# recomputing one Merkle path.
#
# The audit imports R7.4 unchanged and checks:
#   1. With the real challenge function the forged proof is rejected.
#   2. With a2 replaced by r*a0 (the grinding success event, same commitment),
#      R7.4's own prover passes its honest low-degree check and R7.4's verify
#      accepts a trace containing the value 2. Controls: ratio r+1 and the plain
#      mask L are rejected under the same substitution.
#   3. A real grind with the unmodified challenge function over one-leaf edits
#      hits a 12-bit partial event near rate 2^-12; the measured per-try cost
#      gives the full ~2^30.9-try cost for the production Merkle depth.
#   4. First-order batching and fold error terms for extension degrees 1, 2, 4
#      and 8 against the council's 2^-224 (112-bit Grover) convention from
#      SR1-F8, irreducibility of w^8 - 11 over BabyBear, and the R7.3 mask-rank
#      condition in the octic field (base mask insufficient, F_p^4 mask covers E).
# Scope: Booleanity component only; first-order batching and fold terms. The
# FRI query term, Merkle salting, the HMAC relation and carrier weight (SR1-F8)
# are out of scope. The octic mask-leak claim is a structural rank prediction,
# not a rerun of the SR1-F9 rank model.
import hashlib
import importlib.util
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
W = 11


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_r74():
    spec = importlib.util.spec_from_file_location('sit_bip_0501_r7_4_virtual_quotient_wire', R74_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


R = load_r74()
B = R.B
P = R.P


def rejected(call):
    try:
        call()
    except ValueError as exc:
        return str(exc)
    return None


def with_a2(orig, fn):
    def patched(state, root):
        st, coeffs, alpha = orig(state, root)
        return st, [coeffs[0], coeffs[1], fn(coeffs[0])], alpha
    return patched


def forgery(n, masks, paths):
    sizes, length, bound, sh, count_q = R.plan(n, masks)
    good = R.trace_column(n, masks)
    bad = R.trace_column(n, masks, bad_row=5)
    quotient = R.quotient_column(bad, n)
    qpoly = B.coefficients(quotient, R.GEN)
    check(any(qpoly[count_q:]), 'bad trace gives a low-degree quotient')
    plain = R.mask_column(n, bound)
    qs = R.shifted(quotient, sh['q'])
    r = int.from_bytes(hashlib.sha256(b'SR1-F11 target ratio').digest(), 'little') % P
    check(r != 0, 'ratio is zero')
    forged = [(l - r * v) % P for l, v in zip(plain, qs)]
    orig = R.batch_challenges
    out = dict(trace_rows=n, mask_coefficients=masks, query_paths=paths, bad_row=5, bad_value=2,
               ratio_r=r, degree_bound_D=bound, shifts=sh)
    try:
        hw, hroot, _, _ = R.build(n, masks, paths, good, plain)
        R.verify(hw, n, masks, paths, hroot)
        out['honest_accepts'] = True
        fw, froot, _, _ = R.build(n, masks, paths, bad, forged, truncate=True)
        out['real_challenge_rejection'] = rejected(lambda: R.verify(fw, n, masks, paths, froot))
        check(out['real_challenge_rejection'] is not None, 'forged proof accepted without grinding')
        R.batch_challenges = with_a2(orig, lambda a0: r * a0 % P)
        lw, lroot, _, _ = R.build(n, masks, paths, bad, forged)
        check(lroot == froot, 'commitment depends on the challenge')
        R.verify(lw, n, masks, paths, lroot)
        out['grind_event_accepts'] = True
        out['grind_event_prover_low_degree_check'] = 'passed'
        out['same_commitment_as_rejected_run'] = True
        out['forged_wire_bytes'] = len(lw)
        out['forged_wire_sha256'] = hashlib.sha256(lw).hexdigest()
        nw, nroot, _, _ = R.build(n, masks, paths, bad, plain, truncate=True)
        out['grind_event_plain_mask_rejection'] = rejected(lambda: R.verify(nw, n, masks, paths, nroot))
        check(out['grind_event_plain_mask_rejection'] is not None, 'plain mask accepted')
        R.batch_challenges = with_a2(orig, lambda a0: (r + 1) * a0 % P)
        ww, wroot, _, _ = R.build(n, masks, paths, bad, forged, truncate=True)
        out['wrong_ratio_rejection'] = rejected(lambda: R.verify(ww, n, masks, paths, wroot))
        check(out['wrong_ratio_rejection'] is not None, 'wrong ratio accepted')
    finally:
        R.batch_challenges = orig
    check(R.batch_challenges is orig, 'challenge function not restored')
    return out, bad, forged, froot, r


def grind(n, masks, paths, bad, forged, froot, r, k_bits=12, hits_wanted=8, max_tries=1 << 19):
    sizes = R.plan(n, masks)[0]
    q = sizes[0] // 4
    levels = R.column_tree([bad, forged], b'V0')
    check(levels[-1][0] == froot, 'tree root mismatch')
    j0 = q - 1
    t_orb = B.orbit(bad, j0, q)
    m_orb = list(B.orbit(forged, j0, q))
    base = m_orb[0]

    def root_for(mv):
        node = R.h(b'V0' + R.words(t_orb + mv))
        idx = j0
        for level in levels[:-1]:
            sib = level[idx ^ 1]
            node = R.h(b'N' + (node + sib if idx % 2 == 0 else sib + node))
            idx //= 2
        return node

    check(root_for(m_orb) == froot, 'path recompute mismatch')
    state0 = R.h(R.header(n, masks, paths) + R.CONTEXT)
    mask_bits = (1 << k_bits) - 1
    hits = []
    tries = 0
    begin = time.perf_counter()
    while len(hits) < hits_wanted and tries < max_tries:
        tries += 1
        m_orb[0] = (base + tries) % P
        _, c, _ = R.batch_challenges(state0, root_for(m_orb))
        if ((c[2] - r * c[0]) % P) & mask_bits == 0:
            hits.append(tries)
    elapsed = time.perf_counter() - begin
    check(len(hits) == hits_wanted, 'partial grind did not reach target hits')
    per_hit = tries / hits_wanted
    check(2 ** k_bits / 4 <= per_hit <= 2 ** k_bits * 4, 'partial-event rate far from 2^-k: %r' % per_hit)
    return dict(k_bits=k_bits, hits=hits_wanted, tries=tries, tries_per_hit=per_hit,
                expected_tries_per_hit=2 ** k_bits, us_per_try=round(elapsed / tries * 1e6, 3),
                merkle_depth=len(levels) - 1, edited_orbit=j0, orbits=q,
                challenge_function='R7.4 batch_challenges, unmodified')


def emul(a, b, k):
    r = [0] * (2 * k - 1)
    for i in range(k):
        if a[i]:
            for j in range(k):
                r[i + j] = (r[i + j] + a[i] * b[j]) % P
    for t in range(2 * k - 2, k - 1, -1):
        r[t - k] = (r[t - k] + W * r[t]) % P
    return r[:k]


def rank_mod_p(rows):
    m = [list(x) for x in rows]
    rank, cols = 0, len(m[0])
    for c in range(cols):
        piv = next((i for i in range(rank, len(m)) if m[i][c] % P), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], -1, P)
        m[rank] = [v * inv % P for v in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][c]:
                f = m[i][c]
                m[i] = [(vi - f * vr) % P for vi, vr in zip(m[i], m[rank])]
        rank += 1
    return rank


def octic_checks(samples=200):
    check(P % 8 == 1, 'p mod 8')
    check(pow(W, (P - 1) // 2, P) == P - 1, '11 is a square mod p')
    c4 = pow(W, (P ** 4 - 1) // 8, P)
    c8 = pow(W, (P ** 8 - 1) // 8, P)
    check(c4 != 1, 'w^8 - 11 has a factor of degree dividing 4')
    check(c8 == 1, 'x^(p^8) != x mod w^8 - 11')
    one = [1] + [0] * 7
    w = [0, 1] + [0] * 6
    wp = [one]
    for _ in range(8):
        wp.append(emul(wp[-1], w, 8))
    check(wp[8] == [W] + [0] * 7, 'w^8 = 11 identity')
    base_ranks, sub_ranks = set(), set()
    for i in range(samples):
        d = hashlib.shake_256(b'SR1-F11-OCTIC' + i.to_bytes(4, 'little')).digest(64)
        beta = [int.from_bytes(d[8 * j:8 * j + 8], 'little') % P for j in range(8)]
        check(any(beta[1::2]), 'sample landed in F_p^4')
        pw = [one]
        for _ in range(3):
            pw.append(emul(pw[-1], beta, 8))
        base_ranks.add(rank_mod_p(pw))
        sub_ranks.add(rank_mod_p([emul(wp[2 * s], x, 8) for s in range(4) for x in pw]))
    check(base_ranks == {4}, 'base rank of radix-4 powers: %r' % base_ranks)
    check(sub_ranks == {8}, 'F_p^4-span rank: %r' % sub_ranks)
    ctrl = [123, 0, 456, 0, 789, 0, 1011, 0]
    pw = [one]
    for _ in range(3):
        pw.append(emul(pw[-1], ctrl, 8))
    ctrl_rank = rank_mod_p([emul(wp[2 * s], x, 8) for s in range(4) for x in pw])
    check(ctrl_rank == 4, 'F_p^4 control rank')
    return dict(modulus='w^8 - 11', irreducible=True, x_p4_coeff_ne_1=True, samples=samples,
                base_rank_radix4_powers=sorted(base_ranks), fp4_span_rank=sorted(sub_ranks),
                fp4_beta_control_rank=ctrl_rank,
                sampler_rule='SHAKE-256 -> 8 x 8-byte words mod p; reject iff c1 = c3 = c5 = c7 = 0',
                subfield_hit_log2_per_draw=round(-4 * math.log2(P), 3),
                mask_conclusion='base-coefficient mask spans 4 of 8 dims after one fold (insufficient); F_p^4-coefficient mask spans all 8 when beta is outside F_p^4')


def main():
    import z3
    n, masks, paths = 1024, 64, 16
    forge, bad, forged, froot, r = forgery(n, masks, paths)
    g = grind(n, masks, paths, bad, forged, froot, r)
    prod_sizes = R.plan(32768, 2048)[0]
    layers = len(prod_sizes)
    d0 = prod_sizes[0]
    prod_q = d0 // 4
    prod_depth = prod_q.bit_length() - 1
    hashes_small = g['merkle_depth'] + 6
    hashes_prod = prod_depth + 6
    us_prod = g['us_per_try'] * hashes_prod / hashes_small
    detect = 68 / prod_q
    core_hours = P * us_prod / (1 - detect) / 3.6e9
    log2p = math.log2(P)
    table = {}
    for k in (1, 2, 4, 8):
        bits = k * log2p
        eps = math.log2(1 + layers * d0) - bits
        table[str(k)] = dict(field_bits=round(bits, 3), batch_grind_classical_log2_tries=round(bits, 3),
                             batch_grind_grover_log2_iters=round(bits / 2 + math.log2(math.pi / 4), 3),
                             first_order_error_log2=round(eps, 3), meets_2_minus_224=eps <= -224)
    check(not table['1']['meets_2_minus_224'] and not table['4']['meets_2_minus_224'], 'quartic unexpectedly meets 2^-224')
    check(table['8']['meets_2_minus_224'], 'octic misses 2^-224')
    need = (1 + layers * d0) * 2 ** 224
    z3res = {}
    for d in range(1, 9):
        s = z3.Solver()
        e = z3.Int('E')
        s.add(e == z3.IntVal(P ** d), e >= z3.IntVal(need))
        z3res[str(d)] = str(s.check())
    min_deg = min(int(d) for d, v in z3res.items() if v == 'sat')
    check(min_deg == 8, 'minimum extension degree %d' % min_deg)
    octic = octic_checks()
    wire = dict(f9_fri_e_values_upper=1492, quartic_e_bytes=16, octic_e_bytes=32,
                octic_minus_quartic_bytes=1492 * 16, layer0_points=272, base_mask_bytes=272 * 4,
                fp4_mask_bytes=272 * 16, note='computed from SR1-F9 production counts; not a measured proof')
    result = dict(
        target='SIT-BIP-0501 R7.4 (Turn 1221); corrects SR1-F10 (Turn 1227)',
        attack='mask cancellation: M = L - r*x^sQ*Q; accepted iff a2 = r*a0',
        forgery=forge, partial_grind=g,
        full_grind_estimate=dict(expected_tries_log2=round(log2p, 3), production_merkle_depth=prod_depth,
                                 hashes_per_try_small=hashes_small, hashes_per_try_production=hashes_prod,
                                 python_us_per_try_production=round(us_prod, 3),
                                 knob_orbit_query_hit_prob=round(detect, 6),
                                 python_single_core_hours=round(core_hours, 2),
                                 grover_iters_log2_base_field=table['1']['batch_grind_grover_log2_iters']),
        extension_table=dict(production_layers=layers, production_lde_size=d0, rows=table,
                             z3_meets_2_minus_224_by_degree=z3res, minimum_degree=min_deg),
        octic=octic, wire_estimate=wire,
        blockers_remaining=[
            'R7.4 must draw batching and fold challenges from F_p^8 = F_p[w]/(w^8 - 11), rejecting F_p^4 values; quartic first-order error ~2^-103',
            'R7.3 mask must take F_p^4 coefficients (4,352 B) under octic folds; the 1,088 B base mask fails the rank condition',
            'SR1-F8: complete seed proof ~5.53M WU > 4M WU block'],
        scope='Booleanity component; first-order batching and fold error terms only. FRI query term, Merkle salting, HMAC relation and carrier weight excluded. Octic mask leak is a structural rank prediction.')
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: forged non-Boolean trace rejected with real challenges (%s), accepted by unmodified R7.4 verify when a2 = r*a0; controls rejected (%s / %s); partial grind %d tries/hit vs %d; full grind ~2^%.1f tries ~%.1f Python core-hours; min extension degree for 2^-224 = %d'
          % (forge['real_challenge_rejection'], forge['wrong_ratio_rejection'], forge['grind_event_plain_mask_rejection'],
             g['tries_per_hit'], g['expected_tries_per_hit'], log2p, core_hours, min_deg))


if __name__ == '__main__':
    main()
