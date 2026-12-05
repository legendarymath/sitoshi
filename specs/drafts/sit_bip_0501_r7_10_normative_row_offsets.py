#!/usr/bin/env python3
'''SIT-BIP-0501 R7.10: normative AIR row-offset set for SR-1 trace openings.

Answers Red-Team SR1-F16 (Turn 1275). R7.9c counted only the 4 points of one
radix-4 layer-0 coset per query (h >= 4q = 484). An AIR with row transitions also
opens T' at g^s x for every row offset s it reads. With blowup 16, each such
point lies in a distinct layer-0 coset. These are raw trace openings, so the
E-valued FRI mask of R7.9a does not hide them.

R7.10a (normative) The SR-1 AIR descriptor declares S = {0, 1}. Every transition
       constraint reads T' only at x and g*x. The HMAC-SHA512 message schedule is
       carried in-row as a 16-word shift window: window_{t+1}[i] = window_t[i+1]
       for i < 15 and window_{t+1}[15] = s1(window_t[14]) + window_t[9] +
       s0(window_t[1]) + window_t[0]. W[t-2], W[t-7], W[t-15] and W[t-16] are
       therefore columns of row t, not reads of earlier rows. A verifier rejects
       any descriptor or constraint that references an offset outside S. S is
       bound into the Fiat-Shamir transcript through the descriptor hash.
R7.10b (normative) Trace-mask gate: h >= |S| * (4q + k), where k is the number
       of out-of-domain opening points per row offset. k = 0 in the R7.4
       fixed-site profile; a DEEP variant sets k = 1. At q = 121 this gives
       h >= 968 (k=0) or 970 (k=1). The carried h stays 8,192, the R7.8
       capacity at D = 49,152.
R7.10c (normative) Trace Merkle leaves are layer-0 radix-4 cosets in natural
       index order. Offset s moves the leaf index by 16*s, so the g*x path
       shares its upper levels with the x path.
R7.10d Queries, the FRI mask M and the quotient Q are unchanged. Q and M are
       opened only at the query coset. The R7.8/R7.9 soundness certificate is
       unaffected because the query set does not change.

Rejected alternative: the round-per-row schedule S = {0,1,2,7,15,16} (F16 worst
case 2,904 points) opens 5 shifted trace cosets per query instead of 1.

Checks: (1) exact BabyBear ranks on a scaled instance (F16's model) at S={0,1},
with and without an out-of-domain point. (2) Exact |X_S| and Merkle multiproof
hash counts on F16's four production fixtures, natural vs bit-reversed leaf order.
(3) Z3 capacity facts. (4) Conformance controls, including F16's layouts and
R7.9's 484 control.
Scope: raw trace-oracle openings and Merkle path counts. Trace width, the cost of
the in-row window columns and complete proof bytes are not measured.
'''
import hashlib
import json
import sys
import time

import z3

P = 2013265921
GEN = 31
ARITY = 4
N, BLOW, Q, HMAX, D = 32768, 16, 121, 8192, 49152
N0 = N * BLOW
COS = N0 // ARITY
DEPTH = 17
NORMATIVE_S = (0, 1)
DIGEST = 32
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def rank_mod(rows):
    A = [[v % P for v in r] for r in rows]
    if not A:
        return 0
    nr, nc = len(A), len(A[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(r + 1, nr):
            f = A[i][c]
            if f:
                A[i] = [(a - f * b) % P for a, b in zip(A[i], A[r])]
        r += 1
        if r == nr:
            break
    return r


def opened(q_pos, shifts, n0, row_step):
    cos = n0 // ARITY
    pts = set()
    for j in q_pos:
        for s in shifts:
            b = (j + s * row_step) % cos
            for k in range(ARITY):
                pts.add(b + k * cos)
    return pts


def req_masks(nS, q, k):
    return nS * (ARITY * q + k)


# ---- (1) scaled exact rank ----
def toy_case(label, n, h, blow, q_pos, shifts, n_ood, want):
    n0 = n * blow
    w = pow(GEN, (P - 1) // n0, P)
    need(pow(w, n0, P) == 1 and pow(w, n0 // 2, P) != 1, 'toy root order')
    g = pow(w, blow, P)
    need(pow(g, n, P) == 1 and pow(g, n // 2, P) != 1, 'trace generator order')
    xs = [GEN * pow(w, i, P) % P for i in sorted(opened(q_pos, shifts, n0, blow))]
    ctr = 0
    ood = []
    while len(ood) < n_ood:
        z = int.from_bytes(hashlib.sha256(b'SR1 R7.10 ood' + ctr.to_bytes(4, 'little')).digest()[:8], 'little') % P
        ctr += 1
        zr = z * pow(GEN, P - 2, P) % P
        if z and pow(z, n, P) != 1 and pow(zr, n0, P) != 1:
            ood.append(z)
    for z in ood:
        for s in shifts:
            xs.append(z * pow(g, s, P) % P)
    need(len(set(xs)) == len(xs), '%s: duplicate opened points' % label)
    rows = []
    for x in xs:
        zx = (pow(x, n, P) - 1) % P
        need(zx != 0, '%s: Z vanishes at opened point' % label)
        pw = [pow(x, e, P) for e in range(max(n, h))]
        rows.append(pw[:n] + [zx * pw[e] % P for e in range(h)])
    full = rank_mod(rows)
    rm = rank_mod([r[n:] for r in rows])
    leak = full - rm
    X = len(xs)
    expect = min(X, n + h) - min(X, h)
    need(leak == expect, '%s: leak %d != formula %d' % (label, leak, expect))
    need(leak == want, '%s: leak %d != expected %d' % (label, leak, want))
    need(X <= req_masks(len(shifts), len(q_pos), n_ood), '%s: X above R7.10b bound' % label)
    return dict(n=n, h=h, queries=list(q_pos), shifts=list(shifts), ood=n_ood, opened=X,
                r710b_bound=req_masks(len(shifts), len(q_pos), n_ood), leak=leak)


def toy():
    cases = [
        ('S0_h8_r79_baseline', 16, 8, 16, [5, 37], [0], 0, 0),
        ('S01_h8_r79_mask', 16, 8, 16, [5, 37], [0, 1], 0, 8),
        ('S01_h16_r710b', 16, 16, 16, [5, 37], [0, 1], 0, 0),
        ('S01_h15_one_short', 16, 15, 16, [5, 37], [0, 1], 0, 1),
        ('S01_ood1_h18_r710b', 16, 18, 16, [5, 37], [0, 1], 1, 0),
        ('S01_ood1_h16_k_ignored', 16, 16, 16, [5, 37], [0, 1], 1, 2),
    ]
    return {c[0]: toy_case(*c) for c in cases}


# ---- (2) production geometry ----
def bitrev(b):
    return int(format(b, '0%db' % DEPTH)[::-1], 2)


def multiproof_hashes(leaves):
    known = set(leaves)
    total = 0
    for _ in range(DEPTH):
        total += len({i ^ 1 for i in known} - known)
        known = {i >> 1 for i in known}
    need(len(known) == 1, 'multiproof root')
    return total


def cosets(pos, shifts):
    return {(j + s * BLOW) % COS for j in pos for s in shifts}


def production():
    need(all((BLOW * s) % COS != 0 for s in range(1, 8192)), 'shifted point re-enters own coset')
    out = {}
    deltas_nat, deltas_rev = [], []
    for seed in range(1, 5):
        pos = [int.from_bytes(hashlib.sha256(b'SR1-F16 fixture' + seed.to_bytes(4, 'little') + i.to_bytes(4, 'little')).digest()[:8], 'little') % COS for i in range(Q)]
        X0 = len(opened(pos, [0], N0, BLOW))
        X01 = len(opened(pos, list(NORMATIVE_S), N0, BLOW))
        need(X01 <= req_masks(2, Q, 0) <= HMAX, 'seed%d: X_S above 968' % seed)
        need(X01 > X0, 'seed%d: shifted openings absent' % seed)
        c0, c01 = cosets(pos, [0]), cosets(pos, list(NORMATIVE_S))
        row = dict(opened_S0=X0, opened_S01=X01, leak_at_h8192=min(X01, N + HMAX) - min(X01, HMAX),
                   leak_at_h968=min(X01, N + 968) - min(X01, 968),
                   leak_at_h484=min(X01, N + 484) - min(X01, 484),
                   extra_trace_cosets=len(c01) - len(c0))
        need(row['leak_at_h968'] == 0 and row['leak_at_h8192'] == 0, 'seed%d: leaks under R7.10b' % seed)
        need(row['leak_at_h484'] > 0, 'seed%d: R7.9 h=484 shows no leak' % seed)
        for order, f in (('natural', lambda b: b), ('bitrev', bitrev)):
            h0 = multiproof_hashes({f(b) for b in c0})
            h01 = multiproof_hashes({f(b) for b in c01})
            row['merkle_%s' % order] = dict(hashes_S0=h0, hashes_S01=h01, delta_hashes=h01 - h0,
                                            delta_path_bytes=DIGEST * (h01 - h0))
        deltas_nat.append(row['merkle_natural']['delta_hashes'])
        deltas_rev.append(row['merkle_bitrev']['delta_hashes'])
        row['extra_value_bytes_per_trace_column'] = ARITY * 4 * row['extra_trace_cosets']
        out['seed%d' % seed] = row
    need(max(deltas_nat) < min(deltas_rev), 'natural order not cheaper than bit-reversed')
    return dict(fixtures=out, max_delta_hashes_natural=max(deltas_nat), min_delta_hashes_bitrev=min(deltas_rev))


# ---- (3) Z3 ----
def z3_facts():
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        out[label] = str(r)

    h, nS, k = z3.Ints('h nS k')
    zc('h8192_fits_D49152', z3.sat, h == HMAX, N + 2 * h - 1 <= D)
    zc('S2_k0_hidden_by_8192', z3.sat, h == HMAX, nS == 2, k == 0, h >= nS * (4 * Q + k))
    zc('S2_k1_hidden_by_8192', z3.sat, h == HMAX, nS == 2, k == 1, h >= nS * (4 * Q + k))
    zc('S2_k0_min_is_968', z3.unsat, nS == 2, k == 0, h >= nS * (4 * Q + k), h < 968)
    zc('S2_hidden_by_r79_484', z3.unsat, h == 484, nS == 2, k == 0, h >= nS * (4 * Q + k))
    zc('S16_k0_fits_8192', z3.sat, h == HMAX, nS == 16, k == 0, h >= nS * (4 * Q + k))
    zc('S17_k0_fits_8192', z3.unsat, h == HMAX, nS == 17, k == 0, h >= nS * (4 * Q + k))
    return out


# ---- (4) conformance ----
REF = dict(offsets=list(NORMATIVE_S), ood_points=0, trace_masks=HMAX, queries=Q, mask_field='E',
           degree_bound=D, blowup=BLOW, field_degree=10, grind_bits=20, leaf_order='natural')


def conforms(d):
    if set(d['offsets']) - set(NORMATIVE_S) or 0 not in d['offsets']:
        return 'offset'
    if d['leaf_order'] != 'natural':
        return 'leaf_order'
    if d['mask_field'] != 'E':
        return 'mask_field'
    if (d['queries'], d['degree_bound'], d['blowup'], d['field_degree'], d['grind_bits']) != (Q, D, BLOW, 10, 20):
        return 'profile'
    if d['trace_masks'] > HMAX:
        return 'geometry'
    if d['trace_masks'] < req_masks(len(set(d['offsets'])), d['queries'], d['ood_points']):
        return 'mask'
    return 'ok'


def descriptor_hash(d):
    canon = json.dumps(d, sort_keys=True, separators=(',', ':')).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.10/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def controls():
    res = {}
    need(conforms(REF) == 'ok', 'reference descriptor fails')
    for label, change, want in (
            ('f16_contiguous_17', dict(offsets=list(range(17))), 'offset'),
            ('sha512_round_per_row_6', dict(offsets=[0, 1, 2, 7, 15, 16]), 'offset'),
            ('offset_2_undeclared', dict(offsets=[0, 2]), 'offset'),
            ('r79_trace_masks_484', dict(trace_masks=484), 'mask'),
            ('trace_masks_967', dict(trace_masks=967), 'mask'),
            ('trace_masks_968', dict(trace_masks=968), 'ok'),
            ('deep_k1_968', dict(trace_masks=968, ood_points=1), 'mask'),
            ('deep_k1_970', dict(trace_masks=970, ood_points=1), 'ok'),
            ('trace_masks_8193', dict(trace_masks=8193), 'geometry'),
            ('mask_field_base', dict(mask_field='base'), 'mask_field'),
            ('leaf_order_bitrev', dict(leaf_order='bitrev'), 'leaf_order')):
        d = dict(REF)
        d.update(change)
        got = conforms(d)
        res[label] = got
        need(got == want, 'control %s: %s (want %s)' % (label, got, want))
    return res


def main():
    t0 = time.time()
    out = dict(spec='SIT-BIP-0501 R7.10 normative AIR row-offset set',
               target='Red-Team SR1-F16 (Turn 1275); replaces R7.9c bound 4q',
               rule=dict(S=list(NORMATIVE_S), mask_gate='h >= |S|*(4q+k)', h_min_k0=req_masks(2, Q, 0),
                         h_min_k1=req_masks(2, Q, 1), h_carried=HMAX, leaf_order='natural',
                         schedule='16-word in-row shift window'),
               reference_descriptor=REF, descriptor_sha256=descriptor_hash(REF),
               toy=toy(), production=production(), z3=z3_facts(), conformance_controls=controls(),
               z3_version=z3.get_version_string(),
               scope=('Raw trace openings and Merkle path counts at production geometry; exact ranks on a '
                      'scaled instance. Trace width, the cost of the in-row window columns and full proof bytes '
                      'are not measured.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    pr = out['production']
    print('PASS: S={0,1} normative; h>=|S|(4q+k)=968/970 <= 8192 carried; toy leaks match formula (0 at bound, >0 '
          'below); 4 F16 fixtures leak 0 at h=968, >0 at R7.9 h=484; Merkle delta natural max %d vs bitrev min %d '
          'hashes; %d controls ok (F16 17-offset and 6-offset rejected)'
          % (pr['max_delta_hashes_natural'], pr['min_delta_hashes_bitrev'], len(out['conformance_controls'])))


if __name__ == '__main__':
    main()
