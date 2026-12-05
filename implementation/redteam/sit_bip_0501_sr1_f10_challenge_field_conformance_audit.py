"""Red-Team SR1-F10: challenge-field conformance for SIT-BIP-0501 R7.4.

SR1-F9 (Turn 1225) established that the 1,088 B base-field R7.3 mask hides the
FRI linear view only if every fold challenge beta has a degree-4 minimal
polynomial over F_p, i.e. beta lies in E = F_p[w]/(w^4 - 11) but outside F_p and
F_p2 = span(1, w^2). F9 also recorded that 31-bit challenges are too small for
FRI soundness.

This audit checks three things:
  1. What field R7.4 (Turn 1221) actually draws its challenges from, by importing
     the module unchanged and calling its challenge functions.
  2. That w^4 - 11 is irreducible over BabyBear, so E is a field.
  3. A canonical sampler for quartic challenges that rejects proper-subfield
     values. Each accepted value must have exact base rank 4 for {1, b, b^2, b^3}.
     Constructed F_p and F_p2 values serve as controls and must show rank 1 and 2.

Scope: challenge-field conformance only. It does not estimate soundness and does
not replace F9's rank model. The SR1-F8 carrier weight is outside its scope.
"""
import hashlib
import importlib.util
import json
import math
import os
import sys

P = 2013265921
W = 11
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def emul(a, b):
    """Multiply in F_p[w]/(w^4 - W)."""
    r = [0] * 7
    for i in range(4):
        for j in range(4):
            r[i + j] = (r[i + j] + a[i] * b[j]) % P
    for k in range(6, 3, -1):
        r[k - 4] = (r[k - 4] + W * r[k]) % P
    return r[:4]


def rank_mod_p(rows):
    m = [list(r) for r in rows]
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


def base_rank(beta):
    powers = [[1, 0, 0, 0]]
    for _ in range(3):
        powers.append(emul(powers[-1], beta))
    return rank_mod_p(powers)


def in_proper_subfield(c):
    # F_p2 = span(1, w^2) inside E; F_p = span(1).
    return c[1] == 0 and c[3] == 0


def sample_quartic_challenge(state, label):
    """Proposed canonical rule: SHAKE-256 -> 4 coords mod p (rejection-free bias
    bound via 8-byte words), reject and re-draw if beta lies in F_p2."""
    counter = 0
    while True:
        d = hashlib.shake_256(b'SR1-F10-CHAL' + label + state + counter.to_bytes(4, 'little')).digest(32)
        c = [int.from_bytes(d[8 * i:8 * i + 8], 'little') % P for i in range(4)]
        counter += 1
        if not in_proper_subfield(c):
            return c, counter - 1


def audit_r74():
    out = dict(path=os.path.relpath(R74_PATH, ROOT), imported=False)
    try:
        spec = importlib.util.spec_from_file_location('sit_bip_0501_r7_4_virtual_quotient_wire', R74_PATH)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
    except Exception as exc:  # report, do not mask
        out['import_error'] = repr(exc)[:300]
        return out
    out['imported'] = True
    vals = []
    for i in range(64):
        st = hashlib.sha256(b'f10 state %d' % i).digest()
        root = hashlib.sha256(b'f10 root %d' % i).digest()
        _, coeffs, alpha = mod.batch_challenges(st, root)
        _, beta = mod.fold_challenge(st, root)
        vals.extend(list(coeffs) + [alpha, beta])
    out['samples'] = len(vals)
    out['all_scalar_ints_below_p'] = all(isinstance(v, int) and 0 <= v < P for v in vals)
    out['challenge_field'] = 'F_p (base, 31-bit)' if out['all_scalar_ints_below_p'] else 'non-scalar'
    out['base_rank_of_fold_challenge'] = 1 if out['all_scalar_ints_below_p'] else None
    out['meets_f9_condition'] = not out['all_scalar_ints_below_p']
    return out


def main():
    # 2. Irreducibility of w^4 - W: p = 1 mod 4, so irreducible iff W is a non-square.
    check(P % 4 == 1, 'p mod 4')
    w_is_nonsquare = pow(W, (P - 1) // 2, P) == P - 1
    check(w_is_nonsquare, 'w^4 - 11 reducible: E is not a field')
    w = [0, 1, 0, 0]
    w4 = emul(emul(w, w), emul(w, w))
    check(w4 == [W, 0, 0, 0], 'w^4 = W identity')

    # 3. Controls: constructed subfield elements must have base rank 1 and 2.
    ctrl_fp = base_rank([123456789, 0, 0, 0])
    ctrl_fp2 = base_rank([987654321, 0, 55555, 0])
    check(ctrl_fp == 1, 'F_p control rank')
    check(ctrl_fp2 == 2, 'F_p2 control rank')
    check(in_proper_subfield([5, 0, 7, 0]) and not in_proper_subfield([5, 1, 0, 0]), 'subfield predicate')

    # 3. Sampler: every accepted challenge must have base rank 4.
    n, rejections, ranks = 2000, 0, set()
    for i in range(n):
        c, rej = sample_quartic_challenge(hashlib.sha256(b'st%d' % i).digest(), b'fold')
        rejections += rej
        ranks.add(base_rank(c))
    check(ranks == {4}, 'sampler emitted a non-generic challenge: %r' % ranks)

    # Forced-rejection control: a sampler without the filter, fed subfield coords, must be caught.
    forced = [7, 0, 9, 0]
    check(in_proper_subfield(forced) and base_rank(forced) == 2, 'forced subfield control')

    # 1. R7.4 as written.
    r74 = audit_r74()

    sub_log2 = 2 * math.log2(P) - 4 * math.log2(P)
    bias_log2 = math.log2(P) - 64  # 8-byte word reduced mod p: statistical distance <= p/2^64
    result = dict(
        target='SIT-BIP-0501 R7.4 (Turn 1221) under SR1-F9 (Turn 1225)',
        field=dict(p=P, W=W, w4_minus_W_irreducible=True, extension_bits=round(4 * math.log2(P), 3)),
        controls=dict(fp_rank=ctrl_fp, fp2_rank=ctrl_fp2, forced_subfield_rank=2),
        sampler=dict(rule='SHAKE-256 -> 4 x 8-byte words mod p; reject iff c1 = c3 = 0',
                     samples=n, ranks_observed=sorted(ranks), rejections=rejections,
                     subfield_hit_log2_per_draw=round(sub_log2, 3),
                     per_coord_bias_log2=round(bias_log2, 3)),
        r7_4=r74,
        finding=('R7.4 draws batching and fold challenges from F_p; F9 requires quartic, non-subfield '
                 'fold challenges for the 1,088 B base mask and extension challenges for soundness.'
                 if r74.get('all_scalar_ints_below_p') else 'R7.4 challenge field not base-scalar; re-inspect'),
        blockers_remaining=['R7.4 must adopt quartic challenges with the subfield-rejection rule',
                            'SR1-F8: complete seed proof ~5.53M WU > 4M WU block'],
        scope='Challenge-field conformance and sampler correctness only; no soundness estimate.')
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: E is a field; sampler emits only base-rank-4 challenges (%d/%d); subfield controls rank 1/2; R7.4 field = %s'
          % (n, n, r74.get('challenge_field', 'import failed')))


if __name__ == '__main__':
    main()
