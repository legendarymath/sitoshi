#!/usr/bin/env python3
# Red-Team audit: commit-reveal priority rules vs squatting, racing and censorship.
# Model: owner commits at c_h, broadcasts the opening (revealing pk) at t_r,
# opening confirms at o_h. A quantum thief can derive the key once pk is seen.
# A classical griefer holds no key and posts junk commitments that never open.
# Rules audited:
#   R1 first confirmed opening wins; commitment must be d blocks deep.
#   R2 earliest unexpired commitment wins; tag = outpoint (publicly computable).
#   R3 earliest unexpired commitment wins; tag = H(pk || outpoint) (secret until reveal).
# Deadline D = 2016 blocks after the commitment (C+2016).
import hashlib
import json
import sys

import z3

D = 2016
BLOCKS_PER_YEAR = 52560
EPS = 1e-6
# One batched OP_RETURN output carrying a 32-byte tag:
# 8 value + 1 script length + (OP_RETURN, push32, 32 bytes).
COMMIT_OUTPUT_VB = 8 + 1 + 1 + 1 + 32
FEERATES = [1, 10, 50]
CENSOR_SHARES = [0.1, 0.2, 0.3, 0.4, 0.5]
WINDOWS = [1, 6, 36, 144, 1008, 2016]

c_h, t_r, o_h = z3.Ints('c_h t_r o_h')
c_t, o_t, c_g, d = z3.Ints('c_t o_t c_g d')
ALL = [c_h, t_r, o_h, c_t, o_t, c_g, d]


def base():
    out = [v >= 0 for v in ALL]
    out += [c_h < t_r, t_r <= o_h, d >= 1]
    return out


def r3_valid():
    # Thief opening valid only if its commitment is the earliest unexpired one
    # carrying the same tag. The owner's commitment expires after c_h + D.
    return z3.And(c_t + d <= o_t, z3.Or(c_t < c_h, o_t > c_h + D))


def r1_valid():
    return c_t + d <= o_t


def check(name, constraints, expect):
    s = z3.Solver()
    s.add(*constraints)
    r = str(s.check())
    model = None
    if r == 'sat':
        m = s.model()
        model = {str(v): m.eval(v, model_completion=True).as_long() for v in ALL}
    assert r == expect, (name, r, expect, model)
    return {'name': name, 'result': r, 'expected': expect, 'witness': model}


def z3_queries():
    hashed = [c_t > t_r]  # thief learns pk only from the owner's broadcast
    q = []
    q.append(check('R3_hashed_owner_confirms_by_deadline_theft',
                   base() + hashed + [o_h <= c_h + D, r3_valid(), o_t < o_h], 'unsat'))
    q.append(check('R3_hashed_theft_before_owner_deadline',
                   base() + hashed + [r3_valid(), o_t <= c_h + D], 'unsat'))
    q.append(check('R3_hashed_owner_censored_past_deadline_theft',
                   base() + hashed + [o_h > c_h + D, r3_valid()], 'sat'))
    q.append(check('R3_exposed_key_theft',
                   base() + [o_h <= c_h + D, r3_valid(), o_t < o_h], 'sat'))
    q.append(check('R1_hashed_owner_confirms_within_d',
                   base() + hashed + [o_h - t_r <= d, r1_valid(), o_t < o_h], 'unsat'))
    q.append(check('R1_hashed_owner_confirms_at_d_plus_2',
                   base() + hashed + [o_h == t_r + d + 2, r1_valid(), o_t < o_h], 'sat'))
    # Griefer junk commitment at c_g < c_h never opens. Under a fixed deadline
    # the owner's usable window is (c_g + D, c_h + D], i.e. c_h - c_g blocks.
    q.append(check('R2_visible_tag_griefer_window_1_block',
                   base() + [c_g < c_h, c_h - c_g == 1], 'sat'))
    q.append(check('R3_hashed_griefer_precedes_owner',
                   base() + [c_g > t_r, c_g < c_h], 'unsat'))
    q.append(check('R3_exposed_griefer_window_1_block',
                   base() + [c_g < c_h, c_h - c_g == 1], 'sat'))
    return q


def min_blocks(q, eps=EPS):
    n = 0
    p = 1.0
    while p > eps * (1 + 1e-9):
        n += 1
        p *= q
    return n


def numerics():
    margin = {}
    for q in CENSOR_SHARES:
        m = min_blocks(q)
        margin[str(q)] = {
            'r3_reveal_margin_blocks_before_deadline': m,
            'r1_maturity_d_min_instant_recovery': m,
            'miss_probability_at_m': q ** m,
        }
    shrink = []
    for w in WINDOWS:
        commits = -(-BLOCKS_PER_YEAR // w)
        shrink.append({
            'owner_window_blocks': w,
            'griefer_commitments_per_victim_year': commits,
            'griefer_vbytes_per_victim_year': commits * COMMIT_OUTPUT_VB,
            'griefer_sats_per_victim_year': {str(f): commits * COMMIT_OUTPUT_VB * f for f in FEERATES},
            'p_owner_opening_censored_whole_window': {str(q): q ** w for q in (0.1, 0.3, 0.5)},
        })
    chain = -(-BLOCKS_PER_YEAR // D)
    activation_chain = {
        'rule': 'deadline measured from activation instead of commit height',
        'junk_commitments_for_one_year_freeze': chain,
        'vbytes_per_victim_year': chain * COMMIT_OUTPUT_VB,
        'sats_per_victim_year_at_10_sat_vb': chain * COMMIT_OUTPUT_VB * 10,
    }
    return margin, shrink, activation_chain


def main():
    assert COMMIT_OUTPUT_VB == 43
    queries = z3_queries()
    margin, shrink, chain = numerics()
    assert chain['junk_commitments_for_one_year_freeze'] == 27
    assert margin['0.3']['r3_reveal_margin_blocks_before_deadline'] == 12
    assert margin['0.5']['r3_reveal_margin_blocks_before_deadline'] == 20
    w144 = [r for r in shrink if r['owner_window_blocks'] == 144][0]
    assert w144['griefer_sats_per_victim_year']['10'] == 156950
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()
    report = {
        'schema': 1,
        'audit': 'commit_reveal_priority_squatting',
        'deadline_blocks': D,
        'commit_output_vbytes': COMMIT_OUTPUT_VB,
        'z3': queries,
        'censorship_margin_eps_1e-6': margin,
        'r2_window_shrink': shrink,
        'activation_deadline_chain': chain,
        'findings': [
            'R3 (secret tag, earliest unexpired) blocks hashed-key theft before C+2016 independent of key-recovery time.',
            'R1 (first confirmed opening) is safe only if the owner confirms within d blocks; d must be >= m(q).',
            'R2 (outpoint-visible tag) lets a keyless griefer cut the owner window to w blocks at 43 vB per victim per w blocks.',
            'Exposed-key outputs are stealable and griefable under every rule; they must be ineligible for commit-reveal.',
        ],
        'scope': 'Abstract height model; censorship modeled as independent per-block refusal share q; tie at the same height not counted as theft in Z3 but counted as loss in d_min; batched commitment base-tx overhead excluded.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS commit-reveal priority audit: R3 hashed theft=unsat, R1 late-owner theft=sat, R2 griefer 1-block window=sat, exposed theft=sat; margin q=0.3/0.5 = %d/%d blocks; R2 w=144 griefer cost @10 sat/vB = %d sat/victim-yr' % (
        margin['0.3']['r3_reveal_margin_blocks_before_deadline'],
        margin['0.5']['r3_reveal_margin_blocks_before_deadline'],
        w144['griefer_sats_per_victim_year']['10']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
