#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0002 R6.9 transaction-scoped PQ key resolution.

Model: each PQ input commits C = TaggedHash('SitoshiPQ/KeyCommit', alg||pk) in its leaf.
Witness form D discloses pk; form R references a key disclosed by an earlier input.
R6.9: D iff the input is the first in the transaction using C; R otherwise.
Weights (Turn 58 / Turn 242, depth-0 leaf): D = 3,973 WU; R = 2,658 WU serialized,
charged max(2,658, 3,256) = 3,256 WU.

Attacks checked exhaustively (inputs n <= 6, 3-key pool incl. an alg-confusion twin):
  A1 witness-form malleability (exactly one valid form per input set)
  A2 coordinator reordering shifts fee rate (totals must be permutation-invariant)
  A3 ANYONECANPAY split/strip of the disclosing input (exact re-disclosure cost)
  A4 algorithm confusion (same pk bytes, different alg tag)
  A5 block DoS via cheap references (Z3: floor required, 1,228 checks <= 1.2 x 1,024)
'''
import functools
import hashlib
import itertools
import json
import sys

import z3

DISC_WU = 3973
REF_WU = 2658
FLOOR_WU = 3256
BLOCK_WU = 4000000
H_MLDSA = 1024
WORK_CAP = 1.2
MAX_N = 6


def tagged_hash(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


@functools.lru_cache(maxsize=None)
def commit(key):
    alg, pk = key
    return tagged_hash('SitoshiPQ/KeyCommit', bytes([alg]) + pk)


def charge(form):
    return max(DISC_WU if form == 'D' else REF_WU, FLOOR_WU)


def serial(form):
    return DISC_WU if form == 'D' else REF_WU


def validate(keys, forms):
    seen = set()
    for k, f in zip(keys, forms):
        c = commit(k)
        if f == 'D':
            if c in seen:
                return False, 'DUPLICATE_DISCLOSURE'
            seen.add(c)
        elif f == 'R':
            if c not in seen:
                return False, 'UNRESOLVED_REFERENCE'
        else:
            return False, 'BAD_FORM'
    return True, 'OK'


def canonical(keys):
    seen = set()
    out = []
    for k in keys:
        c = commit(k)
        if c in seen:
            out.append('R')
        else:
            seen.add(c)
            out.append('D')
    return out


def totals(forms):
    return sum(charge(f) for f in forms), sum(serial(f) for f in forms)


POOL = [(1, bytes([0x11]) * 1312), (1, bytes([0x22]) * 1312), (2, bytes([0x11]) * 1312)]


def a1_uniqueness():
    cases = 0
    tried = 0
    rejects = {'DUPLICATE_DISCLOSURE': 0, 'UNRESOLVED_REFERENCE': 0}
    for n in range(1, MAX_N + 1):
        for assign in itertools.product(range(len(POOL)), repeat=n):
            keys = [POOL[i] for i in assign]
            valid = []
            for fs in itertools.product('DR', repeat=n):
                ok, why = validate(keys, fs)
                tried += 1
                if ok:
                    valid.append(list(fs))
                else:
                    rejects[why] += 1
            assert len(valid) == 1, (assign, valid)
            assert valid[0] == canonical(keys), assign
            cases += 1
    return {'input_sets': cases, 'witness_forms_tried': tried,
            'valid_forms_per_set': 1, 'rejects': rejects}


def a2_permutation():
    orderings = 0
    for n in range(1, MAX_N + 1):
        for assign in itertools.product(range(len(POOL)), repeat=n):
            keys = [POOL[i] for i in assign]
            k = len({commit(x) for x in keys})
            want = (k * DISC_WU + (n - k) * FLOOR_WU, k * DISC_WU + (n - k) * REF_WU)
            for order in set(itertools.permutations(assign)):
                ok_keys = [POOL[i] for i in order]
                fs = canonical(ok_keys)
                assert validate(ok_keys, fs)[0]
                assert totals(fs) == want, order
                orderings += 1
    return {'distinct_orderings': orderings, 'total_charge_invariant': True,
            'serialized_weight_invariant': True}


def a3_split():
    subsets = 0
    stale = 0
    max_redisclosed = 0
    for n in range(1, MAX_N + 1):
        for assign in itertools.product(range(len(POOL)), repeat=n):
            keys = [POOL[i] for i in assign]
            orig = canonical(keys)
            for mask in range(1, 2 ** n):
                idx = [i for i in range(n) if (mask >> i) & 1]
                kept = [keys[i] for i in idx]
                old = [orig[i] for i in idx]
                new = canonical(kept)
                assert not any(a == 'D' and b == 'R' for a, b in zip(old, new))
                red = sum(1 for a, b in zip(old, new) if a == 'R' and b == 'D')
                oc, os_ = totals(old)
                nc, ns = totals(new)
                assert nc - oc == red * (DISC_WU - FLOOR_WU)
                assert ns - os_ == red * (DISC_WU - REF_WU)
                ok_old = validate(kept, old)[0]
                assert ok_old == (red == 0)
                if not ok_old:
                    stale += 1
                max_redisclosed = max(max_redisclosed, red)
                subsets += 1
    return {'subsets_checked': subsets, 'stale_witness_subsets': stale,
            'redisclose_charged_wu_per_key': DISC_WU - FLOOR_WU,
            'redisclose_serialized_wu_per_key': DISC_WU - REF_WU,
            'max_keys_redisclosed': max_redisclosed,
            'standalone_ref_feerate_retention': round(FLOOR_WU / DISC_WU, 4),
            'effect': 'liveness only: a stripped disclosing input invalidates later references until any relayer holding pk re-canonicalizes; no signature or value changes'}


def a4_alg_confusion():
    a, b = POOL[0], POOL[2]
    assert a[1] == b[1] and a[0] != b[0]
    assert commit(a) != commit(b)
    ok, why = validate([a, b], ['D', 'R'])
    assert not ok and why == 'UNRESOLVED_REFERENCE'
    assert validate([a, b], ['D', 'D'])[0]
    return {'same_pk_bytes_distinct_commitments': True, 'cross_alg_reference': why}


def a5_block_bound():
    assert -(-5 * BLOCK_WU // (6 * H_MLDSA)) == FLOOR_WU
    cap = WORK_CAP * H_MLDSA
    nd, nr = z3.Ints('nd nr')

    def solve(ref_cost, n_min):
        s = z3.Solver()
        s.add(nd >= 0, nr >= 0, DISC_WU * nd + ref_cost * nr <= BLOCK_WU, nd + nr >= n_min)
        return str(s.check())

    max_floored = BLOCK_WU // FLOOR_WU
    out = {
        'cap_checks': cap,
        'max_floored_checks': max_floored,
        'z3_floored_one_past_max': solve(FLOOR_WU, max_floored + 1),
        'z3_floored_at_max': solve(FLOOR_WU, max_floored),
        'z3_unfloored_over_cap': solve(REF_WU, int(cap) + 1),
        'max_unfloored_checks': BLOCK_WU // REF_WU,
        'unfloored_work_ratio': round((BLOCK_WU // REF_WU) / H_MLDSA, 4),
    }
    assert max_floored == 1228 and max_floored <= cap
    assert out['z3_floored_one_past_max'] == 'unsat'
    assert out['z3_floored_at_max'] == 'sat'
    assert out['z3_unfloored_over_cap'] == 'sat'
    return out


def main():
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()
    r1 = a1_uniqueness()
    r2 = a2_permutation()
    r3 = a3_split()
    r4 = a4_alg_confusion()
    r5 = a5_block_bound()
    report = {
        'audit': 'redteam_r69_scoped_key_order', 'schema': 1, 'source_sha256': src,
        'weights': {'disclose_wu': DISC_WU, 'reference_serialized_wu': REF_WU, 'reference_charged_wu': FLOOR_WU},
        'a1_uniqueness': r1, 'a2_permutation': r2, 'a3_split': r3,
        'a4_alg_confusion': r4, 'a5_block_bound': r5,
        'scope': 'Abstract resolution model at depth-0 leaf weights; signatures assumed bound to the sighash only, not to witness form. No liboqs execution, control-block depth variation or native C++ verifier.',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.9 scoped-key audit: sets=%d forms=%d unique=1; orderings=%d invariant; splits=%d stale=%d redisclose=+%d/+%d WU; alg-confusion rejected; block checks floored=%d (<= %.1f) unfloored=%d' % (
        r1['input_sets'], r1['witness_forms_tried'], r2['distinct_orderings'],
        r3['subsets_checked'], r3['stale_witness_subsets'],
        r3['redisclose_charged_wu_per_key'], r3['redisclose_serialized_wu_per_key'],
        r5['max_floored_checks'], r5['cap_checks'], r5['max_unfloored_checks']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
