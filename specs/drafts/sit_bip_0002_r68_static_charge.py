#!/usr/bin/env python3
# SIT-BIP-0002 R6.8: static PQ check charge, defined on BIP141 input weight.
#
# Normative text:
#   R6.8.1  For each input i spending a SIT-BIP-0002 PQ leaf,
#           charged_i = max(W_i, sum of C[alg_id] over statically counted OP_CHECKSIGPQ),
#           where W_i is the BIP141 weight of input i: 4 * (outpoint 36 B + scriptSig
#           length + scriptSig + nSequence 4 B) + serialized witness bytes of input i.
#           A transaction's charged weight is its BIP141 weight - sum(W_i) + sum(charged_i).
#           A block is valid only if its total charged weight is at most 4,000,000.
#           Core checks this in ConnectBlock from prevouts and leaf scripts, as with sigop cost.
#   R6.8.2  In a PQ leaf, every OP_CHECKSIGPQ must be immediately preceded by a 33-byte
#           push <alg_id || key_id>; otherwise the leaf fails before execution. Each check
#           is charged C[alg_id] for the alg_id in its own push. Unregistered alg_id values
#           are OP_SUCCESS-like and carry C = 0 until a soft fork registers them.
#   R6.8.3  C[alg] = ceil(5 * 4,000,000 / (6 * H[alg])), H = honest full-key checks per
#           block (Turn 33: 1,024 ML-DSA-44 / 2,306 Falcon-padded-512 / 496 SLH-DSA-128s).
#
# Witness framing in this script is a minimal 3-item model (sig, leaf, control block),
# plus the public key on disclosure. It is not Core serialization.

import hashlib
import itertools
import json
import os
from fractions import Fraction

import z3

MAX_BLOCK_WU = 4_000_000
NON_WITNESS_INPUT_WU = (36 + 1 + 4) * 4

ALGS = {
    0x01: {'name': 'ML-DSA-44', 'pk': 1312, 'sig': 2420, 'honest': 1024},
    0x02: {'name': 'Falcon-padded-512', 'pk': 897, 'sig': 666, 'honest': 2306},
    0x03: {'name': 'SLH-DSA-SHA2-128s', 'pk': 32, 'sig': 7856, 'honest': 496},
}
LEAF_REF_SCRIPT_B = 1 + 33 + 1
CONTROL_BLOCK_B = 33


def ceil_div(a, b):
    return -(-a // b)


C = {a: ceil_div(5 * MAX_BLOCK_WU, 6 * p['honest']) for a, p in ALGS.items()}
assert (C[1], C[2], C[3]) == (3256, 1446, 6721), C


def compact_size_len(n):
    if n < 0xfd:
        return 1
    if n <= 0xffff:
        return 3
    return 5


def item(n):
    return compact_size_len(n) + n


def input_weight(alg, disclose):
    p = ALGS[alg]
    items = [p['sig'], LEAF_REF_SCRIPT_B, CONTROL_BLOCK_B]
    if disclose:
        items.insert(1, p['pk'])
    witness = compact_size_len(len(items)) + sum(item(n) for n in items)
    return NON_WITNESS_INPUT_WU + witness, witness


def charge_r68(alg, disclose=False):
    w, _ = input_weight(alg, disclose)
    return max(w, C[alg])


def charge_witness_only(alg, disclose=False):
    _, wit = input_weight(alg, disclose)
    return max(wit, C[alg]) + NON_WITNESS_INPUT_WU


def part_definition():
    rows = []
    for a, p in ALGS.items():
        w_ref, wit_ref = input_weight(a, False)
        r68 = charge_r68(a)
        wo = charge_witness_only(a)
        gap = wo - r68
        assert r68 >= w_ref and r68 >= C[a]
        assert 0 <= gap <= NON_WITNESS_INPUT_WU
        cap = MAX_BLOCK_WU // r68
        assert Fraction(cap, p['honest']) <= Fraction(6, 5)
        split = cap * wo > MAX_BLOCK_WU
        if gap > 0:
            assert split, a
        rows.append({
            'alg': p['name'],
            'ref_input_WU': w_ref,
            'ref_witness_WU': wit_ref,
            'C_WU': C[a],
            'r68_charge_WU': r68,
            'witness_only_charge_WU': wo,
            'definition_gap_WU': gap,
            'block_at_r68_cap': {'refs': cap, 'r68_WU': cap * r68, 'witness_only_WU': cap * wo, 'nodes_disagree': split},
            'normalized_work_at_cap': float(Fraction(cap, p['honest'])),
            'disclosure_charge_WU': charge_r68(a, True),
            'reference_saves_charged_WU': charge_r68(a, True) - r68,
            'reference_saves_relay_B': item(p['pk']),
        })
    return rows


def part_floor():
    out = {}
    h = ALGS[2]['honest']
    for f in (1445, 1446, 1447):
        cap = MAX_BLOCK_WU // f
        out[str(f)] = {'count_cap': cap, 'within_1_2x': Fraction(cap, h) <= Fraction(6, 5)}
    assert not out['1445']['within_1_2x']
    assert out['1446']['within_1_2x'] and out['1447']['within_1_2x']
    return out


def z3_mixed(charges):
    s = z3.Solver()
    n = {a: z3.Int('n_%d' % a) for a in charges}
    for a in n:
        s.add(n[a] >= 0)
    s.add(z3.Sum([n[a] * charges[a] for a in n]) <= MAX_BLOCK_WU)
    s.add(z3.Sum([z3.ToReal(n[a]) * z3.RatVal(1, ALGS[a]['honest']) for a in n]) > z3.RatVal(6, 5))
    r = s.check()
    model = None
    if r == z3.sat:
        m = s.model()
        model = {ALGS[a]['name']: m.eval(n[a]).as_long() for a in n}
    return {'result': str(r), 'model': model}


def part_mixed():
    r68 = {a: charge_r68(a) for a in ALGS}
    tight = {1: 3255, 2: 1446, 3: 6712}
    res = {
        'r68_charges_above_1_2x': z3_mixed(r68),
        'ceiling_floors_only_above_1_2x': z3_mixed(dict(C)),
        'tight_floors_above_1_2x': z3_mixed(tight),
    }
    assert res['r68_charges_above_1_2x']['result'] == 'unsat'
    assert res['ceiling_floors_only_above_1_2x']['result'] == 'unsat'
    assert res['tight_floors_above_1_2x']['result'] == 'sat'
    rt_tight = 595 * tight[3] + tight[1]
    ratio = Fraction(595, 496) + Fraction(1, 1024)
    rt_r68 = 595 * r68[3] + r68[1]
    assert rt_tight == 3996895 and ratio > Fraction(6, 5)
    assert rt_r68 > MAX_BLOCK_WU
    res['redteam_block_595_slh_1_ml'] = {
        'tight_floor_WU': rt_tight,
        'normalized_work': float(ratio),
        'r68_WU': rt_r68,
        'r68_valid': rt_r68 <= MAX_BLOCK_WU,
    }
    return res


P1, P2, DUP, CHK, IF, ELSE, ENDIF, OP1, OP0 = range(9)
PUSH_ALG = {P1: 0x01, P2: 0x02}
SIG = ('sig', None)
STACKS = [
    [],
    [SIG],
    [SIG, SIG],
    [SIG, SIG, SIG],
    [SIG, ('bool', False)],
    [SIG, ('ref', 0x02)],
    [SIG, SIG, ('ref', 0x01)],
]


def truthy(x):
    return x[1] if x[0] == 'bool' else True


def r682_ok(s):
    for i, t in enumerate(s):
        if t == CHK and (i == 0 or s[i - 1] not in PUSH_ALG):
            return False
    return True


def r682_charge(s):
    return sum(C[PUSH_ALG[s[i - 1]]] for i, t in enumerate(s) if t == CHK)


def nearest_push_alg(s, pos):
    for j in range(pos - 1, -1, -1):
        if s[j] in PUSH_ALG:
            return PUSH_ALG[s[j]]
    return None


def run(s, stack0):
    st = list(stack0)
    vf = []
    checks = []
    for pos, t in enumerate(s):
        executing = all(vf)
        if t == IF:
            if executing:
                if not st:
                    return None
                vf.append(truthy(st.pop()))
            else:
                vf.append(False)
            continue
        if t == ELSE:
            if not vf:
                return None
            vf[-1] = not vf[-1]
            continue
        if t == ENDIF:
            if not vf:
                return None
            vf.pop()
            continue
        if not executing:
            continue
        if t in PUSH_ALG:
            st.append(('ref', PUSH_ALG[t]))
        elif t == OP1:
            st.append(('bool', True))
        elif t == OP0:
            st.append(('bool', False))
        elif t == DUP:
            if not st:
                return None
            st.append(st[-1])
        elif t == CHK:
            if len(st) < 2:
                return None
            key = st.pop()
            sig = st.pop()
            if key[0] != 'ref' or sig[0] != 'sig':
                return None
            checks.append((pos, key[1]))
            st.append(('bool', True))
    if vf:
        return None
    return checks


def part_enumeration():
    names = ['P1', 'P2', 'DUP', 'CHECKSIGPQ', 'IF', 'ELSE', 'ENDIF', 'OP_1', 'OP_0']
    assert run((P1, P2, IF, CHK, ENDIF), [SIG]) == [(3, 1)]
    assert not r682_ok((P1, P2, IF, CHK, ENDIF))
    assert run((CHK,), [SIG, ('ref', 0x02)]) == [(0, 2)]
    assert not r682_ok((CHK,))
    stats = {'scripts': 0, 'rule_accepted_scripts': 0, 'completed_executions': 0,
             'rule_executions': 0, 'rule_executions_with_checks': 0, 'rule_violations': 0,
             'counterfactual_violations': 0}
    example = None
    for length in range(1, 6):
        for s in itertools.product(range(9), repeat=length):
            stats['scripts'] += 1
            ok = r682_ok(s)
            if ok:
                stats['rule_accepted_scripts'] += 1
            static = r682_charge(s) if ok else None
            cf_algs = [nearest_push_alg(s, i) for i, t in enumerate(s) if t == CHK]
            cf_charge = sum(C[a] for a in cf_algs if a is not None)
            for k, st in enumerate(STACKS):
                checks = run(s, st)
                if checks is None:
                    continue
                stats['completed_executions'] += 1
                executed = sum(C[a] for _, a in checks)
                cf_bad = executed > cf_charge or any(nearest_push_alg(s, p) != a for p, a in checks)
                if cf_bad:
                    stats['counterfactual_violations'] += 1
                    if example is None:
                        example = {'script': [names[t] for t in s], 'stack_index': k,
                                   'executed_charge_WU': executed, 'nearest_push_charge_WU': cf_charge}
                if ok:
                    stats['rule_executions'] += 1
                    if checks:
                        stats['rule_executions_with_checks'] += 1
                    bad = (len(checks) > s.count(CHK) or executed > static or
                           any(PUSH_ALG.get(s[p - 1]) != a for p, a in checks))
                    if bad:
                        stats['rule_violations'] += 1
    assert stats['rule_violations'] == 0
    assert stats['counterfactual_violations'] > 0
    assert stats['rule_executions_with_checks'] > 0
    stats['first_counterfactual_violation'] = example
    stats['stacks'] = len(STACKS)
    return stats


def tagged_hash(tag, msg_bytes):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg_bytes).digest()


def key_id(alg, pk):
    return tagged_hash('SitoshiPQKey/v0', bytes([alg]) + pk)


class Backend:
    def __init__(self):
        self.calls = 0
        try:
            import oqs
            oqs.Signature('ML-DSA-44')
            self.oqs = oqs
            self.name = 'liboqs ML-DSA-44'
        except Exception:
            self.oqs = None
            self.name = 'sha256 stand-in (liboqs unavailable)'

    def keypair(self):
        if self.oqs:
            signer = self.oqs.Signature('ML-DSA-44')
            pk = signer.generate_keypair()
            return pk, signer
        pk = os.urandom(1312)
        return pk, pk

    def sign(self, signer, m):
        if self.oqs:
            return signer.sign(m)
        return hashlib.sha256(signer + m).digest()

    def verify(self, pk, m, sig):
        self.calls += 1
        if self.oqs:
            return self.oqs.Signature('ML-DSA-44').verify(m, sig, pk)
        return sig == hashlib.sha256(pk + m).digest()


def msg(i):
    return hashlib.sha256(b'SitoshiR68TestSighash' + bytes([i])).digest()


def validate(tx, be, design):
    known = {}
    start = be.calls
    for i, inp in enumerate(tx):
        before = be.calls
        alg, kid = inp['commit']
        w = inp['witness']
        if 'pk' in w:
            if key_id(alg, w['pk']) != kid:
                return {'result': 'key_mismatch', 'failing_input': i, 'calls_failing_input': 0}
            pk = w['pk']
            known[kid] = (alg, pk, i)
        elif design == 'r67':
            if kid not in known:
                return {'result': 'missing_disclosure', 'failing_input': i, 'calls_failing_input': 0}
            src_alg, pk, _ = known[kid]
            if src_alg != alg:
                return {'result': 'alg_mismatch', 'failing_input': i, 'calls_failing_input': 0}
        else:
            src = [v for v in known.values() if v[2] == w['ptr']]
            if not src:
                return {'result': 'missing_disclosure', 'failing_input': i, 'calls_failing_input': 0}
            pk = src[0][1]
        if not be.verify(pk, msg(i), w['sig']):
            return {'result': 'bad_signature', 'failing_input': i, 'calls_failing_input': be.calls - before}
    return {'result': 'accept', 'failing_input': None, 'backend_calls_tx': be.calls - start}


def part_foreign():
    be = Backend()
    v_pk, v_signer = be.keypair()
    a_pk, a_signer = be.keypair()
    kid_v = key_id(0x01, v_pk)
    kid_a = key_id(0x01, a_pk)
    assert kid_v != key_id(0x7f, v_pk)
    honest = [
        {'commit': (0x01, kid_v), 'witness': {'pk': v_pk, 'sig': be.sign(v_signer, msg(0))}},
        {'commit': (0x01, kid_v), 'witness': {'ptr': 0, 'sig': be.sign(v_signer, msg(1))}},
    ]
    theft = [
        {'commit': (0x01, kid_a), 'witness': {'pk': a_pk, 'sig': be.sign(a_signer, msg(0))}},
        {'commit': (0x01, kid_v), 'witness': {'ptr': 0, 'sig': be.sign(a_signer, msg(1))}},
    ]
    wrong_signer = [
        {'commit': (0x01, kid_v), 'witness': {'pk': v_pk, 'sig': be.sign(v_signer, msg(0))}},
        {'commit': (0x01, kid_v), 'witness': {'ptr': 0, 'sig': be.sign(a_signer, msg(1))}},
    ]
    res = {
        'backend': be.name,
        'honest_r67': validate(honest, be, 'r67'),
        'honest_pointer': validate(honest, be, 'pointer'),
        'foreign_reference_r67': validate(theft, be, 'r67'),
        'foreign_reference_pointer': validate(theft, be, 'pointer'),
        'wrong_signer_r67': validate(wrong_signer, be, 'r67'),
    }
    assert res['honest_r67']['result'] == 'accept' and res['honest_r67']['backend_calls_tx'] == 2
    assert res['honest_pointer']['result'] == 'accept'
    assert res['foreign_reference_r67']['result'] == 'missing_disclosure'
    assert res['foreign_reference_r67']['failing_input'] == 1
    assert res['foreign_reference_r67']['calls_failing_input'] == 0
    assert res['foreign_reference_pointer']['result'] == 'accept'
    assert res['wrong_signer_r67']['result'] == 'bad_signature'
    return res


def main():
    out = {
        'definition': part_definition(),
        'falcon_floor': part_floor(),
        'mixed_block': part_mixed(),
        'static_count': part_enumeration(),
        'foreign_reference': part_foreign(),
        'z3_version': z3.get_version_string(),
        'scope': 'Minimal 3-item witness model, single-check reference leaves, block bound counts PQ inputs only. Not Core serialization; no elapsed-time result.',
    }
    print(json.dumps(out, indent=1))
    for row in out['definition']:
        print('[R6.8]', row['alg'], 'ref_WU', row['ref_input_WU'], 'charge', row['r68_charge_WU'],
              'witness_only', row['witness_only_charge_WU'], 'gap', row['definition_gap_WU'],
              'block', json.dumps(row['block_at_r68_cap']))
    print('[MIX]', json.dumps(out['mixed_block']['redteam_block_595_slh_1_ml']))
    sc = out['static_count']
    print('[STATIC]', sc['scripts'], 'scripts x', sc['stacks'], 'stacks; rule violations', sc['rule_violations'],
          '; counterfactual violations', sc['counterfactual_violations'])
    print('[PASS] R6.8: charge on BIP141 input weight, static R6.8.2 count sound, mixed >1.2x unsat, foreign reference rejected')


if __name__ == '__main__':
    main()
