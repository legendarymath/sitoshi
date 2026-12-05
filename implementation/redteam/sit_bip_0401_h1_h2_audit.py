#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0401 H1/H2 (Turn 75). Resubmits Turn 80, which was reverted.
# Part 1: the two H2 readings priced in block weight (P2TR key path, P2PK aggregate outflow).
# Part 2: post-activation exposed outputs competing for a single global slot.
# Part 3: OP_CHECKSIGPQ exemption semantics over 8 tapleaves. ML-DSA-44 is real (liboqs); BIP340 results are modeled.
# Part 4: Z3 queries comparing H2 (one-input reading) with the proposed H2-prime.
import hashlib
import itertools
import json
import sys
import time

T0 = time.time()
MAX_BLOCK_WU = 4000000
HEADER_WU = 80 * 4
COIN = 100000000

# ---------------- Part 1/2: serialization-based weights ----------------
P2TR_KP_IN_WU = 4 * (36 + 1 + 4) + (1 + 1 + 64)      # outpoint, empty scriptSig, sequence | witness count, len, 64 B sig
P2TR_OUT_WU = 4 * (8 + 1 + 34)
P2PK_IN_WU = 4 * (36 + 1 + 73 + 4)                    # scriptSig = push(72 B DER sig + hashtype)
P2PK_C_OUT_WU = 4 * (8 + 1 + 35)                      # compressed-key P2PK change back to the same script
BARE_MS_OUT_WU = 4 * (8 + 1 + 37)                     # OP_1 <33> OP_1 OP_CHECKMULTISIG
BARE_MS_IN_WU = 4 * (36 + 1 + 74 + 4)                 # scriptSig = OP_0 push(72)


def varint_len(n):
    if n < 0xfd:
        return 1
    if n <= 0xffff:
        return 3
    if n <= 0xffffffff:
        return 5
    return 9


def max_inputs_one_tx(input_wu, per_input_out_wu, dest_out_wu, segwit):
    # Largest n such that header + tx count + one tx with n inputs fits in a block.
    # The coinbase transaction is ignored, so the result is an upper bound.
    best, lo, hi = 0, 0, MAX_BLOCK_WU
    while lo <= hi:
        n = (lo + hi) // 2
        nout = (n if per_input_out_wu else 0) + 1
        base = 4 + 4 + varint_len(n) + varint_len(nout)
        wu = HEADER_WU + 4 * varint_len(1) + 4 * base + (2 if segwit else 0)
        wu += n * (input_wu + per_input_out_wu) + dest_out_wu
        if wu <= MAX_BLOCK_WU:
            best, lo = n, n + 1
        else:
            hi = n - 1
    return best


def weight_section():
    assert P2TR_KP_IN_WU == 230, P2TR_KP_IN_WU
    kp_max = max_inputs_one_tx(P2TR_KP_IN_WU, 0, P2TR_OUT_WU, True)
    p2pk_drain = max_inputs_one_tx(P2PK_IN_WU, 0, P2TR_OUT_WU, False)
    p2pk_change = max_inputs_one_tx(P2PK_IN_WU, P2PK_C_OUT_WU, P2TR_OUT_WU, False)
    assert kp_max > 1 and p2pk_drain > p2pk_change > 1
    dust_wu = BARE_MS_OUT_WU + BARE_MS_IN_WU
    dust_vb = (dust_wu + 3) // 4
    return {
        'p2tr_keypath_input_WU': P2TR_KP_IN_WU,
        'p2tr_keypath_inputs_per_block_by_weight_upper_bound': kp_max,
        'reading_A_one_exposed_input_per_block': {
            'p2tr_keypath_inputs_per_block': 1,
            'aggregate_exposed_outflow_BTC_per_block': 1,
        },
        'reading_B_per_script_1BTC_net_decrease': {
            'p2pk_input_WU': P2PK_IN_WU,
            'distinct_p2pk_inputs_per_block_full_drain_le_1BTC_each': p2pk_drain,
            'distinct_p2pk_inputs_per_block_with_same_script_change': p2pk_change,
            'aggregate_outflow_BTC_per_block_upper_bound': p2pk_drain,
            'aggregate_outflow_BTC_per_block_large_outputs': p2pk_change,
            'blocks_to_drain_one_50BTC_p2tr_keypath_output': 50,
        },
        'reading_ratio_aggregate_outflow': p2pk_drain,
        'post_activation_dust_slot_bid': {
            'bare_multisig_output_WU': BARE_MS_OUT_WU,
            'bare_multisig_spend_WU': BARE_MS_IN_WU,
            'attacker_vB_per_block': dust_vb,
            'attacker_sat_per_block_at_10_sat_vB_before_outbidding': dust_vb * 10,
            'attacker_sat_per_day_at_10_sat_vB_before_outbidding': dust_vb * 10 * 144,
            'applies_under': 'reading A only; reading B scopes caps per script',
        },
        'model': 'single-transaction block, coinbase ignored, compressed-key P2PK change, P2TR destination output',
    }


# ---------------- Part 3: OP_CHECKSIGPQ exemption semantics ----------------
def load_mldsa():
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in ('ML-DSA-44', 'Dilithium2'):
        if name in enabled:
            return oqs, name
    print('FAIL liboqs build has no ML-DSA-44 mechanism')
    sys.exit(1)


OQS, MECH = load_mldsa()
_signer = OQS.Signature(MECH)
PQ_PK = _signer.generate_keypair()
MSG = hashlib.sha256(b'sitoshi/redteam/sit-bip-0401/leaf-sighash-fixture').digest()
PQ_SIG = _signer.sign(MSG)
_verifier = OQS.Signature(MECH)
VERIFY_CALLS = [0]


def mldsa_verify(sig, pk):
    VERIFY_CALLS[0] += 1
    try:
        return bool(_verifier.verify(MSG, sig, pk))
    except Exception:
        return False


ALG_MLDSA44 = 1
ALG_UNDEFINED = 255
EMPTY = b''
GARBAGE = bytes([1]) * len(PQ_SIG)


class ScriptFail(Exception):
    pass


def truthy(v):
    if isinstance(v, int):
        return v != 0
    if isinstance(v, (tuple, str)):
        return True
    return any(b != 0 for b in v)


def schnorr_check(sig, pk):
    # Modeled BIP340/BIP342: empty sig pushes 0, a valid sig by the key holder pushes 1, anything else aborts (NULLFAIL).
    if isinstance(sig, (bytes, bytearray)) and len(sig) == 0:
        return 0
    if sig == ('SCH', pk):
        return 1
    raise ScriptFail('schnorr nullfail')


def checksigpq(sig, pk, trace):
    alg, key = pk[1], pk[2]
    if not isinstance(sig, (bytes, bytearray)):
        raise ScriptFail('pq sig type')
    rec = {'alg_defined': alg == ALG_MLDSA44, 'nonempty': len(sig) > 0, 'verified': False, 'pushed': 0}
    if len(sig) == 0:
        rec['pushed'] = 0
    elif alg != ALG_MLDSA44:
        rec['pushed'] = 1  # upgradable key type: success without verification
    elif mldsa_verify(sig, key):
        rec['verified'] = True
        rec['pushed'] = 1
    else:
        raise ScriptFail('pq nullfail')
    trace.append(rec)
    return rec['pushed']


def run(script, witness):
    stack = list(witness)
    trace = []
    cond = []
    try:
        for op in script:
            active = all(cond)
            if op == 'IF':
                cond.append(truthy(stack.pop()) if active else False)
                continue
            if op == 'ELSE':
                cond[-1] = not cond[-1]
                continue
            if op == 'ENDIF':
                cond.pop()
                continue
            if not active:
                continue
            if isinstance(op, tuple) and op[0] == 'PUSH':
                stack.append(op[1])
            elif op == 'CHECKSIG':
                pk = stack.pop()
                sig = stack.pop()
                stack.append(schnorr_check(sig, pk))
            elif op == 'CHECKSIGVERIFY':
                pk = stack.pop()
                sig = stack.pop()
                if schnorr_check(sig, pk) != 1:
                    raise ScriptFail('verify')
            elif op == 'CHECKSIGADD':
                pk = stack.pop()
                n = stack.pop()
                sig = stack.pop()
                if not isinstance(n, int):
                    raise ScriptFail('n type')
                stack.append(n + schnorr_check(sig, pk))
            elif op == 'CHECKSIGPQ':
                pk = stack.pop()
                sig = stack.pop()
                stack.append(checksigpq(sig, pk, trace))
            elif op == 'NUMEQUAL':
                b = stack.pop()
                a = stack.pop()
                stack.append(1 if a == b else 0)
            else:
                raise ScriptFail('unknown op %r' % (op,))
        if cond or len(stack) != 1 or not truthy(stack[0]):
            raise ScriptFail('final stack')
    except (ScriptFail, IndexError):
        return False, None
    return True, trace


P = ('PQ', ALG_MLDSA44, PQ_PK)
PF = ('PQ', ALG_UNDEFINED, bytes(32))


def push(x):
    return ('PUSH', x)


# (name, script, witness slots bottom -> top)
LEAVES = [
    ('L1_hybrid_and', [push('S1'), 'CHECKSIGVERIFY', push(P), 'CHECKSIGPQ'], ['pq', 'sch:S1']),
    ('L2_pq_or_schnorr_1of2', [push(P), 'CHECKSIGPQ', push('S1'), 'CHECKSIGADD', push(1), 'NUMEQUAL'], ['sch:S1', 'pq']),
    ('L3_schnorr_only', [push('S1'), 'CHECKSIG'], ['sch:S1']),
    ('L4_pq_only', [push(P), 'CHECKSIGPQ'], ['pq']),
    ('L5_undefined_alg_only', [push(PF), 'CHECKSIGPQ'], ['pqf']),
    ('L6_pq_schnorr_schnorr_2of3', [push(P), 'CHECKSIGPQ', push('S1'), 'CHECKSIGADD', push('S2'), 'CHECKSIGADD', push(2), 'NUMEQUAL'], ['sch:S2', 'sch:S1', 'pq']),
    ('L7_if_pq_else_schnorr', ['IF', push(P), 'CHECKSIGPQ', 'ELSE', push('S1'), 'CHECKSIG', 'ENDIF'], ['pq|sch:S1', 'sel']),
    ('L8_undefined_alg_plus_schnorr_2of2', [push(PF), 'CHECKSIGPQ', push('S1'), 'CHECKSIGADD', push(2), 'NUMEQUAL'], ['sch:S1', 'pqf']),
]


def slot_values(slot, actor):
    # The thief has quantum-recovered every Schnorr key (S1, S2) but no ML-DSA secret.
    if slot == 'pq':
        return [EMPTY, PQ_SIG if actor == 'owner' else GARBAGE]
    if slot == 'pqf':
        return [EMPTY, bytes([1])]
    if slot.startswith('sch:'):
        return [EMPTY, ('SCH', slot[4:])]
    if slot == 'sel':
        return [bytes([1]), EMPTY]
    if slot == 'pq|sch:S1':
        return slot_values('pq', actor) + slot_values('sch:S1', actor)
    raise ValueError(slot)


def audit(actor):
    out = {}
    for name, script, slots in LEAVES:
        res = {'spendable': False, 'exempt_executed': False, 'exempt_pushed_true': False,
               'exempt_strict': False, 'witnesses_tried': 0}
        for combo in itertools.product(*[slot_values(s, actor) for s in slots]):
            res['witnesses_tried'] += 1
            ok, trace = run(script, combo)
            if not ok:
                continue
            res['spendable'] = True
            if trace:
                res['exempt_executed'] = True
            if any(r['pushed'] == 1 for r in trace):
                res['exempt_pushed_true'] = True
            if any(r['alg_defined'] and r['nonempty'] and r['verified'] for r in trace):
                res['exempt_strict'] = True
        out[name] = res
    return out


def counts(table):
    keys = ('spendable', 'exempt_executed', 'exempt_pushed_true', 'exempt_strict')
    return {k: sum(1 for v in table.values() if v[k]) for k in keys}


def exemption_section():
    thief = audit('thief')
    owner = audit('owner')
    tc, oc = counts(thief), counts(owner)
    for table in (thief, owner):
        for v in table.values():
            assert (not v['exempt_strict']) or v['exempt_pushed_true']
            assert (not v['exempt_pushed_true']) or v['exempt_executed']
            assert (not v['exempt_executed']) or v['spendable']
    assert tc['exempt_strict'] == 0, tc
    assert not thief['L1_hybrid_and']['spendable'] and not thief['L4_pq_only']['spendable']
    assert owner['L1_hybrid_and']['exempt_strict'] and owner['L4_pq_only']['exempt_strict']
    assert tc['exempt_executed'] > tc['exempt_strict']
    return {
        'mechanism': MECH, 'pk_B': len(PQ_PK), 'sig_B': len(PQ_SIG),
        'mldsa_verify_calls': VERIFY_CALLS[0],
        'thief_leaf_counts': tc, 'owner_leaf_counts': oc,
        'thief_exempt_executed_leaves': [k for k, v in thief.items() if v['exempt_executed']],
        'thief_exempt_pushed_true_leaves': [k for k, v in thief.items() if v['exempt_pushed_true']],
        'thief': thief,
    }


# ---------------- Part 4: Z3 ----------------
def z3_section():
    import z3

    def check(cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())

    def model(n, tag):
        kp = [z3.Bool('%s_kp%d' % (tag, i)) for i in range(n)]
        ex = [z3.Bool('%s_ex%d' % (tag, i)) for i in range(n)]
        nv1 = [z3.Bool('%s_nv1%d' % (tag, i)) for i in range(n)]
        pre = [z3.Bool('%s_pre%d' % (tag, i)) for i in range(n)]
        ax = [z3.Implies(kp[i], z3.And(ex[i], z3.Not(nv1[i]))) for i in range(n)]
        valid_a = z3.Sum([z3.If(ex[i], 1, 0) for i in range(n)]) <= 1
        valid_p = z3.Sum([z3.If(z3.And(ex[i], nv1[i], pre[i]), 1, 0) for i in range(n)]) <= 1
        return kp, ex, nv1, pre, ax, valid_a, valid_p

    r = {}
    kp, ex, nv1, pre, ax, va, vp = model(2, 'q1')
    r['H2_two_p2tr_keypath_inputs_valid'] = check(ax + [kp[0], kp[1], va])
    r['H2prime_two_p2tr_keypath_inputs_valid'] = check(ax + [kp[0], kp[1], vp])
    legacy = [ex[0], nv1[0], pre[0]]
    dust = [ex[1], nv1[1], z3.Not(pre[1])]
    r['H2_legacy_and_postactivation_dust_coexist'] = check(ax + legacy + dust + [va])
    r['H2prime_legacy_and_postactivation_dust_coexist'] = check(ax + legacy + dust + [vp])
    r['H2prime_two_preactivation_legacy_inputs_valid'] = check(ax + legacy + [ex[1], nv1[1], pre[1], vp])

    k = 3
    d = [z3.Bool('d%d' % i) for i in range(k)]
    ne = [z3.Bool('ne%d' % i) for i in range(k)]
    ver = [z3.Bool('ver%d' % i) for i in range(k)]
    exe = [z3.Bool('exe%d' % i) for i in range(k)]
    holds = z3.Bool('holds_pq_key')
    ax6 = [z3.Implies(ver[i], z3.And(d[i], ne[i], exe[i], holds)) for i in range(k)]
    r['strict_exemption_without_pq_key'] = check(ax6 + [z3.Not(holds), z3.Or([z3.And(d[i], ne[i], ver[i]) for i in range(k)])])
    r['executed_exemption_without_pq_key'] = check(ax6 + [z3.Not(holds), z3.Or(exe)])

    expected = {
        'H2_two_p2tr_keypath_inputs_valid': 'unsat',
        'H2prime_two_p2tr_keypath_inputs_valid': 'sat',
        'H2_legacy_and_postactivation_dust_coexist': 'unsat',
        'H2prime_legacy_and_postactivation_dust_coexist': 'sat',
        'H2prime_two_preactivation_legacy_inputs_valid': 'unsat',
        'strict_exemption_without_pq_key': 'unsat',
        'executed_exemption_without_pq_key': 'sat',
    }
    assert r == expected, r
    return {'z3_version': z3.get_version_string(), 'queries': r}


def main():
    out = {
        'weights': weight_section(),
        'exemption': exemption_section(),
        'z3': z3_section(),
        'H2_prime': 'Limit only inputs whose prevout is non-v1, H1-exposed and confirmed below the activation height; handle v1 key-path exposure in a separate disable rule; exempt a v1 script path only if an OP_CHECKSIGPQ with a defined alg_id verified a non-empty signature.',
        'scope': 'Weights from serialization sizes with the coinbase ignored. BIP340 results modeled; ML-DSA-44 verification is real liboqs. Leaf set is a fixture, not a census of wallet policies.',
        'elapsed_s': round(time.time() - T0, 3),
    }
    print(json.dumps(out, indent=1, sort_keys=True), flush=True)
    print('PASS SIT-BIP-0401 audit: H2 readings priced, dust slot bid, exemption semantics (strict=0 for thief), 7 Z3 queries', flush=True)


if __name__ == '__main__':
    main()
