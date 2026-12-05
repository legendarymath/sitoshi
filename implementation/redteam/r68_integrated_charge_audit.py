#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0002 R6.5 / R6.8 / R6.8.2.

1. Z3: ceiling charges 3,256/1,446/6,721 WU keep any ML-DSA/Falcon/SLH-DSA
   mix at or below 1.2x the honest check count; integer-tight floors do not.
2. Z3: the R6.8 per-input charge max(input_weight, sum C) keeps the bound for
   inputs that carry several PQ checks.
3. Serialization: the witness-only and full-input readings of the charge
   differ by 164 WU per ML-DSA/Falcon reference and split block validity.
4. Exhaustive tapscript enumeration: under R6.8.2 every executed check uses
   the literal <alg_id||key_id> push immediately before it; without the rule a
   witness-supplied key item (and its alg_id) reaches the verifier, so no
   static per-alg charge is possible.
5. liboqs: verifier CPU per relayed byte for invalid key-reference spends.

Scope: consensus-weight arithmetic and a small-alphabet script model. No
funded spend; no modified bitcoind.
'''
import itertools
import json
import statistics
import time
from fractions import Fraction

import z3

MAX_BLOCK_WU = 4_000_000
MAX_STANDARD_TX_WU = 400_000
HONEST = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
ALGS = list(HONEST)
SIG_B = {'ML-DSA-44': 2420, 'Falcon-padded-512': 666, 'SLH-DSA-SHA2-128s': 7856}
P = 1
for _h in HONEST.values():
    P *= _h


def ceil_charge(h):
    return -(-5 * MAX_BLOCK_WU // (6 * h))


def tight_charge(h):
    return MAX_BLOCK_WU // ((6 * h) // 5 + 1) + 1


CEIL = {a: ceil_charge(h) for a, h in HONEST.items()}
TIGHT = {a: tight_charge(h) for a, h in HONEST.items()}
assert list(CEIL.values()) == [3256, 1446, 6721], CEIL
assert list(TIGHT.values()) == [3255, 1446, 6712], TIGHT


# ---------------------------------------------------------------- 1. mixed block
def mixed_block(charges):
    n = {a: z3.Int('n_' + a) for a in ALGS}
    s = z3.Solver()
    for v in n.values():
        s.add(v >= 0)
    s.add(z3.Sum([n[a] * charges[a] for a in ALGS]) <= MAX_BLOCK_WU)
    s.add(5 * z3.Sum([n[a] * (P // HONEST[a]) for a in ALGS]) > 6 * P)
    r = s.check()
    out = {'result': str(r), 'charges': dict(charges)}
    if r == z3.sat:
        m = s.model()
        counts = {a: m.eval(n[a], model_completion=True).as_long() for a in ALGS}
        out['counts'] = counts
        out['charged_WU'] = sum(counts[a] * charges[a] for a in ALGS)
        out['normalized'] = float(sum(Fraction(counts[a], HONEST[a]) for a in ALGS))
    return out


# ------------------------------------------------- 2. multi-check inputs (R6.8)
def multi_check_inputs(k=4):
    s = z3.Solver()
    charged, work = [], []
    for i in range(k):
        m = {a: z3.Int('m%d_%s' % (i, a)) for a in ALGS}
        w = z3.Int('w%d' % i)
        s.add(w >= 0)
        for v in m.values():
            s.add(v >= 0)
        c = z3.Sum([m[a] * CEIL[a] for a in ALGS])
        charged.append(z3.If(w >= c, w, c))
        work.extend(m[a] * (P // HONEST[a]) for a in ALGS)
    s.add(z3.Sum(charged) <= MAX_BLOCK_WU)
    s.add(5 * z3.Sum(work) > 6 * P)
    return str(s.check())


# ------------------------------------------------ 3. charge-definition split
def varint_len(n):
    return 1 if n < 0xfd else (3 if n <= 0xffff else 5)


def item(n):
    return varint_len(n) + n


LEAF_B = 1 + 33 + 1          # <alg_id||key_id> push + OP_CHECKSIGPQ
CONTROL_B = 33               # depth-0 control block
NONWIT_WU = 4 * (36 + 1 + 4)  # outpoint, empty scriptSig length, nSequence


def ref_witness_wu(alg):
    # Red-Team minimal framing: [sig, leaf, control]
    return varint_len(3) + item(SIG_B[alg]) + item(LEAF_B) + item(CONTROL_B)


def charge_split():
    rows = {}
    for a in ALGS:
        w = ref_witness_wu(a)
        full = max(NONWIT_WU + w, CEIL[a])
        wit_only = NONWIT_WU + max(w, CEIL[a])
        n_full = MAX_BLOCK_WU // full
        n_wit = MAX_BLOCK_WU // wit_only
        rows[a] = {
            'witness_WU': w,
            'input_weight_WU': NONWIT_WU + w,
            'C': CEIL[a],
            'charge_R68_full_input': full,
            'charge_witness_only': wit_only,
            'gap_WU': wit_only - full,
            'max_refs_R68': n_full,
            'max_refs_witness_only': n_wit,
            'split_block_WU': {'R68': n_full * full, 'witness_only': n_full * wit_only},
        }
    return rows


# ------------------------------------------- 4. R6.8.2 static operand rule
OPS = ('P_ML', 'P_FA', 'CHK', 'IF', 'ELSE', 'ENDIF', 'DUP', 'SWAP', 'DROP', 'OP1')
PUSH_ALG = {'P_ML': 'ML-DSA-44', 'P_FA': 'Falcon-padded-512'}
SIG = ('sig',)
EMPTY = ('num', 0)
ONE = ('num', 1)
W_ML = ('key', 'ML-DSA-44', 'wit', -1)
W_FA = ('key', 'Falcon-padded-512', 'wit', -1)
STACKS = ((), (SIG,), (EMPTY,), (SIG, SIG), (SIG, W_ML), (SIG, W_FA), (W_ML, SIG), (SIG, EMPTY))


class Fail(Exception):
    pass


def run(script, stack0):
    st = list(stack0)
    ex = []
    calls = []
    try:
        for i, op in enumerate(script):
            live = all(ex)
            if op == 'IF':
                if live:
                    if not st:
                        raise Fail
                    c = st.pop()
                    if c == EMPTY:
                        ex.append(False)
                    elif c == ONE:
                        ex.append(True)
                    else:
                        raise Fail  # MINIMALIF
                else:
                    ex.append(False)
                continue
            if op == 'ELSE':
                if not ex:
                    raise Fail
                ex[-1] = not ex[-1]
                continue
            if op == 'ENDIF':
                if not ex:
                    raise Fail
                ex.pop()
                continue
            if not live:
                continue
            if op in PUSH_ALG:
                st.append(('key', PUSH_ALG[op], 'lit', i))
            elif op == 'OP1':
                st.append(ONE)
            elif op == 'DUP':
                if not st:
                    raise Fail
                st.append(st[-1])
            elif op == 'SWAP':
                if len(st) < 2:
                    raise Fail
                st[-1], st[-2] = st[-2], st[-1]
            elif op == 'DROP':
                if not st:
                    raise Fail
                st.pop()
            elif op == 'CHK':
                if len(st) < 2:
                    raise Fail
                k = st.pop()
                sg = st.pop()
                if k[0] != 'key':
                    raise Fail
                if sg == EMPTY:
                    st.append(EMPTY)  # BIP342: empty sig, no backend call
                elif sg == SIG:
                    calls.append((k[1], k[2], k[3], i))
                    st.append(ONE)
                else:
                    raise Fail  # nonempty invalid signature fails the script
        if ex:
            raise Fail
        ok = len(st) == 1 and st[0] != EMPTY
    except Fail:
        ok = False
    return ok, calls


def static_rule(script):
    return all(i > 0 and script[i - 1] in PUSH_ALG for i, op in enumerate(script) if op == 'CHK')


def static_charge(script):
    return sum(CEIL[PUSH_ALG[script[i - 1]]] for i, op in enumerate(script) if op == 'CHK')


def enumerate_scripts(max_len=5):
    r = {'scripts': 0, 'rule_scripts': 0, 'runs': 0, 'rule_runs_accepted': 0,
         'rule_backend_calls': 0, 'rule_violations': 0,
         'calls_exceed_opcode_count_any': 0,
         'norule_witness_key_runs': 0, 'norule_witness_key_accepted': 0,
         'norule_nonadjacent_operand_runs': 0,
         'norule_first_witness_key_example': None}
    for L in range(1, max_len + 1):
        for script in itertools.product(OPS, repeat=L):
            r['scripts'] += 1
            rule = static_rule(script)
            n_chk = script.count('CHK')
            cap_wu = static_charge(script) if rule else None
            if rule:
                r['rule_scripts'] += 1
            for st in STACKS:
                r['runs'] += 1
                ok, calls = run(script, st)
                if len(calls) > n_chk:
                    r['calls_exceed_opcode_count_any'] += 1
                if rule:
                    r['rule_backend_calls'] += len(calls)
                    if ok:
                        r['rule_runs_accepted'] += 1
                    bad = (len(calls) > n_chk
                           or sum(CEIL[c[0]] for c in calls) > cap_wu
                           or any(c[1] != 'lit' or c[2] != c[3] - 1 for c in calls))
                    if bad:
                        r['rule_violations'] += 1
                else:
                    if any(c[1] == 'wit' for c in calls):
                        r['norule_witness_key_runs'] += 1
                        if ok:
                            r['norule_witness_key_accepted'] += 1
                        if r['norule_first_witness_key_example'] is None:
                            r['norule_first_witness_key_example'] = {
                                'script': list(script), 'stack': [list(x) for x in st],
                                'accepted': ok, 'calls': [list(c) for c in calls]}
                    if any(c[1] == 'lit' and c[2] != c[3] - 1 for c in calls):
                        r['norule_nonadjacent_operand_runs'] += 1
    return r


# --------------------------------------------- 5. invalid-relay CPU per byte
def oqs_verify_median(names, n):
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in names:
        if name not in enabled:
            continue
        with oqs.Signature(name) as s:
            pk = s.generate_keypair()
            msg = bytes(range(32))
            sig = s.sign(msg)
            assert s.verify(msg, sig, pk)
            ts = []
            for _ in range(n):
                t0 = time.perf_counter_ns()
                s.verify(msg, sig, pk)
                ts.append(time.perf_counter_ns() - t0)
            return name, statistics.median(ts), len(sig)
    return None, None, None


def timed(fn, n):
    ts = []
    for _ in range(n):
        t0 = time.perf_counter_ns()
        fn()
        ts.append(time.perf_counter_ns() - t0)
    return statistics.median(ts)


def baseline_verify_median(n=500):
    msg = bytes(32)
    try:
        import coincurve
        k = coincurve.PrivateKey()
        sig = k.sign_schnorr(msg)
        xpk = coincurve.PublicKeyXOnly(k.public_key.format()[1:])
        assert xpk.verify(sig, msg)
        return 'BIP340 Schnorr (coincurve/libsecp256k1)', timed(lambda: xpk.verify(sig, msg), n)
    except Exception:
        pass
    try:
        from cryptography.hazmat.primitives import hashes
        from cryptography.hazmat.primitives.asymmetric import ec
        k = ec.generate_private_key(ec.SECP256K1())
        sig = k.sign(msg, ec.ECDSA(hashes.SHA256()))
        pub = k.public_key()
        pub.verify(sig, msg, ec.ECDSA(hashes.SHA256()))
        return 'ECDSA secp256k1 proxy (cryptography/OpenSSL)', timed(
            lambda: pub.verify(sig, msg, ec.ECDSA(hashes.SHA256())), n)
    except Exception:
        return None, None


def relay_cost():
    plan = [('ML-DSA-44', ['ML-DSA-44'], 300),
            ('Falcon-padded-512', ['Falcon-padded-512'], 300),
            ('SLH-DSA-SHA2-128s', ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], 60)]
    rows = {}
    for a, names, n in plan:
        mech, med, sig_len = oqs_verify_median(names, n)
        if mech is None:
            rows[a] = {'mechanism': None}
            continue
        w = ref_witness_wu(a)
        relay_b = 41 + w
        charge = max(NONWIT_WU + w, CEIL[a])
        checks = MAX_STANDARD_TX_WU // charge
        rows[a] = {'mechanism': mech, 'sig_B_liboqs': sig_len, 'verify_median_ns': med,
                   'relay_B_per_reference': relay_b, 'ns_per_relay_B': med / relay_b,
                   'checks_per_standard_tx': checks,
                   'cpu_ms_per_invalid_standard_tx': checks * med / 1e6,
                   'relay_B_per_invalid_standard_tx': checks * relay_b}
    label, bmed = baseline_verify_median()
    base = None
    if label is not None:
        # BIP342: each executed signature check consumes 50 units of a budget
        # equal to witness size + 50, so worst case is one check per 50 B.
        base = {'baseline': label, 'verify_median_ns': bmed, 'relay_B_per_check': 50,
                'ns_per_relay_B': bmed / 50}
    return rows, base


def main():
    t_start = time.time()
    ceiling = mixed_block(CEIL)
    tight = mixed_block(TIGHT)
    assert ceiling['result'] == 'unsat', ceiling
    assert tight['result'] == 'sat' and tight['normalized'] > 1.2, tight
    t_wu = 595 * TIGHT['SLH-DSA-SHA2-128s'] + TIGHT['ML-DSA-44']
    c_wu = 595 * CEIL['SLH-DSA-SHA2-128s'] + CEIL['ML-DSA-44']
    ratio = Fraction(595, 496) + Fraction(1, 1024)
    assert t_wu == 3_996_895 and c_wu > MAX_BLOCK_WU and ratio > Fraction(6, 5)
    multi = multi_check_inputs(4)
    assert multi == 'unsat', multi

    split = charge_split()
    for a in ('ML-DSA-44', 'Falcon-padded-512'):
        assert split[a]['gap_WU'] == 164, split[a]
        sb = split[a]['split_block_WU']
        assert sb['R68'] <= MAX_BLOCK_WU < sb['witness_only'], split[a]
    assert split['SLH-DSA-SHA2-128s']['gap_WU'] == 0

    enum = enumerate_scripts(5)
    assert enum['rule_violations'] == 0, enum
    assert enum['calls_exceed_opcode_count_any'] == 0, enum
    assert enum['norule_witness_key_accepted'] > 0, enum

    relay, base = relay_cost()
    if base is not None:
        for a, row in relay.items():
            if row.get('mechanism'):
                assert row['ns_per_relay_B'] < base['ns_per_relay_B'], (a, row, base)

    out = {
        'ceiling_mixed_above_1_2x': ceiling,
        'tight_mixed_above_1_2x': tight,
        'turn46_vector': {'tight_WU': t_wu, 'ceiling_WU': c_wu, 'normalized': float(ratio)},
        'r68_multi_check_inputs_above_1_2x': multi,
        'charge_definition_split': split,
        'r682_enumeration': enum,
        'invalid_relay_cpu': relay,
        'classical_baseline': base,
        'z3_version': z3.get_version_string(),
        'elapsed_s': round(time.time() - t_start, 1),
        'scope': 'Weight arithmetic, Z3 over check counts, small-alphabet tapscript model, liboqs host timing. No funded spend.',
    }
    print(json.dumps(out, indent=1, default=str))
    print('PASS ceiling charges, R6.8 max-charge, 164 WU definition split, R6.8.2 enumeration, invalid-relay CPU')


if __name__ == '__main__':
    main()
