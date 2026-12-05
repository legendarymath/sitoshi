#!/usr/bin/env python3
# SIT-BIP-0401 reference model: spend-time exposed-key classifier (H1) and
# attribution-free net-outflow accounting (H2) for Hourglass-style limits.
# Answers Red-Team Turn 65 (a P2PK-template limit misses 5 of 8 exposed-key
# forms) and the Turn 64 mixed-input gap. Consensus model only; no bitcoind.
import hashlib, json, random
import z3

COIN = 100000000
CAP = COIN                  # H2: max net decrease of exposed value per tx
MAX_EXPOSED_PER_BLOCK = 1   # H2: Hourglass V2 one-input-per-block limit
FEE = 1000                  # Turn 64 fee assumption
OP_0, OP_1, OP_16 = 0x00, 0x51, 0x60
PD = {0x4c: 1, 0x4d: 2, 0x4e: 4}


def pushes(spk):
    out, i, n = [], 0, len(spk)
    while i < n:
        op = spk[i]
        i += 1
        if 1 <= op <= 75:
            ln = op
        elif op in PD:
            w = PD[op]
            if i + w > n:
                return out, True
            ln = int.from_bytes(spk[i:i + w], 'little')
            i += w
        else:
            continue
        if i + ln > n:
            return out, True
        out.append(bytes(spk[i:i + ln]))
        i += ln
    return out, False


def pushes_alt(spk):
    # Independent second parser, used only to cross-check pushes().
    res, pos, n = [], 0, len(spk)
    while pos < n:
        op = spk[pos]
        if op == 0x4c or op == 0x4d or op == 0x4e:
            w = 1 if op == 0x4c else (2 if op == 0x4d else 4)
            if pos + 1 + w > n:
                return res, True
            start = pos + 1 + w
            ln = sum(spk[pos + 1 + k] << (8 * k) for k in range(w))
        elif 0 < op < 76:
            start, ln = pos + 1, op
        else:
            pos += 1
            continue
        if start + ln > n:
            return res, True
        res.append(bytes(spk[start:start + ln]))
        pos = start + ln
    return res, False


def witness_program(spk):
    n = len(spk)
    if n < 4 or n > 42 or spk[1] + 2 != n:
        return None
    if spk[0] == OP_0:
        return 0, bytes(spk[2:])
    if OP_1 <= spk[0] <= OP_16:
        return spk[0] - 0x50, bytes(spk[2:])
    return None


def key_shaped(b):
    return (len(b) == 33 and b[0] in (2, 3)) or (len(b) == 65 and b[0] in (4, 6, 7))


def classify(spk):
    # Static H1 (prevout only): wallets use it to label at-risk outputs.
    wp = witness_program(spk)
    if wp is not None:
        if wp[0] == 1 and len(wp[1]) == 32:
            return True, 'v1_32B_program'
        return False, 'witness_v%d_%dB' % (wp[0], len(wp[1]))
    if any(key_shaped(p) for p in pushes(spk)[0]):
        return True, 'key_shaped_push'
    return False, 'no_key'


def taproot_stack(witness):
    st = list(witness)
    if len(st) >= 2 and len(st[-1]) > 0 and st[-1][0] == 0x50:
        st = st[:-1]
    return st


def classify_spend(spk, witness=(), pq_checks_passed=0):
    # Consensus H1: decided per input during validation.
    wp = witness_program(spk)
    if wp is not None and wp[0] == 1 and len(wp[1]) == 32:
        if len(taproot_stack(witness)) == 1:
            return True, 'v1_key_path'
        if pq_checks_passed >= 1:
            return False, 'v1_script_path_pq_authorized'
        return True, 'v1_script_path_without_pq_check'
    return classify(spk)


def redteam_raw(spk):
    # Turn 65 proposal: any 33/65-byte push, or any v1 32-byte program.
    wp = witness_program(spk)
    if wp is not None and wp[0] == 1 and len(wp[1]) == 32:
        return True
    return any(len(p) in (33, 65) for p in pushes(spk)[0])


def core_pubkey_template(spk):
    # Bitcoin Core Solver TxoutType::PUBKEY (MatchPayToPubkey + ValidSize).
    if len(spk) == 35 and spk[0] == 33 and spk[1] in (2, 3) and spk[-1] == 0xac:
        return True
    return len(spk) == 67 and spk[0] == 65 and spk[1] in (4, 6, 7) and spk[-1] == 0xac


def h(tag):
    return hashlib.sha256(tag.encode()).digest()


X, Y = h('sit-x'), h('sit-y')
K33, K33B = bytes([2]) + X, bytes([3]) + Y
K65, HYB = bytes([4]) + X + Y, bytes([6]) + X + Y
H20, H20B = h('h20')[:20], h('h20b')[:20]
CS = bytes([0xac])

EIGHT = ['p2pk_compressed', 'p2pk_uncompressed', 'p2pk_hybrid_0x06_0x07', 'p2pk_pushdata1',
         'p2pk_pushdata2', 'nop_prefixed_p2pk', 'checksigverify_true', 'bare_multisig_1of1']
TURN65_MISSES = {'p2pk_pushdata1', 'p2pk_pushdata2', 'nop_prefixed_p2pk',
                 'checksigverify_true', 'bare_multisig_1of1'}

# name: (scriptPubKey, expected H1, expected Red-Team raw, expected Core PUBKEY)
V = {
    'p2pk_compressed': (bytes([33]) + K33 + CS, 1, 1, 1),
    'p2pk_uncompressed': (bytes([65]) + K65 + CS, 1, 1, 1),
    'p2pk_hybrid_0x06_0x07': (bytes([65]) + HYB + CS, 1, 1, 1),
    'p2pk_pushdata1': (bytes([0x4c, 33]) + K33 + CS, 1, 1, 0),
    'p2pk_pushdata2': (bytes([0x4d, 33, 0]) + K33 + CS, 1, 1, 0),
    'nop_prefixed_p2pk': (bytes([0x61, 33]) + K33 + CS, 1, 1, 0),
    'checksigverify_true': (bytes([33]) + K33 + bytes([0xad, 0x51]), 1, 1, 0),
    'bare_multisig_1of1': (bytes([0x51, 33]) + K33 + bytes([0x51, 0xae]), 1, 1, 0),
    'p2tr': (bytes([0x51, 32]) + X, 1, 1, 0),
    'bare_multisig_2of3': (bytes([0x52, 33]) + K33 + bytes([33]) + K33B + bytes([65]) + K65 + bytes([0x53, 0xae]), 1, 1, 0),
    'p2pkh': (bytes([0x76, 0xa9, 20]) + H20 + bytes([0x88, 0xac]), 0, 0, 0),
    'p2wpkh': (bytes([0, 20]) + H20, 0, 0, 0),
    'p2sh': (bytes([0xa9, 20]) + H20 + bytes([0x87]), 0, 0, 0),
    'p2wsh': (bytes([0, 32]) + X, 0, 0, 0),
    'p2a': (bytes([0x51, 2, 0x4e, 0x73]), 0, 0, 0),
    'v2_32B_p2mr_shaped': (bytes([0x52, 32]) + X, 0, 0, 0),
    'sha256_hashlock': (bytes([0xa8, 32]) + X + bytes([0x87]), 0, 0, 0),
    'non_key_33B_prefix05': (bytes([33, 5]) + X + CS, 0, 1, 0),
    'v2_33B_program_key_bytes': (bytes([0x52, 33]) + K33, 0, 1, 0),
}

vec = {}
for name, (spk, e1, e2, e3) in V.items():
    got = (classify(spk)[0], redteam_raw(spk), core_pubkey_template(spk))
    assert got == (bool(e1), bool(e2), bool(e3)), (name, got)
    vec[name] = {'spk_B': len(spk), 'h1': got[0], 'redteam_raw': got[1],
                 'core_pubkey': got[2], 'reason': classify(spk)[1]}
misses = sorted(n for n in EIGHT if not core_pubkey_template(V[n][0]))
assert set(misses) == TURN65_MISSES
assert all(classify(V[n][0])[0] for n in EIGHT)
disagree = sorted(n for n in V if classify(V[n][0])[0] != redteam_raw(V[n][0]))
assert disagree == ['non_key_33B_prefix05', 'v2_33B_program_key_bytes'], disagree

P2TR = V['p2tr'][0]
SIG64 = h('s1') + h('s2')
LEAF, CTRL = bytes([0x20]) + X + CS, bytes([0xc0]) + X
SCRIPT_W = [SIG64, LEAF, CTRL]
spend = {
    'key_path': classify_spend(P2TR, [SIG64]),
    'key_path_with_annex': classify_spend(P2TR, [SIG64, bytes([0x50, 1])]),
    'script_path_no_pq_check': classify_spend(P2TR, SCRIPT_W, 0),
    'script_path_pq_check_passed': classify_spend(P2TR, SCRIPT_W, 1),
    'legacy_p2pk_pq_flag_ignored': classify_spend(V['p2pk_pushdata1'][0], [], 1),
}
assert [v[0] for v in spend.values()] == [True, True, True, False, True]


def rb(rng, n):
    return bytes(rng.getrandbits(8) for _ in range(n))


def rand_script(rng):
    if rng.random() < 0.15:
        ln = rng.choice([2, 20, 32, 33, 40])
        return bytes([rng.choice([0x00, 0x51, 0x52, 0x60]), ln, rng.choice([2, 3, 5])]) + rb(rng, ln - 1)
    parts = []
    for _ in range(rng.randint(0, 5)):
        r = rng.random()
        if r < 0.4:
            ln = rng.choice([20, 32, 33, 33, 65, 65, 75])
            body = bytes([rng.choice([0, 2, 3, 4, 5, 6, 7])]) + rb(rng, ln - 1)
            hdr = [bytes([ln]), bytes([0x4c, ln]), bytes([0x4d]) + ln.to_bytes(2, 'little'),
                   bytes([0x4e]) + ln.to_bytes(4, 'little')][rng.randrange(4)]
            parts.append(hdr + body)
        elif r < 0.5:
            ln = rng.choice([33, 65])
            parts.append(bytes([0x4c, ln]) + rb(rng, rng.randrange(ln)))
        else:
            parts.append(bytes([rng.choice([0x00, 0x51, 0x52, 0x61, 0x63, 0x67, 0x68, 0x76,
                                            0x87, 0x88, 0xa9, 0xac, 0xad, 0xae])]))
    return b''.join(parts)


rng = random.Random(401)
N = 30000
stats = {'h1': 0, 'raw': 0, 'raw_only_witness_program': 0, 'raw_only_invalid_prefix': 0,
         'core_template': 0, 'truncated': 0}
for _ in range(N):
    s = rand_script(rng)
    p, t = pushes(s)
    assert (p, t) == pushes_alt(s)
    a, b = classify(s)[0], redteam_raw(s)
    assert (not a) or b
    if core_pubkey_template(s):
        stats['core_template'] += 1
        assert a
    stats['h1'] += a
    stats['raw'] += b
    stats['truncated'] += t
    if b and not a:
        if witness_program(s) is not None:
            stats['raw_only_witness_program'] += 1
        else:
            assert not any(key_shaped(x) for x in p)
            stats['raw_only_invalid_prefix'] += 1
assert stats['raw_only_witness_program'] > 0 and stats['raw_only_invalid_prefix'] > 0


def inp(spk, v, w=(), pq=0):
    return {'spk': spk, 'v': v, 'w': list(w), 'pq': pq}


def terms(tx, exposed):
    fl = [exposed(i) for i in tx['in']]
    spks = {i['spk'] for i, f in zip(tx['in'], fl) if f}
    E = sum(i['v'] for i, f in zip(tx['in'], fl) if f)
    C = sum(i['v'] for i, f in zip(tx['in'], fl) if not f)
    R = sum(v for s, v in tx['out'] if s in spks)
    O = sum(v for s, v in tx['out'] if s not in spks)
    F = E + C - R - O
    assert F >= 0
    return sum(fl), E, C, R, O, F


READINGS = {
    'H2_net_decrease': lambda k, E, C, R, O, F: k == 0 or max(0, E - R) <= CAP,
    'fee_and_outputs_gross': lambda k, E, C, R, O, F: k == 0 or O + F <= CAP,
    'clean_input_credit': lambda k, E, C, R, O, F: k == 0 or E - R - C <= CAP,
}
PRED = {
    'H1': lambda i: classify_spend(i['spk'], i['w'], i['pq'])[0],
    'core_template': lambda i: core_pubkey_template(i['spk']),
}


def block_ok(txs, pred, reading):
    total = 0
    for tx in txs:
        k, E, C, R, O, F = terms(tx, pred)
        total += k
        if not reading(k, E, C, R, O, F):
            return False
    return total <= MAX_EXPOSED_PER_BLOCK


PD1, COMP, PD2 = V['p2pk_pushdata1'][0], V['p2pk_compressed'][0], V['p2pk_pushdata2'][0]
CLEAN = V['p2wpkh'][0]
THIEF = bytes([0, 20]) + H20B
WALLET = V['v2_32B_p2mr_shaped'][0]
THIEF_P2PK = bytes([33]) + K33B + CS

FIX = {
    'A_mixed_fee_paid_by_clean_input': [{'in': [inp(PD1, 50 * COIN), inp(CLEAN, 10 * COIN)], 'out': [(PD1, 49 * COIN), (WALLET, 11 * COIN - FEE)]}],
    'B_clean_input_laundering': [{'in': [inp(PD1, 50 * COIN), inp(CLEAN, 10 * COIN)], 'out': [(PD1, 40 * COIN), (THIEF, 20 * COIN - FEE)]}],
    'C_non_template_full_sweep': [{'in': [inp(PD1, 50 * COIN)], 'out': [(THIEF, 50 * COIN - FEE)]}],
    'D_two_exposed_inputs_one_block': [{'in': [inp(COMP, COIN // 2)], 'out': [(WALLET, COIN // 2 - FEE)]}, {'in': [inp(PD2, COIN // 2)], 'out': [(WALLET, COIN // 2 - FEE)]}],
    'E_payment_into_exposed_script': [{'in': [inp(CLEAN, COIN)], 'out': [(PD1, COIN - FEE)]}],
    'F_return_to_thief_p2pk': [{'in': [inp(PD1, 50 * COIN)], 'out': [(THIEF_P2PK, 49 * COIN), (WALLET, COIN - FEE)]}],
    'G_p2tr_key_path_sweep': [{'in': [inp(P2TR, 2 * COIN, [SIG64])], 'out': [(THIEF, 2 * COIN - FEE)]}],
    'H_pq_script_paths_plus_one_legacy': [{'in': [inp(P2TR, 50 * COIN, SCRIPT_W, 1)], 'out': [(WALLET, 50 * COIN - FEE)]}, {'in': [inp(P2TR, 30 * COIN, SCRIPT_W, 1)], 'out': [(WALLET, 30 * COIN - FEE)]}, {'in': [inp(PD1, 2 * COIN)], 'out': [(PD1, COIN), (WALLET, COIN - FEE)]}],
    'I_p2tr_schnorr_branch_sweep': [{'in': [inp(P2TR, 50 * COIN, SCRIPT_W, 0)], 'out': [(THIEF, 50 * COIN - FEE)]}],
}
# (H1+H2, H1+gross, H1+credit, core_template+H2)
EXPECT = {
    'A_mixed_fee_paid_by_clean_input': (True, False, True, True),
    'B_clean_input_laundering': (False, False, True, True),
    'C_non_template_full_sweep': (False, False, False, True),
    'D_two_exposed_inputs_one_block': (False, False, False, True),
    'E_payment_into_exposed_script': (True, True, True, True),
    'F_return_to_thief_p2pk': (False, False, False, True),
    'G_p2tr_key_path_sweep': (False, False, False, True),
    'H_pq_script_paths_plus_one_legacy': (True, True, True, True),
    'I_p2tr_schnorr_branch_sweep': (False, False, False, True),
}
fx = {}
for name, txs in FIX.items():
    got = (block_ok(txs, PRED['H1'], READINGS['H2_net_decrease']),
           block_ok(txs, PRED['H1'], READINGS['fee_and_outputs_gross']),
           block_ok(txs, PRED['H1'], READINGS['clean_input_credit']),
           block_ok(txs, PRED['core_template'], READINGS['H2_net_decrease']))
    assert got == EXPECT[name], (name, got)
    fx[name] = dict(zip(['H1_H2', 'H1_gross', 'H1_credit', 'template_H2'], got))


def schedule(values, spk):
    blocks, got, fees = 0, 0, 0
    for v in values:
        rem = v
        while rem > 0:
            take = min(rem, CAP)
            out = ([(spk, rem - take)] if rem > take else []) + [(WALLET, take - FEE)]
            assert block_ok([{'in': [inp(spk, rem)], 'out': out}], PRED['H1'], READINGS['H2_net_decrease'])
            if rem > take:
                bad = {'in': [inp(spk, rem)], 'out': [(spk, rem - take - 1), (WALLET, take - FEE + 1)]}
                assert not block_ok([bad], PRED['H1'], READINGS['H2_net_decrease'])
            blocks += 1
            got += take - FEE
            fees += FEE
            rem -= take
    return {'start_sat': values, 'blocks': blocks, 'wallet_received_sat': got, 'fees_sat': fees}


sched = [schedule([50 * COIN], COMP), schedule([COIN], COMP), schedule([COIN // 2, COIN // 2], COMP)]
assert [(s['blocks'], s['wallet_received_sat'], s['fees_sat']) for s in sched] == [
    (50, 4999950000, 50000), (1, 99999000, 1000), (2, 99998000, 2000)]
both = [{'in': [inp(COMP, COIN // 2)], 'out': [(WALLET, COIN // 2 - FEE)]},
        {'in': [inp(COMP, COIN // 2)], 'out': [(WALLET, COIN // 2 - FEE)]}]
assert not block_ok(both, PRED['H1'], READINGS['H2_net_decrease'])


def z3_check():
    E, C, R, O, F = z3.Ints('E C R O F')
    base = z3.And(E >= 0, C >= 0, R >= 0, O >= 0, F >= 0, E + C == R + O + F)
    dec = E - R
    h2 = z3.If(dec > 0, dec, 0) <= CAP
    gross = O + F <= CAP
    credit = dec - C <= CAP

    def q(*fs):
        s = z3.Solver()
        s.add(base, *fs)
        r = s.check()
        return r, (s.model() if r == z3.sat else None)
    out = {}
    r, _ = q(h2, dec > CAP)
    assert r == z3.unsat
    out['h2_decrease_above_cap'] = str(r)
    r, _ = q(gross, dec > CAP)
    assert r == z3.unsat
    out['gross_decrease_above_cap'] = str(r)
    r, m = q(credit, dec > CAP)
    assert r == z3.sat
    out['credit_decrease_above_cap'] = str(r)
    out['credit_witness_sat'] = {str(v): m.eval(v, model_completion=True).as_long() for v in (E, C, R, O, F)}
    r, _ = q(h2, z3.Not(gross), C > 0)
    assert r == z3.sat
    out['gross_rejects_safe_mixed_tx'] = str(r)
    r, _ = q(C == 0, z3.Xor(h2, gross))
    assert r == z3.unsat
    out['h2_vs_gross_disagree_without_clean_inputs'] = str(r)
    return out


receipt = {
    'spec': 'SIT-BIP-0401 draft: H1 spend-time exposed-key classifier, H2 net-decrease accounting',
    'vectors': vec,
    'turn65_template_misses_reproduced': misses,
    'h1_vs_redteam_raw_disagreements': disagree,
    'spend_classification': {k: list(v) for k, v in spend.items()},
    'fuzz': dict(stats, scripts=N, seed=401, parsers_agree=True),
    'fixtures': fx,
    'turn64_schedules_replayed': sched,
    'z3': z3_check(),
    'z3_version': z3.get_version_string(),
    'vector_sha256': hashlib.sha256(b''.join(V[n][0] for n in sorted(V))).hexdigest(),
    'scope': 'Consensus model over scriptPubKey bytes plus a modeled tapscript PQ-check outcome. No bitcoind and no mainnet census. Keys exposed only by earlier spends (reused P2PKH, P2WPKH, P2SH, P2WSH or revealed P2TR leaves) are invisible to a prevout classifier and stay out of scope.',
}
print(json.dumps(receipt, indent=1))
print('[H1] Turn 65 forms flagged %d/8; template misses %s; disagreements vs raw %s' % (
    sum(classify(V[n][0])[0] for n in EIGHT), misses, disagree))
print('[H2] ' + json.dumps(fx))
print('[PASS] SIT-BIP-0401: H1 classifier, dual-parser fuzz, H2 fixtures, Turn 64 replay, Z3 readings')
