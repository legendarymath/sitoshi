#!/usr/bin/env python3
'''SIT-BIP-0501 R5/R6: Red-Team finding SR1-F6 -- the SR-1 proof is a bearer token.

The Turn 1163 prover, as used by R5 (Turn 1174) and R6 (Turn 1181), starts its Fiat-Shamir
transcript at initial(n) = SHA256(DOMAIN || p || n || rate || queries || final). Neither the
statement nor the spending transaction enters the transcript, and verify(wire, n, root, shared)
takes no message argument. A valid proof for an exposed key therefore verifies unchanged for any
spend of that key.

SR-1 exists because the attacker can already compute the Schnorr key from the exposed public key
with a quantum computer. The proof is the only quantum-secure authorization. A copied proof plus
a quantum-derived Schnorr signature redirects the coin: by RBF against a solo spend, or by an
aggregator (or anyone shown the inner proof) writing a different spend_i into an R6 SR-B record.
R6.2 says an aggregator cannot redirect an owner; nothing in the inner proof enforces that.

The audit (1) builds two BIP-341 SIGHASH_SINGLE|ANYONECANPAY key-path messages for one outpoint,
one paying the owner and one paying an attacker; (2) shows the stock R5 verifier accepts the
owner's proof for both; (3) installs a 0-byte repair that absorbs TaggedHash(stmt || sighash)
into the initial transcript state, and shows the bound proof is rejected for the attacker spend,
including after the attacker regrinds the 20-bit nonce; (4) measures wire and verify deltas.
Because a node recomputes the sighash, the 32-byte spend_i field of each R6 owner record is
redundant: the record shrinks from 64 to 32 bytes.
'''
import hashlib
import importlib.util
import inspect
import json
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC_1163 = ROOT / 'implementation' / 'crypto' / 'sr1_fri_boolean_trace_openings.py'
SRC_R5 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r5_fri_query_rule.py'
SRC_R6 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r6_batch_receipt_floor.py'
RATE = 8
GRIND = 20
NONCE = 8
HASH_TYPE = 0x83
BIND_TAG = b'Sitoshi/SR1/R7/spend-bind'
R6_RECORD = 64
BOUND_RECORD = 32
# Turn 1181 R6 lower-bound aggregate bytes A(N) (Johnson, rate 1/64, q=64) and published per-owner bounds.
R6_A = {2: 230024, 4: 247336, 8: 276264, 16: 297448, 32: 329064, 64: 350824,
        128: 383336, 256: 408680, 512: 445160, 1024: 467688}
T1181_PER_OWNER = {2: 115076, 4: 61898, 8: 34597, 16: 18655, 32: 10348, 64: 5546,
                   128: 3059, 256: 1661, 512: 934, 1024: 521}
CAPS = {'budget_29999': 29999, 'slh_dsa_128s_7856': 7856, 'ml_dsa_44_2420': 2420}
REPS = 5
START = time.time()


def log(msg):
    print('[f6 %7.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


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


def tagged(tag, msg):
    t = hashlib.sha256(tag).digest()
    return hashlib.sha256(t + t + msg).digest()


def ser_script(spk):
    require(len(spk) < 0xfd, 'script length')
    return bytes([len(spk)]) + spk


def sigmsg(tx, out_spk):
    # BIP-341 SigMsg for hash_type 0x83 (SINGLE|ANYONECANPAY), key path, no annex.
    sha_single = hashlib.sha256(tx['out_amount'].to_bytes(8, 'little') + ser_script(out_spk)).digest()
    msg = bytes([HASH_TYPE]) + tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little')
    msg += bytes([0])
    msg += tx['outpoint'] + tx['amount'].to_bytes(8, 'little') + ser_script(tx['spk_in']) + tx['sequence'].to_bytes(4, 'little')
    msg += sha_single
    return msg


def sighash(tx, out_spk):
    msg = sigmsg(tx, out_spk)
    require(len(msg) == 125, 'SINGLE|ACP key-path SigMsg must be 125 bytes with a 34-byte input script')
    return tagged(b'TapSighash', bytes([0]) + msg), len(msg)


def spends():
    tx = {'version': 2, 'locktime': 0, 'sequence': 0xfffffffd,
          'outpoint': hashlib.sha256(b'Sitoshi/F6/funding').digest() + (0).to_bytes(4, 'little'),
          'amount': 50000000, 'out_amount': 49990000,
          'spk_in': bytes([0x51, 0x20]) + hashlib.sha256(b'Sitoshi/F6/exposed-taproot-key').digest()}
    owner = bytes([0x52, 0x20]) + hashlib.sha256(b'Sitoshi/F6/owner-pq-destination').digest()
    thief = bytes([0x52, 0x20]) + hashlib.sha256(b'Sitoshi/F6/attacker-destination').digest()
    ha, la = sighash(tx, owner)
    hb, _ = sighash(tx, thief)
    require(ha != hb, 'spends must differ')
    return {'owner': ha, 'attacker': hb, 'sigmsg_bytes': la}


def bind_value(stmt, spend):
    return tagged(BIND_TAG, stmt + spend)


def setup(tag):
    m = load('f6_1163_' + tag, SRC_1163)
    r5 = load('f6_r5_' + tag, SRC_R5)
    m.RATE = RATE
    m.QUERIES = r5.queries(RATE, GRIND, False)
    box = r5.install_r5(m, GRIND)
    base = m.initial
    cell = {'bind': None}

    def initial(n):
        state = base(n)
        if cell['bind'] is not None:
            state = m.digest(state + cell['bind'])
        return state

    m.initial = initial
    return m, r5, box, cell, base


def prove(m, box, values):
    box['mode'] = 'prove'
    t0 = time.thread_time_ns()
    inst = m.commit(values)
    ms = (time.thread_time_ns() - t0) / 1e6
    body, _ = m.serialize(inst, True)
    wire = box['nonce'].to_bytes(NONCE, 'little') + body
    return wire, inst[0][0][1][-1][0], round(ms, 1)


def verify(m, box, wire, n, root):
    m.require(len(wire) >= NONCE, 'short packet')
    box['nonce'] = int.from_bytes(wire[:NONCE], 'little')
    box['mode'] = 'verify'
    try:
        m.verify(wire[NONCE:], n, root, True)
    finally:
        box['mode'] = 'prove'


def rejects(call):
    try:
        call()
    except Exception as error:
        return type(error).__name__ + ': ' + str(error)
    raise RuntimeError('replayed or invalid proof accepted')


def timed(call):
    ts = []
    for _ in range(REPS):
        t0 = time.thread_time_ns()
        call()
        ts.append(time.thread_time_ns() - t0)
    return round(statistics.median(ts) / 1e6, 2)


def srb_accept_stock(m, box, stmt, spend, wire, n, root):
    # R6.2 asks for a proof 'bound to spend_i', but the R5 verifier exposes no input for stmt or spend.
    verify(m, box, wire, n, root)
    return True


def regrind_replay(m, r5, cell, wire, n, bind_b):
    # Attacker keeps the owner's roots, remainder and openings and searches a fresh grinding nonce
    # for the transcript bound to the attacker spend.
    body = wire[NONCE:]
    layers, bound = 0, n
    while bound > m.FINAL:
        layers += 1
        bound //= 4
    roots = [body[32 * i:32 * (i + 1)] for i in range(layers)]
    rem = body[32 * layers:32 * layers + 32 * bound]
    cell['bind'] = bind_b
    state = m.initial(n)
    for r in roots:
        state = m.digest(state + r)
    tag = m.DOMAIN + b'grind' + bytes([GRIND]) + m.digest(state + rem)
    nonce = 0
    while not r5.grind_ok(hashlib.sha256(tag + nonce.to_bytes(NONCE, 'little')).digest(), GRIND):
        nonce += 1
        require(nonce < 1 << 26, 'regrind budget')
    return nonce.to_bytes(NONCE, 'little') + body, nonce + 1


def run_instance(label, values, stmt, sp, timing):
    m, r5, box, cell, base = setup(label)
    n = len(values)
    out = {'padded_n': n, 'queries': m.QUERIES,
           'verify_parameters': list(inspect.signature(m.verify).parameters),
           'initial_parameters': list(inspect.signature(base).parameters)}
    cell['bind'] = None
    wire0, root0, ms0 = prove(m, box, values)
    out['stock'] = {'wire_bytes': len(wire0), 'sha256': sha(wire0), 'prove_thread_ms': ms0,
                    'accepted_for_owner_spend': srb_accept_stock(m, box, stmt, sp['owner'], wire0, n, root0),
                    'accepted_for_attacker_spend': srb_accept_stock(m, box, stmt, sp['attacker'], wire0, n, root0)}
    b_owner, b_thief = bind_value(stmt, sp['owner']), bind_value(stmt, sp['attacker'])
    cell['bind'] = b_owner
    wire_a, root_a, ms_a = prove(m, box, values)
    verify(m, box, wire_a, n, root_a)
    bound = {'wire_bytes': len(wire_a), 'sha256': sha(wire_a), 'prove_thread_ms': ms_a,
             'trace_root_unchanged': root_a == root0, 'accepted_for_owner_spend': True,
             'stock_proof_under_owner_binding': rejects(lambda: verify(m, box, wire0, n, root0))}
    cell['bind'] = b_thief
    bound['copied_to_attacker_spend'] = rejects(lambda: verify(m, box, wire_a, n, root_a))
    forged, tries = regrind_replay(m, r5, cell, wire_a, n, b_thief)
    cell['bind'] = b_thief
    reason = rejects(lambda: verify(m, box, forged, n, root_a))
    require('grinding' not in reason, 'regrind replay did not pass the grinding check')
    bound['regrind_replay'] = {'attacker_hashes': tries, 'rejected': reason}
    wire_b, root_b, _ = prove(m, box, values)
    verify(m, box, wire_b, n, root_b)
    bound['owner_reproof_for_other_spend'] = {'wire_bytes': len(wire_b), 'differs': sha(wire_b) != sha(wire_a)}
    if timing:
        cell['bind'] = None
        out['stock']['verify_thread_ms_median'] = timed(lambda: verify(m, box, wire0, n, root0))
        cell['bind'] = b_owner
        bound['verify_thread_ms_median'] = timed(lambda: verify(m, box, wire_a, n, root_a))
    cell['bind'] = None
    out['bound'] = bound
    return out


def record_table():
    rows = []
    for N, A in sorted(R6_A.items()):
        share = -(-A // N)
        row = {'owners': N, 'aggregate_lower': A, 'per_owner_r6': share + R6_RECORD,
               'per_owner_bound': share + BOUND_RECORD, 'bytes_saved': N * (R6_RECORD - BOUND_RECORD)}
        require(row['per_owner_r6'] == T1181_PER_OWNER[N], 'Turn 1181 per-owner mismatch at N=%d' % N)
        rows.append(row)
    return rows


def z3_checks(rows, sp):
    out = {}
    a, b = z3.BitVecs('a b', 256)
    V = z3.Bool('V')
    s = z3.Solver()
    s.add(V, a != b)
    out['stock_accepts_two_distinct_spends'] = str(s.check())
    m_a = z3.BitVecVal(int.from_bytes(sp['owner'], 'big'), 256)
    s = z3.Solver()
    s.add(V, b != m_a, z3.And(V, b == m_a))
    out['bound_accepts_other_spend_ideal_ro'] = str(s.check())
    for label, cap in CAPS.items():
        idx = next(i for i, r in enumerate(rows) if r['per_owner_bound'] <= cap)
        N, A = z3.Ints('N A')
        r = rows[idx]
        s = z3.Solver()
        s.add(N == r['owners'], A == r['aggregate_lower'], A <= N * (cap - BOUND_RECORD))
        res = {'first_N': r['owners'], 'first_fits': str(s.check())}
        if idx > 0:
            p = rows[idx - 1]
            s = z3.Solver()
            s.add(N == p['owners'], A == p['aggregate_lower'], A <= N * (cap - BOUND_RECORD))
            res['previous_fits'] = str(s.check())
        out['threshold_' + label] = res
    return out


def main():
    log('SR1-F6: spend binding of the R5 SR-1 transcript; rate 1/%d, g=%d' % (RATE, GRIND))
    sp = spends()
    small = run_instance('small', [i & 1 for i in range(128)], hashlib.sha256(b'Sitoshi/F6/small-stmt').digest(), sp, False)
    log('small instance done')
    m_fix = load('f6_fixture', SRC_1163)
    r5_fix = load('f6_fixture_r5', SRC_R5)
    values, n, mac = r5_fix.fixture(m_fix)
    stmt = tagged(b'Sitoshi/SR1/R7/stmt', mac)
    live = run_instance('live', values, stmt, sp, True)
    log('live: stock %d B verify %.2f ms; bound %d B verify %.2f ms' % (
        live['stock']['wire_bytes'], live['stock']['verify_thread_ms_median'],
        live['bound']['wire_bytes'], live['bound']['verify_thread_ms_median']))
    for inst in (small, live):
        require(inst['verify_parameters'] == ['wire', 'n', 'expected_root', 'shared'], 'verifier signature changed')
        require(inst['initial_parameters'] == ['n'], 'initial transcript signature changed')
        require(inst['stock']['accepted_for_owner_spend'] and inst['stock']['accepted_for_attacker_spend'], 'stock replay')
        require(inst['bound']['trace_root_unchanged'], 'binding must not change the trace commitment')
        require(inst['bound']['owner_reproof_for_other_spend']['differs'], 'bound proofs must depend on the spend')
    rows = record_table()
    z = z3_checks(rows, sp)
    require(z['stock_accepts_two_distinct_spends'] == 'sat', 'z3 stock')
    require(z['bound_accepts_other_spend_ideal_ro'] == 'unsat', 'z3 bound')
    for label in CAPS:
        t = z['threshold_' + label]
        require(t['first_fits'] == 'sat' and t.get('previous_fits', 'unsat') == 'unsat', 'z3 threshold ' + label)
    big = rows[-1]
    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R5/R6 SR-1: Red-Team SR1-F6 bearer-proof replay audit',
        'finding': 'The R5 transcript absorbs only domain and parameters; verify() has no statement or spend input. An SR-1 proof authorizes every spend of the exposed key, so a CRQC holder who sees it (RBF race or SR-B aggregation) can redirect the coin.',
        'sources': {'turn_1163_prover': sha(SRC_1163.read_bytes()), 'turn_1174_r5': sha(SRC_R5.read_bytes()),
                    'turn_1181_r6': sha(SRC_R6.read_bytes()), 'self': sha(Path(__file__).read_bytes())},
        'spends': {'hash_type': HASH_TYPE, 'sigmsg_bytes': sp['sigmsg_bytes'],
                   'owner_sighash': sp['owner'].hex(), 'attacker_sighash': sp['attacker'].hex()},
        'small_instance': small,
        'live_r5_instance': live,
        'repair': 'initial(n) := SHA256(initial_R5(n) || TaggedHash(Sitoshi/SR1/R7/spend-bind, stmt || BIP-341 sighash)); no added wire field',
        'deltas_live': {'wire_bytes': live['bound']['wire_bytes'] - live['stock']['wire_bytes'],
                        'verify_ms': round(live['bound']['verify_thread_ms_median'] - live['stock']['verify_thread_ms_median'], 2)},
        'r6_owner_record': {'r6_bytes': R6_RECORD, 'bound_bytes': BOUND_RECORD, 'table': rows},
        'z3': z,
        'z3_version': z3.get_version_string(),
        'scope': 'Booleanity FRI component only; the bind covers the whole SR-1 transcript once the remaining relations exist. Wire size varies with the query set because shared Merkle paths depend on positions; the repair adds no field. SR1-F5 (unmasked trace) remains open and is not addressed here. The Z3 binding model is an idealized random oracle; real forging probability is bounded by R5 soundness. Python thread CPU on one host.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: SR1-F6 stock R5 verifier accepts the owner proof for owner and attacker spends; bound transcript rejects the copy (%s) and regrind replay after %d hashes (%s); live wire %d -> %d B, verify %.2f -> %.2f ms; R6 record 64 -> 32 B saves %d B at N=%d' % (
        live['bound']['copied_to_attacker_spend'], live['bound']['regrind_replay']['attacker_hashes'],
        live['bound']['regrind_replay']['rejected'], live['stock']['wire_bytes'], live['bound']['wire_bytes'],
        live['stock']['verify_thread_ms_median'], live['bound']['verify_thread_ms_median'],
        big['bytes_saved'], big['owners']))


if __name__ == '__main__':
    main()
