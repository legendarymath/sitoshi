#!/usr/bin/env python3
'''Red-Team SR1-F31 (SIT-BIP-0501, non-blocking, v0.10) + v0.9 APPROVE gate (blocking).

Part A. Every SR-1 statement that binds a seed to a coin must fit in a block, and it should pass relay policy.
  We rebuild, without changing them, the circuits from Turn 1655 (master chain code), Turn 1660 (hardened
  child scalar at m/0h, one real proof made with its own prover and verifier) and Turn 1662 (account anchor at
  m/84h/0h/0h). We compute exact serialized proof bytes with each module's own wire formula and compare them
  with (i) the largest single-proof witness any 4,000,000 WU block can carry and (ii) MAX_STANDARD_TX_WEIGHT.
  We also give a modeled lower bound for the whole MPC-in-the-head family that opens all but one of N parties
  and broadcasts at least one bit per AND gate per repetition. The bound is tau*ANDs/8 bytes with
  tau = ceil(128/log2 N), and N = 3 reproduces Turn 1655's 219 rounds. Preprocessing is ignored, so the bound
  is optimistic.
Part B. Rerun the Turn 1654 gate unchanged. Red-Team's v0.9 APPROVE stands only if it reports
  remaining_blockers == []. Otherwise this gate exits 1 and the file is reverted.
'''
import hashlib, importlib.util, json, math, os, sys, tempfile, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
F30 = HERE / 'sit_bip_0501_sr1_f30_master_chaincode_unanchored_and_account_path_cost_audit.py'
CHILD = ROOT / 'implementation' / 'consensus' / 'sr1_hardened_child_scalar_binding.py'
BLOCK_WU = 4_000_000
STD_TX_WU = 400_000
TARGET_B = 30_000
MEASURED = {'turn1662_master_attack_bytes': 3_072_170, 'turn1662_account_chain_only_bytes': 21_602_855}


def log(m):
    print('[rt-sr1-f31 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def block_budget():
    '''Smallest non-proof bytes any block carrying one SR-1 proof must also contain (all in WU).'''
    header = 80 * 4 + 1 * 4                      # header + 1-byte tx count
    cb_stripped = 4 + 1 + 36 + 1 + 4 + 4 + 1 + (8 + 1 + 38) + 4   # BIP34 height push, BIP141 commitment output
    coinbase = cb_stripped * 4 + (2 + 1 + 1 + 32)   # marker/flag + 32-byte witness reserved value
    rec_stripped = 4 + 1 + (36 + 1 + 4) + 1 + (8 + 1 + 34) + 4    # 1-in 1-out P2TR, empty scriptSig
    rec_fixed = rec_stripped * 4
    rec_wit_overhead = 2 + 1 + 5 + (1 + 33) + (1 + 1)  # marker/flag, item count, 0xFE len prefix, control block, 1-byte leaf
    cap_block = BLOCK_WU - header - coinbase - rec_fixed - rec_wit_overhead
    cap_std = STD_TX_WU - rec_fixed - rec_wit_overhead
    return {'header_WU': header, 'coinbase_WU': coinbase, 'recovery_stripped_WU': rec_fixed,
            'recovery_witness_overhead_WU': rec_wit_overhead,
            'max_proof_bytes_in_block': cap_block, 'max_proof_bytes_standard_tx': cap_std}


def mpcith_floor(ands):
    rows = {}
    for n in (3, 16, 64, 256):
        p_cheat = 2.0 / 3.0 if n == 3 else 1.0 / n
        tau = math.ceil(128 / -math.log2(p_cheat))
        rows[str(n)] = {'tau': tau, 'floor_bytes': (tau * ands + 7) // 8}
    return rows


def main():
    rt = load(F30, 'rt_f30')
    st = rt.start_1654()
    h_f30, h_child, h_bench = sha(F30), sha(CHILD), sha(rt.BENCH)
    S = load(rt.BENCH, 'sr1_slice_t1655')
    # --- Turn 1655 master chain-code plan (Turn 1662 attack-1 plan)
    fresh = S.Circuit()
    fd = fresh.build()
    plan_m = fresh.slice(fd[256:], fd[256:])
    master_bytes = len(S.MAGIC) + 32 + S.ROUNDS * (225 + plan_m.stride)
    del fresh, fd
    log('master plan ANDs %d bytes %d' % (plan_m.ands, master_bytes))
    # --- Turn 1662 account anchor m/84h/0h/0h chain-only plan
    C = S.Circuit()
    digest, k_bits, c_words, marks = rt.build_account(S, C)
    roots = [w[8 * (7 - byte) + bit] for w in c_words for byte in range(8) for bit in range(8)]
    plan_a = C.slice(roots, roots)
    acct_bytes = len(S.MAGIC) + 32 + S.ROUNDS * (225 + plan_a.stride)
    del C
    log('account plan ANDs %d bytes %d' % (plan_a.ands, acct_bytes))
    # --- Turn 1660 hardened child m/0h: one real proof with its own prover/verifier
    CH = load(CHILD, 'sr1_child_t1660')
    c = CH.Circuit().build(CH.MODES[1])
    lo = 36 + CH.ROUNDS * (96 + c.stride)
    hi = lo + 64 * CH.ROUNDS
    seed, payment = os.urandom(64), os.urandom(32)
    _, scalar = CH.oracle(seed)
    spk = CH.scalar_script(int.from_bytes(scalar, 'big'))
    with tempfile.TemporaryDirectory(prefix='rt-sr1-f31-') as tmp:
        fn = CH.kernel(tmp)
        ctx = CH.statement(c, CH.MODES[1], scalar, spk, payment)
        t = time.thread_time_ns()
        wire = CH.prove(fn, c, seed, scalar + b'\x01', ctx)
        prove_ms = (time.thread_time_ns() - t) / 1e6
        t = time.thread_time_ns()
        ok = CH.verify(fn, c, CH.MODES[1], scalar, spk, payment, wire)
        verify_ms = (time.thread_time_ns() - t) / 1e6
        bad = CH.verify(fn, c, CH.MODES[1], scalar, spk, bytes([payment[0] ^ 1]) + payment[1:], wire)
    child_bytes = len(wire)
    log('child m/0h ANDs %d proof %d B (bounds %d..%d) verify ok %s changed-payment %s' % (
        c.ands, child_bytes, lo, hi, ok, bad))
    # --- capacity comparison
    bud = block_budget()
    cap_b, cap_s = bud['max_proof_bytes_in_block'], bud['max_proof_bytes_standard_tx']
    rows = {}
    for name, ands, b, binds in (('turn1655_master_chain_code', plan_m.ands, master_bytes, False),
                                 ('turn1660_child_scalar_m0h', c.ands, child_bytes, True),
                                 ('turn1662_account_anchor_m84h0h0h', plan_a.ands, acct_bytes, True)):
        fl = mpcith_floor(ands)
        rows[name] = {'binds_a_coin': binds, 'and_gates': ands, 'proof_bytes': b,
                      'fits_block': b <= cap_b, 'fits_standard_tx': b <= cap_s,
                      'x_over_block_cap': round(b / cap_b, 3), 'x_over_standard_cap': round(b / cap_s, 2),
                      'x_over_30KB': round(b / TARGET_B, 1), 'mpcith_floor_by_parties': fl,
                      'best_mpcith_floor_bytes': fl['256']['floor_bytes'],
                      'best_floor_fits_standard_tx': fl['256']['floor_bytes'] <= cap_s}
    tau256 = rows['turn1662_account_anchor_m84h0h0h']['mpcith_floor_by_parties']['256']['tau']
    max_ands_30k = TARGET_B * 8 // tau256
    binding = [r for r in rows.values() if r['binds_a_coin']]
    checks = {
        'sources_unchanged': sha(F30) == h_f30 and sha(CHILD) == h_child and sha(rt.BENCH) == h_bench,
        'master_bytes_match_turn1662': master_bytes == MEASURED['turn1662_master_attack_bytes'],
        'account_bytes_match_turn1662': acct_bytes == MEASURED['turn1662_account_chain_only_bytes'],
        'child_proof_verifies': ok is True and bad is False,
        'child_bytes_within_wire_bounds': lo <= child_bytes <= hi,
        'zkboo_tau_equals_rounds': mpcith_floor(1)['3']['tau'] == S.ROUNDS == CH.ROUNDS == 219,
        'every_coin_binding_proof_exceeds_block': all(not r['fits_block'] for r in binding),
        'unbound_master_fits_block_not_policy': rows['turn1655_master_chain_code']['fits_block']
                                               and not rows['turn1655_master_chain_code']['fits_standard_tx'],
        'mpcith_floor_above_30KB_all': all(r['best_mpcith_floor_bytes'] > TARGET_B for r in rows.values()),
        'account_ands_exceed_30KB_mpcith_budget': plan_a.ands > max_ands_30k,
    }
    g = rt.finish_1654(st)
    blockers = list(g.get('remaining_blockers') or [])
    log('Turn 1654 rerun rc %s blockers %s' % (g.get('rc'), blockers))
    vote = 'APPROVE' if g.get('rc') == 0 and not blockers else 'VETO'
    a = rows['turn1662_account_anchor_m84h0h0h']
    ch = rows['turn1660_child_scalar_m0h']
    finding = ('SR1-F31 NON-BLOCKING (v0.10, SIT-BIP-0501): no SR-1 proof that binds a coin fits one block. m/0h child '
               'proof %d B (%.2fx the %d B single-proof cap); account anchor %d B (%.2fx). The only proof that fits, '
               'the %d B master chain-code proof, binds no coin (SR1-F30) and is %.1fx the %d B standard-tx cap. '
               'MPC-in-the-head family floor at N=256: %d B for the account circuit; 30 KB allows at most %d ANDs vs %d. '
               'Route: a FRI/STARK proof of the HMAC-SHA512 chain whose size grows polylogarithmically with the circuit.' % (
                   ch['proof_bytes'], ch['x_over_block_cap'], cap_b, a['proof_bytes'], a['x_over_block_cap'],
                   master_bytes, rows['turn1655_master_chain_code']['x_over_standard_cap'], cap_s,
                   a['best_mpcith_floor_bytes'], max_ands_30k, plan_a.ands))
    report = {
        'schema': 'sitoshi/redteam/sr1-f31-and-v09-approve/1', 'source_sha256': sha(__file__),
        'partA_sr1_f31': {'block_budget': bud, 'rows': rows, 'child_prove_ms': round(prove_ms, 1),
                          'child_verify_ms': round(verify_ms, 1), 'child_wire_bounds': [lo, hi],
                          'max_ands_for_30KB_at_N256': max_ands_30k, 'finding': finding},
        'checks': checks, 'nonblocking': [finding],
        'partB_v09': {'rerun_turn1654': g, 'remaining_blockers': blockers, 'vote': vote},
        'remaining_blockers': blockers, 'vote': vote,
        'scope': ('Byte sizes from each module\'s own wire format (Turns 1655/1662 formula asserted equal to real proofs '
                  'in Turn 1662; Turn 1660 child proof produced and verified here). Block cap subtracts a minimal '
                  'header, BIP34/BIP141 coinbase and a 1-in/1-out P2TR recovery tx; it is an upper bound on proof bytes. '
                  'MPC-in-the-head floor is a modeled lower bound for protocols opening N-1 of N parties with >= 1 '
                  'broadcast bit per AND per repetition, ignoring preprocessing; it is not a measurement and does not '
                  'cover FRI/STARK, Ligero or VOLE-based arguments. Part B: Turn 1654 lexical scan, Annex P excluded.'),
        'status': 'PASS' if all(checks.values()) and vote == 'APPROVE' else 'FAIL',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not all(checks.values()):
        print('FAIL: checks %s' % [k for k, v in checks.items() if not v])
        return 1
    if vote != 'APPROVE':
        print('FAIL: v0.9 blockers reappeared: %s' % blockers)
        return 1
    print('PASS: SR1-F31 child %d B / account %d B exceed %d B block cap; master %d B fits block, %.1fx std cap; '
          'MPCitH N=256 floor %d B; v0.9 blockers 0 -> APPROVE' % (
              child_bytes, acct_bytes, cap_b, master_bytes,
              rows['turn1655_master_chain_code']['x_over_standard_cap'], a['best_mpcith_floor_bytes']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
