#!/usr/bin/env python3
'''SIT-BIP-0501 R8 (SR-1H): anchor the SR-1 recovery statement at the LAST hardened BIP-32 step.

Problem (Red-Team SR1-F30 / SR1-F31). A proof of the master chain code binds no coin (F30). Anchoring the
account chain code at m/84h/0h/0h binds the coin, but the proof then runs the whole seed->account chain:
21,602,855 B, which exceeds the single-proof block cap (F31).

R8 statement. Let h be the last hardened step on the coin path (m/84h/0h/0h for BIP-84 account 0), with
parent (k_par, c_par). The claimant publishes k_par, I_L and c_h and proves only
    exists c_par (32 B):  HMAC-SHA512(c_par, 0x00 || ser256(k_par) || ser32(i_h)) = I_L || c_h
with Fiat-Shamir bound to the spending sighash. Nodes check natively, outside the proof:
    I_L < n,  K_h = (k_par + I_L mod n) G,  CKDpub(K_h, c_h, suffix) = key committed by the spent output.
Revealing k_par exposes no other key, because every child of the parent, hardened or not, also needs c_par,
and no account xpub contains c_par. An xpub holder with a quantum computer learns k_h but must still invert
HMAC-SHA512 to find c_par.

This file (no new cryptography, unchanged teammate code):
  1. builds the R8 circuit with Turn 1655's Circuit class, with k_par folded in as constants. A line-for-line
     copy of Turn 1662's hmac_secret_key adds per-compression marks, and is asserted gate-identical to the
     original on fixture 0;
  2. evaluates it bit for bit against Python hmac on 4 fixtures;
  3. counts exact AND gates with Red-Team's mark() for the full output, the I_L-only slice, and R8.b (the two
     HMAC midstates as witness: a weaker assumption, listed for red-team review only);
  4. prices each variant with the SR-1 wire formula (asserted to reproduce Turn 1655's 3,072,170 B) and with
     F31's own MPC-in-the-head floor, against F31's own block and standard-transaction caps;
  5. checks the statement: BIP-32 reference agreement, public coin re-derivation, 3 negative cases, and the
     contrast that a NON-hardened anchor can be computed by any xpub holder.
'''
import hashlib, hmac, importlib.util, json, math, sys, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BENCH = ROOT / 'implementation' / 'consensus' / 'sr1_chaincode_dependency_slice.py'
F30 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_sr1_f30_master_chaincode_unanchored_and_account_path_cost_audit.py'
F31 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_sr1_f31_anchored_proof_block_capacity_and_v09_approve_gate.py'
FIXTURES = 4
T1655_CHAIN_CODE_ANDS = 110420
T1655_CHAIN_CODE_BYTES = 3072170
T1662_ACCOUNT_ANCHOR_BYTES = 21602855
SECRET_WIRES = [[2 + 64 * j + 8 * (7 - i // 8) + i % 8 for i in range(64)] for j in range(4)]
RULES = {
    'R8.1 statement': ('Anchor at the last hardened step h of the coin path. Public: k_par (32 B), I_L (32 B), '
                       'c_h (32 B), i_h (4 B), non-hardened suffix (4 B per step). Proof: exists c_par with '
                       'HMAC-SHA512(c_par, 0x00||ser256(k_par)||ser32(i_h)) = I_L||c_h, Fiat-Shamir bound to the '
                       'BIP-341 sighash of the spending input.'),
    'R8.2 native checks': ('I_L < n; k_par + I_L mod n != 0; K_h = (k_par + I_L)G; derive suffix keys with CKDpub '
                           'from (K_h, c_h); final key must equal the key committed by the spent output.'),
    'R8.3 witness': '[sr1h_proof, k_par||I_L||c_h (96 B), i_h||suffix (4 + 4s B)]: 100 + 4s public bytes per proof.',
    'R8.4 no non-hardened anchors': ('A statement whose secret is a chain code derivable from any exported xpub '
                                     'is rejected; see contrast_nonhardened_forgeable.'),
    'R8.b (red-team candidate, not adopted)': ('Witness the two HMAC midstates instead of c_par. This removes 2 of '
                                               '4 compressions but relies on free-start preimage resistance of the '
                                               'SHA-512 compression function, a weaker assumption than HMAC '
                                               'preimage resistance.')}


def log(m):
    print('[r8-sr1h %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def sha512_tables(S):
    primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
    initial = [S.word(math.isqrt(p << 128)) for p in primes[:8]]
    constants = [S.word(S.cube_root(p << 192)) for p in primes]
    tail = S.words(bytes([0x80]) + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    return initial, constants, tail


def hop_circuit(S, rt, C, k_par, index, initial, constants, tail):
    '''Line-for-line copy of Turn 1662 hmac_secret_key, plus a gate-count mark after each compression.'''
    kbits = [(k_par >> i) & 1 for i in range(256)]
    marks = []

    def padblock(p):
        pw = S.word(int.from_bytes(bytes([p]) * 8, 'big'))
        return [C.xor(w, pw) for w in SECRET_WIRES] + [list(pw) for _ in range(12)]
    ist = C.compress(initial, padblock(0x36), constants)
    marks.append(len(C.gates))
    ost = C.compress(initial, padblock(0x5c), constants)
    marks.append(len(C.gates))
    msg = [rt.const_byte(0)] + [kbits[8 * (31 - m):8 * (31 - m) + 8] for m in range(32)]
    msg += [rt.const_byte(b) for b in index.to_bytes(4, 'big')]
    pad = bytes([0x80]) + bytes(128 - 37 - 1 - 16) + ((128 + 37) * 8).to_bytes(16, 'big')
    msg += [rt.const_byte(b) for b in pad]
    assert len(msg) == 128
    inner = C.compress(ist, rt.pack_words(msg), constants)
    marks.append(len(C.gates))
    out = C.compress(ost, inner + tail, constants)
    marks.append(len(C.gates))
    return out, marks, kbits


def evaluate(S, C, out, key):
    F = S.FIRST_GATE
    v = bytearray(F + len(C.gates))
    v[1] = 1
    inp = key + bytes(64 - len(key))
    for b in range(64):
        for t in range(8):
            v[2 + 8 * b + t] = (inp[b] >> t) & 1
    for i, (kd, a, b) in enumerate(C.gates):
        v[F + i] = (v[a] & v[b]) if kd else (v[a] ^ v[b])
    return bytes(sum(v[out[j][8 * (7 - q) + t]] << t for t in range(8)) for j in range(8) for q in range(8))


def and_split(S, rt, C, roots, marks):
    ands, mk = rt.mark(S, C.gates, roots)
    F = S.FIRST_GATE
    bounds = [0] + marks
    parts = [sum(C.gates[i][0] for i in range(lo, hi) if mk[F + i]) for lo, hi in zip(bounds, bounds[1:])]
    assert sum(parts) == ands and marks[-1] == len(C.gates)
    return ands, parts


def wire_bytes(S, ands):
    return len(S.MAGIC) + 32 + S.ROUNDS * (225 + (ands + 7) // 8)


def main():
    S = load(BENCH, 'sr1_bench_t1655')
    rt = load(F30, 'rt_f30')
    r31 = load(F31, 'rt_f31')
    hashes = {'bench_t1655': sha(BENCH), 'redteam_f30': sha(F30), 'redteam_f31': sha(F31)}
    N, HARD = rt.N, rt.HARD
    initial, constants, tail = sha512_tables(S)
    checks = {'wire_formula_reproduces_t1655': wire_bytes(S, T1655_CHAIN_CODE_ANDS) == T1655_CHAIN_CODE_BYTES}
    rem = T1662_ACCOUNT_ANCHOR_BYTES - len(S.MAGIC) - 32
    checks['t1662_account_bytes_fit_wire_formula'] = rem % S.ROUNDS == 0
    acct_stride = rem // S.ROUNDS - 225
    acct_ands = (8 * acct_stride - 7, 8 * acct_stride)
    neg = {'wrong_c_par_output_differs': 0, 'flipped_I_L_coin_differs': 0, 'other_account_proof_coin_differs': 0}
    contrast = xpub_clean = 0
    rows = []
    for n in range(FIXTURES):
        seed = hashlib.sha512(b'Sitoshi/SR1H/R8/fixture/%d' % n).digest()
        k, c = rt.master(seed)
        k84, c84 = rt.ckd_priv(k, c, HARD + 84)
        k_par, c_par = rt.ckd_priv(k84, c84, HARD + 0)
        k_acct, c_acct = rt.ckd_priv(k_par, c_par, HARD + 0)
        child = HARD + 0
        I = hmac.digest(c_par, bytes([0]) + k_par.to_bytes(32, 'big') + child.to_bytes(4, 'big'), 'sha512')
        I_L = int.from_bytes(I[:32], 'big')
        C = S.Circuit()
        out, marks, kbits = hop_circuit(S, rt, C, k_par, child, initial, constants, tail)
        if n == 0:
            C2 = S.Circuit()
            out2 = rt.hmac_secret_key(S, C2, SECRET_WIRES, kbits, child, initial, constants, tail)
            checks['copy_gate_identical_to_t1662_hmac'] = (C2.gates == C.gates and out2 == out)
            del C2
        circ = evaluate(S, C, out, c_par)
        bad = bytearray(c_par)
        bad[(7 * n) % 32] ^= 1 << (n % 8)
        if evaluate(S, C, out, bytes(bad)) != I:
            neg['wrong_c_par_output_differs'] += 1
        K_pub = rt.pmul(k_acct)
        coin_ref = rt.anchor(K_pub, c_acct)
        K_h = rt.pmul((k_par + I_L) % N)
        coin = rt.anchor(K_h, I[32:])
        if rt.anchor(rt.pmul((k_par + (I_L ^ 1)) % N), I[32:]) != coin_ref:
            neg['flipped_I_L_coin_differs'] += 1
        I1 = hmac.digest(c_par, bytes([0]) + k_par.to_bytes(32, 'big') + (HARD + 1).to_bytes(4, 'big'), 'sha512')
        if rt.anchor(rt.pmul((k_par + int.from_bytes(I1[:32], 'big')) % N), I1[32:]) != coin_ref:
            neg['other_account_proof_coin_differs'] += 1
        I_nh = hmac.digest(c_acct, rt.serp(K_pub) + (0).to_bytes(4, 'big'), 'sha512')
        k0, c0 = rt.ckd_priv(k_acct, c_acct, 0)
        if I_nh[32:] == c0 and (int.from_bytes(I_nh[:32], 'big') + k_acct) % N == k0:
            contrast += 1
        xpub_body = (bytes.fromhex('04b24746') + bytes([3]) + bytes(4) + child.to_bytes(4, 'big')
                     + c_acct + rt.serp(K_pub))
        if c_par not in xpub_body:
            xpub_clean += 1
        roots_full = [w for word in out for w in word]
        roots_il = [w for word in out[:4] for w in word]
        ands_full, parts = and_split(S, rt, C, roots_full, marks)
        ands_il, parts_il = and_split(S, rt, C, roots_il, marks)
        rows.append({'fixture': n, 'gates': len(C.gates), 'ands_unsliced': sum(g[0] for g in C.gates),
                     'ands_full_output': ands_full, 'ands_by_compression_ipad_opad_inner_outer': parts,
                     'ands_I_L_only': ands_il, 'ands_I_L_only_by_compression': parts_il,
                     'r8b_midstate_ands': parts[2] + parts[3],
                     'bip32_reference_ok': (k_acct, c_acct) == rt.account(seed),
                     'hop_relation_ok': (I_L + k_par) % N == k_acct and I[32:] == c_acct and I_L < N,
                     'circuit_matches_hmac': circ == I, 'public_coin_rederivation_ok': coin == coin_ref})
        log('fixture %d: gates %d ANDs full %d (%s) I_L-only %d circuit==hmac %s coin %s' % (
            n, len(C.gates), ands_full, parts, ands_il, circ == I, coin == coin_ref))
        del C
    for key in ('bip32_reference_ok', 'hop_relation_ok', 'circuit_matches_hmac', 'public_coin_rederivation_ok'):
        checks[key + '_all'] = all(r[key] for r in rows)
    for key, v in neg.items():
        checks[key + '_all'] = v == FIXTURES
    checks['contrast_nonhardened_forgeable_by_xpub_holder_all'] = contrast == FIXTURES
    checks['c_par_absent_from_account_xpub_all'] = xpub_clean == FIXTURES
    r8 = max(r['ands_full_output'] for r in rows)
    r8il = max(r['ands_I_L_only'] for r in rows)
    r8b = max(r['r8b_midstate_ands'] for r in rows)
    checks['r8_fewer_ands_than_t1662_account_anchor'] = r8 < acct_ands[0]
    checks['r8b_strictly_smaller_than_r8'] = r8b < r8
    bud = r31.block_budget()
    cap_b, cap_s = bud['max_proof_bytes_in_block'], bud['max_proof_bytes_standard_tx']
    variants = {}
    for name, ands in (('R8_full_hop', r8), ('R8_I_L_only_slice', r8il), ('R8b_midstate_witness_REDTEAM_ONLY', r8b)):
        b = wire_bytes(S, ands)
        fl = r31.mpcith_floor(ands)
        variants[name] = {
            'ands': ands, 'sr1_wire_bytes_N3': b, 'x_block_cap': round(b / cap_b, 4),
            'fits_block_N3_wire': b <= cap_b, 'fits_standard_tx_N3_wire': b <= cap_s,
            'vs_t1662_account_anchor_bytes': round(T1662_ACCOUNT_ANCHOR_BYTES / b, 3),
            'mpcith_floor': {k: dict(v, fits_block=v['floor_bytes'] <= cap_b, fits_standard_tx=v['floor_bytes'] <= cap_s)
                             for k, v in fl.items()}}
    report = {
        'spec': 'SIT-BIP-0501 R8 (SR-1H): last-hardened-hop anchor; answers Red-Team SR1-F30 and SR1-F31',
        'source_sha256': sha(__file__), 'inputs_sha256': hashes, 'rules': RULES,
        't1662_account_anchor': {'bytes': T1662_ACCOUNT_ANCHOR_BYTES, 'ands_range': acct_ands,
                                 'ands_over_r8': round(acct_ands[1] / r8, 3)},
        'block_budget_f31': bud, 'variants': variants, 'fixtures': rows, 'negatives': neg,
        'checks': checks,
        'scope': ('AND counts come from the real circuit (Turn 1655 Circuit class with constant folding). Byte '
                  'figures use the unchanged SR-1 wire formula and F31 modeled MPCitH floor; no new proof was '
                  'serialized and no FRI/STARK size is claimed. R8.b changes the hardness assumption and is listed '
                  'for Red-Team only. Wallets that exported an xpub ABOVE the anchor level must anchor one hardened '
                  'level higher.'),
        'status': 'PASS' if all(checks.values()) else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not all(checks.values()):
        print('FAIL: %s' % [k for k, v in checks.items() if not v])
        return 1
    v8, vb = variants['R8_full_hop'], variants['R8b_midstate_witness_REDTEAM_ONLY']
    print('PASS: R8 %d ANDs (account anchor %d-%d, %.2fx fewer); N=3 wire %d B (%.3fx block cap, fits %s); '
          'MPCitH floor N=16 %d B fits block %s, N=256 %d B fits std %s; R8.b %d ANDs, wire %d B fits block %s; '
          '4/4 fixtures bit-exact; %.1f s' % (
              r8, acct_ands[0], acct_ands[1], acct_ands[1] / r8, v8['sr1_wire_bytes_N3'], v8['x_block_cap'],
              v8['fits_block_N3_wire'], v8['mpcith_floor']['16']['floor_bytes'], v8['mpcith_floor']['16']['fits_block'],
              v8['mpcith_floor']['256']['floor_bytes'], v8['mpcith_floor']['256']['fits_standard_tx'],
              r8b, vb['sr1_wire_bytes_N3'], vb['fits_block_N3_wire'], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
