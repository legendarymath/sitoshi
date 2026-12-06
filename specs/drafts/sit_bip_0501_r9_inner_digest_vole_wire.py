#!/usr/bin/env python3
'''SIT-BIP-0501 R9 (SR-1H.V): disclosed inner HMAC digest + VOLE-in-the-head wire for the last-hardened-hop anchor.

Starting point (Turn 1684, R8). The claimant proves knowledge of c_par with
    HMAC-SHA512(c_par, 0x00||ser256(k_par)||ser32(i_h)) = I_L||c_h
at 214,729 ANDs. Under the unchanged SR-1 ZKBoo wire that is 5,927,711 B (1.48x the single-proof block cap), and
Red-Team F31's MPC-in-the-head floor at N=256 is 429,458 B, above the 399,580 B standard-tx proof cap.

R9 changes two things and no hardness assumption.
  R9.1 The claimant also publishes H_in = SHA512((c_par||0^96) xor ipad || msg), the inner HMAC digest. The
       outer compression then runs on a public message block, so its message schedule folds to constants. The
       relation is satisfiable exactly when R8's is, because H_in is fixed by c_par.
  R9.4 Wire: VOLE-in-the-head (FAEST-style QuickSilver over the Boolean circuit, lambda = 128). Each witness bit
       (one per AND output, plus 256 key bits) costs tau bits; everything else is a per-profile constant. The
       constant and the timing anchor come from real liboqs FAEST-128s / FAEST-128f signatures when available.

This file (no new cryptography, teammate code unmodified):
  1. builds the R9 circuit with Turn 1655's Circuit class (via R8's helpers), checks inner and outer outputs bit
     for bit against Python hmac on R8's 4 fixtures, and counts ANDs with Red-Team's mark();
  2. rebuilds R8 on the same fixtures and checks it reproduces Turn 1684's 214,729 ANDs;
  3. uses a pure-Python SHA-512 compression (self-tested against hashlib) to show (a) HMAC from midstates matches,
     (b) a tampered H_in cannot be satisfied with the true key, and (c) disclosing the midstates would let anyone
     derive sibling hardened accounts from the public k_par, so R9.3 forbids it;
  4. prices R8 and R9 under ZKBoo N=3, F31's N=256 floor, and the two VOLE profiles, against F31's block and
     standard-tx caps. Verify times for R9 are linear extrapolations from measured FAEST verify, not measurements.
'''
import hashlib, hmac, importlib.util, json, math, statistics, sys, time, warnings
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
R8_PATH = HERE / 'sit_bip_0501_r8_last_hardened_hop_anchor.py'
FIXTURES = 4
VERIFY_RUNS = 15
LAMBDA = 128
FAEST_L = 1600
FAEST_PROFILES = (('faest-128s', 11, 4506), ('faest-128f', 16, 5924))
T1684_R8_ANDS = 214729
M64 = (1 << 64) - 1
RULES = {
    'R9.1 statement': ('As R8, plus public H_in (64 B). Proof: exists c_par with H_in = SHA512(((c_par||0^96) xor ipad) || '
                       '0x00||ser256(k_par)||ser32(i_h)) and I_L||c_h = SHA512(((c_par||0^96) xor opad) || H_in), one '
                       'witness, Fiat-Shamir bound to the BIP-341 sighash of the spending input.'),
    'R9.2 disclosure safety': ('H_in is a deterministic function of c_par and a public message, like the already '
                               'public I. Sibling outputs HMAC(c_par, m) for other m stay pseudorandom under the '
                               'dual-PRF assumption on the SHA-512 compression function that HMAC security already '
                               'uses. Grover search for c_par against H_in costs the same 2^128 as against I.'),
    'R9.3 never disclose midstates': ('ist/ost, together with the public k_par, give every sibling hardened child; a '
                                      'witness or proof that reveals them is invalid (see midstate_leaks_sibling).'),
    'R9.4 wire': ('VOLE-in-the-head, lambda=128. Profile S: tau=11 (FAEST-128s VC shape). Profile F: tau=16 '
                  '(FAEST-128f shape). bytes = overhead_profile + ceil(tau*(ANDs+256)/8).'),
    'R9.5 verify charge (open)': ('Verifier work grows with tau*N*l. The consensus charged weight is max(wire bytes, '
                                  'native verify work normalised by the SIT-BIP-0002 R6.5 reference). The constant '
                                  'stays unset until a native verifier is measured.'),
    'R9.6 witness': '[sr1h_vole_proof, k_par||I_L||c_h||H_in (160 B), i_h||suffix (4 + 4s B)].'}


def log(m):
    print('[r9-sr1hv %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


PRIMES = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [math.isqrt(p << 128) & M64 for p in PRIMES[:8]]
KC = [icbrt(p << 192) & M64 for p in PRIMES]


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def compress(h, block):
    w = [int.from_bytes(block[8 * i:8 * i + 8], 'big') for i in range(16)]
    for t in range(16, 80):
        s0 = rotr(w[t - 15], 1) ^ rotr(w[t - 15], 8) ^ (w[t - 15] >> 7)
        s1 = rotr(w[t - 2], 19) ^ rotr(w[t - 2], 61) ^ (w[t - 2] >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & M64)
    a, b, c, d, e, f, g, hh = h
    for t in range(80):
        t1 = (hh + (rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)) + ((e & f) ^ (~e & g)) + KC[t] + w[t]) & M64
        t2 = ((rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))) & M64
        hh, g, f, e, d, c, b, a = g, f, e, (d + t1) & M64, c, b, a, (t1 + t2) & M64
    return [(x + y) & M64 for x, y in zip(h, [a, b, c, d, e, f, g, hh])]


def pad_block(data, prefix_len):
    assert len(data) <= 111
    blk = data + bytes([0x80]) + bytes(111 - len(data)) + ((prefix_len + len(data)) * 8).to_bytes(16, 'big')
    assert len(blk) == 128
    return blk


def words_bytes(h):
    return b''.join(x.to_bytes(8, 'big') for x in h)


def sha512_selftest():
    return all(words_bytes(compress(IV, pad_block(m, 0))) == hashlib.sha512(m).digest()
               for m in (b'', b'abc', bytes(range(111))))


def midstates(key):
    kb = key + bytes(128 - len(key))
    return compress(IV, bytes(b ^ 0x36 for b in kb)), compress(IV, bytes(b ^ 0x5c for b in kb))


def hmac_from_midstates(ist, ost, msg):
    h_in = words_bytes(compress(ist, pad_block(msg, 128)))
    return h_in, words_bytes(compress(ost, pad_block(h_in, 128)))


def r9_circuit(S, rt, R8, C, k_par, index, initial, constants, tail, h_in):
    '''R8 hop circuit with the outer message replaced by the public constants H_in || tail.'''
    kbits = [(k_par >> i) & 1 for i in range(256)]
    marks = []

    def padblock(p):
        pw = S.word(int.from_bytes(bytes([p]) * 8, 'big'))
        return [C.xor(w, pw) for w in R8.SECRET_WIRES] + [list(pw) for _ in range(12)]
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
    out = C.compress(ost, S.words(h_in) + tail, constants)
    marks.append(len(C.gates))
    return out, inner, marks


def evaluate2(S, C, groups, key):
    F = S.FIRST_GATE
    v = bytearray(F + len(C.gates))
    v[1] = 1
    inp = key + bytes(64 - len(key))
    for byte in range(64):
        for t in range(8):
            v[2 + 8 * byte + t] = (inp[byte] >> t) & 1
    for i, (kd, a, b) in enumerate(C.gates):
        v[F + i] = (v[a] & v[b]) if kd else (v[a] ^ v[b])
    return [bytes(sum(v[w[j][8 * (7 - q) + t]] << t for t in range(8)) for j in range(8) for q in range(8))
            for w in groups]


def faest_calibration():
    cal, enabled, err = {}, {}, None
    try:
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            import oqs
        enabled = {m.lower(): m for m in oqs.get_enabled_sig_mechanisms()}
    except Exception as e:  # liboqs absent: fall back to published FAEST v2 sizes
        err = repr(e)
    for prof, tau, spec_len in FAEST_PROFILES:
        row = {'tau': tau, 'l_bits': FAEST_L, 'spec_sig_bytes': spec_len}
        name = enabled.get(prof)
        if name:
            with oqs.Signature(name) as s:
                pk = s.generate_keypair()
                msg = b'Sitoshi/SR1H/R9/faest-calibration'
                sig = s.sign(msg)
                ok = bool(s.verify(msg, sig, pk))
                bad = bool(s.verify(msg + b'!', sig, pk))
                ts = []
                for _ in range(VERIFY_RUNS):
                    t = time.thread_time_ns()
                    s.verify(msg, sig, pk)
                    ts.append(time.thread_time_ns() - t)
            row.update(source='liboqs', mechanism=name, sig_bytes=len(sig), verify_ok=ok, changed_msg_rejected=not bad,
                       verify_ms_median=round(statistics.median(ts) / 1e6, 3), verify_runs=VERIFY_RUNS)
        else:
            row.update(source='spec', sig_bytes=spec_len, oqs_error=err)
        row['overhead_bytes'] = row['sig_bytes'] - (tau * FAEST_L + 7) // 8
        cal[prof] = row
        log('calibration %s: %s' % (prof, row))
    return cal


def main():
    R8 = load(R8_PATH, 'sr1h_r8_t1684')
    S = load(R8.BENCH, 'sr1_bench_t1655')
    rt = load(R8.F30, 'rt_f30')
    r31 = load(R8.F31, 'rt_f31')
    hashes = {'r8_t1684': sha(R8_PATH), 'bench_t1655': sha(R8.BENCH), 'redteam_f30': sha(R8.F30),
              'redteam_f31': sha(R8.F31)}
    N, HARD = rt.N, rt.HARD
    initial, constants, tail = R8.sha512_tables(S)
    checks = {'sha512_python_selftest': sha512_selftest()}
    rows = []
    for n in range(FIXTURES):
        seed = hashlib.sha512(b'Sitoshi/SR1H/R8/fixture/%d' % n).digest()
        k, c = rt.master(seed)
        k84, c84 = rt.ckd_priv(k, c, HARD + 84)
        k_par, c_par = rt.ckd_priv(k84, c84, HARD + 0)
        k_acct, c_acct = rt.ckd_priv(k_par, c_par, HARD + 0)
        child = HARD + 0
        msg = bytes([0]) + k_par.to_bytes(32, 'big') + child.to_bytes(4, 'big')
        I = hmac.digest(c_par, msg, 'sha512')
        ist, ost = midstates(c_par)
        h_in, I_mid = hmac_from_midstates(ist, ost, msg)
        C = S.Circuit()
        out, inner, marks = r9_circuit(S, rt, R8, C, k_par, child, initial, constants, tail, h_in)
        got_inner, got_out = evaluate2(S, C, [inner, out], c_par)
        bad = bytearray(c_par)
        bad[(7 * n) % 32] ^= 1 << (n % 8)
        b_inner, b_out = evaluate2(S, C, [inner, out], bytes(bad))
        roots = [w for word in out for w in word] + [w for word in inner for w in word]
        ands9, parts9 = R8.and_split(S, rt, C, roots, marks)
        gates9 = len(C.gates)
        del C
        C8 = S.Circuit()
        out8, marks8, _ = R8.hop_circuit(S, rt, C8, k_par, child, initial, constants, tail)
        ands8, parts8 = R8.and_split(S, rt, C8, [w for word in out8 for w in word], marks8)
        del C8
        tampered = bytearray(h_in)
        tampered[n] ^= 0x80
        tamper_unsat = words_bytes(compress(ost, pad_block(bytes(tampered), 128))) != I
        sib_msg = bytes([0]) + k_par.to_bytes(32, 'big') + (HARD + 1).to_bytes(4, 'big')
        _, I1 = hmac_from_midstates(ist, ost, sib_msg)
        k_sib = (k_par + int.from_bytes(I1[:32], 'big')) % N
        sib_leak = I1 == hmac.digest(c_par, sib_msg, 'sha512') and (k_sib, I1[32:]) == rt.ckd_priv(k_par, c_par, HARD + 1)
        rows.append({'fixture': n, 'r9_gates': gates9, 'r9_ands': ands9,
                     'r9_ands_ipad_opad_inner_outer': parts9, 'r8_ands': ands8,
                     'r8_ands_ipad_opad_inner_outer': parts8, 'outer_saving': parts8[3] - parts9[3],
                     'hop_relation_ok': (int.from_bytes(I[:32], 'big') + k_par) % N == k_acct and I[32:] == c_acct,
                     'r9_output_matches_hmac': got_out == I, 'r9_inner_matches_disclosed': got_inner == h_in,
                     'midstate_hmac_matches': I_mid == I,
                     'wrong_c_par_changes_inner_and_output': b_inner != h_in and b_out != I,
                     'tampered_inner_digest_unsat': tamper_unsat, 'midstate_leaks_sibling': sib_leak})
        log('fixture %d: R9 %d ANDs %s | R8 %d ANDs %s | out==hmac %s inner==H_in %s' % (
            n, ands9, parts9, ands8, parts8, got_out == I, got_inner == h_in))
    for key in ('hop_relation_ok', 'r9_output_matches_hmac', 'r9_inner_matches_disclosed', 'midstate_hmac_matches',
                'wrong_c_par_changes_inner_and_output', 'tampered_inner_digest_unsat', 'midstate_leaks_sibling'):
        checks[key + '_all'] = all(r[key] for r in rows)
    r9 = max(r['r9_ands'] for r in rows)
    r8 = max(r['r8_ands'] for r in rows)
    checks['r8_reproduces_turn1684'] = r8 == T1684_R8_ANDS
    checks['r9_fewer_ands_than_r8'] = r9 < r8
    checks['r9_outer_cheaper_all'] = all(r['outer_saving'] > 0 for r in rows)
    cal = faest_calibration()
    checks['faest_calibration_ok'] = all(cr['overhead_bytes'] > 0 and (cr['source'] != 'liboqs' or (
        cr['verify_ok'] and cr['changed_msg_rejected'])) for cr in cal.values())
    bud = r31.block_budget()
    cap_b, cap_s = bud['max_proof_bytes_in_block'], bud['max_proof_bytes_standard_tx']

    def price(ands):
        l = ands + 256
        wires = {'zkboo_N3_sr1_wire': R8.wire_bytes(S, ands),
                 'mpcith_floor_N256_f31': r31.mpcith_floor(ands)['256']['floor_bytes']}
        for prof, cr in cal.items():
            wires['vole_%s_profile' % prof] = cr['overhead_bytes'] + (cr['tau'] * l + 7) // 8
        return {'ands': ands, 'witness_bits': l,
                'wires': {k: {'bytes': b, 'x_block_cap': round(b / cap_b, 4), 'fits_block': b <= cap_b,
                              'fits_standard_tx': b <= cap_s} for k, b in wires.items()},
                'verify_ms_extrapolated_not_measured': {
                    prof: round(cr['verify_ms_median'] * (l + 2 * LAMBDA + 16) / (FAEST_L + 2 * LAMBDA + 16), 1)
                    for prof, cr in cal.items() if 'verify_ms_median' in cr}}
    variants = {'R8_t1684': price(r8), 'R9_inner_digest_disclosed': price(r9)}
    v9 = variants['R9_inner_digest_disclosed']['wires']
    checks['r9_vole_s_fits_standard_tx'] = v9['vole_faest-128s_profile']['fits_standard_tx']
    checks['r9_vole_f_fits_block'] = v9['vole_faest-128f_profile']['fits_block']
    report = {
        'spec': 'SIT-BIP-0501 R9 (SR-1H.V): disclosed inner HMAC digest + VOLE-in-the-head wire',
        'source_sha256': sha(__file__), 'inputs_sha256': hashes, 'rules': RULES, 'block_budget_f31': bud,
        'faest_calibration': cal, 'variants': variants, 'fixtures': rows, 'checks': checks,
        'reduction_vs_r8_zkboo': round(variants['R8_t1684']['wires']['zkboo_N3_sr1_wire']['bytes']
                                       / v9['vole_faest-128s_profile']['bytes'], 2),
        'scope': ('AND counts come from the real Turn 1655 circuit with constant folding. VOLE byte figures are a '
                  'calibrated size model (slope tau/8 B per witness bit, per-profile overhead from FAEST signatures). '
                  'No SR-1H VOLE proof was serialized. Verify ms for R8/R9 are linear extrapolations from measured '
                  'FAEST verify and are not native measurements. Zero knowledge, QROM soundness of the VOLE wire and '
                  'the R9.5 charged-weight constant remain open.'),
        'status': 'PASS' if all(checks.values()) else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not all(checks.values()):
        print('FAIL: %s' % [k for k, v in checks.items() if not v])
        return 1
    w8 = variants['R8_t1684']['wires']
    print('PASS: R9 %d ANDs (R8 %d, outer saves %d); R8 ZKBoo %d B -> R9 VOLE-s %d B (std cap %d, fits %s), VOLE-f %d B '
          '(fits std %s, block %s); R9 F31 N=256 floor %d B; 4/4 fixtures bit-exact; %.1f s' % (
              r9, r8, max(r['outer_saving'] for r in rows), w8['zkboo_N3_sr1_wire']['bytes'],
              v9['vole_faest-128s_profile']['bytes'], cap_s, v9['vole_faest-128s_profile']['fits_standard_tx'],
              v9['vole_faest-128f_profile']['bytes'], v9['vole_faest-128f_profile']['fits_standard_tx'],
              v9['vole_faest-128f_profile']['fits_block'], v9['mpcith_floor_N256_f31']['bytes'], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
