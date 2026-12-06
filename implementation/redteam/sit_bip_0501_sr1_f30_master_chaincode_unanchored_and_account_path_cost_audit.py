#!/usr/bin/env python3
'''Red-Team SR1-F30 (SIT-BIP-0501, non-blocking for v0.9) + v0.9 gate rerun (blocking).

Part A. Turn 1655 proves knowledge of a 64-byte seed whose BIP-32 MASTER chain code equals a public value.
  Attack 1 (binding): the master chain code is never on chain, and standard BIP-44/49/84/86 wallets derive no
  non-hardened key from it. A verifier that takes the chain code from the claimant therefore accepts anyone.
  We prove our own seed with Turn 1655's unmodified prover/verifier and show the same proof fails against the
  victim's master chain code.
  Attack 2 (cost): the shallowest value a recovery statement can anchor without elliptic-curve gates is the
  account chain code c_acct at m/84h/0h/0h. The verifier then derives the exposed key K_00 = m/84h/0h/0h/0/0
  publicly from (K_acct, c_acct). We build that circuit with Turn 1655's own Circuit class (3 hardened HMACs
  with secret keys, 2 + 12 secret SHA-512 compressions, mod-n scalar additions), check it bit-for-bit against a
  Python BIP-32 reference, locate every AND gate that dependency slicing removes, and serialize real proofs with
  Turn 1655's prover for the full and the chain-code-only plan.
Part B. Rerun the Turn 1654 gate unchanged. Red-Team approves on the next turn only if it reports
  remaining_blockers == [].
'''
import ctypes as ct, hashlib, hmac, importlib.util, json, math, secrets, statistics, subprocess, sys, tempfile, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BENCH = ROOT / 'implementation' / 'consensus' / 'sr1_chaincode_dependency_slice.py'
G1654 = HERE / 'sit_bip_0001_v09_sentence_gate_and_annex_p6_f20_wallclock_quota_audit.py'
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 0x80000000
PATH = (84, 0, 0)
T1655 = {'full_digest_and': 111424, 'chain_code_and': 110420, 'chain_code_bytes': 3072170, 'saved_bytes': 27375}
TARGET_B = 30000
FIX = ('Replace each listed sentence with: Under the five-row model the FE-1 limit is 7062907/6415360, both at '
       'FD-1 = 0 and at the recorded FD-1 cost 5041162/4840145; the earlier 2301/2090 limit exceeds the 1.2x '
       'budget (1.200022x), so no FD-1 cost, including 1256/1045, is admissible there.')


def log(m):
    print('[rt-sr1-f30 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ------------------------------------------------------------ secp256k1 / BIP-32 reference
def padd(A, B):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0] and (A[1] + B[1]) % P == 0:
        return None
    if A == B:
        l = 3 * A[0] * A[0] * pow(2 * A[1], -1, P) % P
    else:
        l = (B[1] - A[1]) * pow(B[0] - A[0], -1, P) % P
    x = (l * l - A[0] - B[0]) % P
    return (x, (l * (A[0] - x) - A[1]) % P)


def pmul(k, A=G):
    R = None
    while k:
        if k & 1:
            R = padd(R, A)
        A = padd(A, A)
        k >>= 1
    return R


def serp(A):
    return bytes([2 + (A[1] & 1)]) + A[0].to_bytes(32, 'big')


def master(seed):
    I = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k = int.from_bytes(I[:32], 'big')
    require(0 < k < N, 'invalid master key (prob 2^-127)')
    return k, I[32:]


def ckd_priv(k, c, i):
    data = (bytes([0]) + k.to_bytes(32, 'big')) if i >= HARD else serp(pmul(k))
    I = hmac.digest(c, data + i.to_bytes(4, 'big'), 'sha512')
    il = int.from_bytes(I[:32], 'big')
    require(il < N, 'invalid child (prob 2^-127)')
    return (il + k) % N, I[32:]


def ckd_pub(K, c, i):
    assert i < HARD
    I = hmac.digest(c, serp(K) + i.to_bytes(4, 'big'), 'sha512')
    return padd(pmul(int.from_bytes(I[:32], 'big')), K), I[32:]


def account(seed):
    k, c = master(seed)
    for idx in PATH:
        k, c = ckd_priv(k, c, HARD + idx)
    return k, c


def anchor(K_acct, c_acct):
    K0, c0 = ckd_pub(K_acct, c_acct, 0)
    return ckd_pub(K0, c0, 0)[0]


# ------------------------------------------------------------ circuit (Turn 1655 Circuit class)
def const_byte(b):
    return [(b >> t) & 1 for t in range(8)]


def pack_words(byte_bits):
    assert len(byte_bits) % 8 == 0
    return [sum((byte_bits[8 * j + 7 - q] for q in range(8)), []) for j in range(len(byte_bits) // 8)]


def add_carry(C, a, b):
    out, carry = [], 0
    for x, y in zip(a, b):
        xy = C.gate(0, x, y)
        out.append(C.gate(0, xy, carry))
        carry = C.gate(0, x, C.gate(1, xy, C.gate(0, x, carry)))
    return out, carry


def mod_add(C, a, b):
    s, co = add_carry(C, a, b)
    nc = (1 << 257) - N
    t, ge = add_carry(C, s + [co], [(nc >> i) & 1 for i in range(257)])
    return [C.gate(0, s[i], C.gate(1, ge, C.gate(0, s[i], t[i]))) for i in range(256)]


def hmac_secret_key(S, C, cw, kbits, index, initial, constants, tail):
    def padblock(p):
        pw = S.word(int.from_bytes(bytes([p]) * 8, 'big'))
        return [C.xor(w, pw) for w in cw] + [list(pw) for _ in range(12)]
    ist = C.compress(initial, padblock(0x36), constants)
    ost = C.compress(initial, padblock(0x5c), constants)
    msg = [const_byte(0)] + [kbits[8 * (31 - m):8 * (31 - m) + 8] for m in range(32)]
    msg += [const_byte(b) for b in index.to_bytes(4, 'big')]
    pad = bytes([0x80]) + bytes(128 - 37 - 1 - 16) + ((128 + 37) * 8).to_bytes(16, 'big')
    msg += [const_byte(b) for b in pad]
    assert len(msg) == 128
    inner = C.compress(ist, pack_words(msg), constants)
    return C.compress(ost, inner + tail, constants)


def build_account(S, C):
    primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
    initial = [S.word(math.isqrt(p << 128)) for p in primes[:8]]
    constants = [S.word(S.cube_root(p << 192)) for p in primes]
    key = b'Bitcoin seed'.ljust(128, bytes(1))

    def pad_state(pad):
        return C.compress(initial, S.words(bytes(x ^ pad for x in key)), constants)
    ipad, opad = pad_state(0x36), pad_state(0x5c)
    assert not C.gates
    data = [[2 + 64 * j + 8 * (7 - i // 8) + i % 8 for i in range(64)] for j in range(8)]
    tail = S.words(bytes([0x80]) + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    inner = C.compress(ipad, data + tail, constants)
    digest = C.compress(opad, inner + tail, constants)
    marks = {'master': len(C.gates)}
    k = digest[3] + digest[2] + digest[1] + digest[0]
    c = digest[4:8]
    for n, idx in enumerate(PATH):
        out = hmac_secret_key(S, C, c, k, HARD + idx, initial, constants, tail)
        il = out[3] + out[2] + out[1] + out[0]
        k, c = mod_add(C, il, k), out[4:8]
        marks['level%d' % (n + 1)] = len(C.gates)
    return digest, k, c, marks


def mark(S, gates, keep):
    F = S.FIRST_GATE
    mk = bytearray(F + len(gates))
    for r in keep:
        mk[r] = 1
    ands = 0
    for i in range(len(gates) - 1, -1, -1):
        if mk[F + i]:
            kd, a, b = gates[i]
            mk[a] = 1
            mk[b] = 1
            ands += kd
    return ands, mk


def evaluate(S, gates, seed):
    F = S.FIRST_GATE
    v = bytearray(F + len(gates))
    v[1] = 1
    for j in range(8):
        wv = int.from_bytes(seed[8 * j:8 * j + 8], 'big')
        for i in range(64):
            v[2 + 64 * j + 8 * (7 - i // 8) + i % 8] = (wv >> i) & 1
    for n, (kd, a, b) in enumerate(gates):
        v[F + n] = (v[a] ^ v[b]) if kd == 0 else (v[a] & v[b])
    return v


def words_bytes(v, ws):
    return b''.join(sum(v[w[i]] << i for i in range(64)).to_bytes(8, 'big') for w in ws)


def bits_int(v, bits):
    return sum(v[x] << i for i, x in enumerate(bits))


def compile_native(S, tmp):
    src, lib = Path(tmp) / 'replay.rs', Path(tmp) / 'replay.so'
    src.write_text(S.RUST, encoding='utf-8')
    subprocess.run(['rustc', '--edition=2021', '-O', '--crate-type=cdylib', str(src), '-o', str(lib)],
                   check=True, capture_output=True)
    fn = ct.CDLL(str(lib)).replay
    fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_size_t,
                   ct.c_size_t, ct.c_void_p, ct.c_void_p, ct.c_void_p]
    fn.restype = None
    return fn


def proof_row(S, fn, plan, seed, chain, trials=2):
    t = time.thread_time_ns()
    proof = S.prove(fn, plan, seed, chain)
    pt = time.thread_time_ns() - t
    require(len(proof) == len(S.MAGIC) + 32 + S.ROUNDS * (225 + plan.stride), 'proof length formula')
    vt = []
    for _ in range(trials):
        t = time.thread_time_ns()
        ok = S.verify(fn, plan, chain, proof)
        vt.append(time.thread_time_ns() - t)
        require(ok, 'honest proof rejected')
    return proof, {'gates': plan.gates, 'and_gates': plan.ands, 'opened_and_bytes_per_round': plan.stride,
                   'proof_bytes': len(proof), 'proof_sha256': hashlib.sha256(proof).hexdigest(),
                   'prove_thread_ms': round(pt / 1e6, 1), 'median_verify_ms': round(statistics.median(vt) / 1e6, 1)}


# ------------------------------------------------------------ Part B
def start_1654():
    if not G1654.exists():
        return None
    outf, errf = tempfile.TemporaryFile(), tempfile.TemporaryFile()
    proc = subprocess.Popen([sys.executable, '-B', str(G1654)], cwd=str(ROOT), stdout=outf, stderr=errf)
    return proc, sha(G1654), outf, errf


def finish_1654(st):
    if st is None:
        return {'rc': 'missing', 'remaining_blockers': ['Turn 1654 gate missing']}
    proc, h, outf, errf = st
    try:
        rc = proc.wait(timeout=1800)
    except subprocess.TimeoutExpired:
        proc.kill()
        return {'rc': 'timeout', 'sha256': h, 'remaining_blockers': ['Turn 1654 gate timed out']}
    outf.seek(0)
    errf.seek(0)
    out = outf.read().decode('utf-8', 'replace')
    err = errf.read().decode('utf-8', 'replace')
    require(sha(G1654) == h, 'Turn 1654 source changed during rerun')
    k = out.rfind('PASS:')
    if rc != 0 or k < 0:
        return {'rc': rc, 'sha256': h, 'stdout_tail': out[-300:], 'stderr_tail': err[-300:],
                'remaining_blockers': ['Turn 1654 gate did not PASS (rc %s)' % rc]}
    rep = json.loads(out[:k])
    ss = rep.get('part1_sentence_scan') or {}
    rb = rep.get('remaining_blockers')
    return {'rc': 0, 'sha256': h, 'vote': rep.get('vote'),
            'remaining_blockers': rb if isinstance(rb, list) else ['Turn 1654 reported no blocker list'],
            'typ_sha256': ss.get('sha256'),
            'fd1_1256_1045_admissible_sentences': ss.get('fd1_1256_1045_admissible_sentences'),
            'fe1_2301_2090_unqualified_sentences': ss.get('fe1_2301_2090_unqualified_sentences'),
            'corrected_limit_present': ss.get('corrected_limit_present'), 'summary': out[k:].strip()[:300]}


def main():
    st1654 = start_1654()
    hb = sha(BENCH)
    S = load(BENCH, 'sr1_slice_t1655')
    C = S.Circuit()
    digest, k_bits, c_words, marks = build_account(S, C)
    gates = C.gates
    log('account circuit m/84h/0h/0h: %d gates, marks %s' % (len(gates), marks))
    fresh = S.Circuit()
    fd = fresh.build()
    prefix_identical = gates[:marks['master']] == fresh.gates
    F = S.FIRST_GATE
    m_full, _ = mark(S, gates, sum(digest, []))
    m_chain, _ = mark(S, gates, sum(digest[4:8], []))
    roots = [w[8 * (7 - byte) + bit] for w in c_words for byte in range(8) for bit in range(8)]
    a_full, mk_full = mark(S, gates, list(k_bits) + roots)
    a_chain, mk_chain = mark(S, gates, roots)
    bounds = [('master', 0, marks['master']), ('level1_84h', marks['master'], marks['level1']),
              ('level2_0h', marks['level1'], marks['level2']), ('level3_0h', marks['level2'], marks['level3'])]
    regions = {}
    for name, lo, hi in bounds:
        raw = sum(g[0] for g in gates[lo:hi])
        rem = sum(1 for i in range(lo, hi) if gates[i][0] and mk_full[F + i] and not mk_chain[F + i])
        regions[name] = {'gates': hi - lo, 'and_gates': raw, 'and_removed_by_slice': rem}
    del mk_full, mk_chain
    log('master ANDs full %d chain %d; account ANDs full %d chain-only %d; regions %s' % (
        m_full, m_chain, a_full, a_chain, regions))
    corr = []
    for _ in range(2):
        seed = secrets.token_bytes(64)
        v = evaluate(S, gates, seed)
        k_ref, c_ref = account(seed)
        corr.append({'master_digest': words_bytes(v, digest) == hmac.digest(b'Bitcoin seed', seed, 'sha512'),
                     'c_acct': words_bytes(v, c_words) == c_ref, 'k_acct': bits_int(v, k_bits) == k_ref})
        del v
    log('circuit vs BIP-32 reference: %s' % corr)
    victim, attacker = secrets.token_bytes(64), secrets.token_bytes(64)
    k_acct, c_acct = account(victim)
    k0, c0 = ckd_priv(k_acct, c_acct, 0)
    k00, _ = ckd_priv(k0, c0, 0)
    K00, K_acct = pmul(k00), pmul(k_acct)
    ref_consistent = anchor(K_acct, c_acct) == K00
    ka, ca = account(attacker)
    with tempfile.TemporaryDirectory(prefix='rt-sr1-f30-') as tmp:
        fn = compile_native(S, tmp)
        plan_m = fresh.slice(fd[256:], fd[256:])
        mc_att = hmac.digest(b'Bitcoin seed', attacker, 'sha512')[32:]
        mc_vic = hmac.digest(b'Bitcoin seed', victim, 'sha512')[32:]
        proof_m, row_m = proof_row(S, fn, plan_m, attacker, mc_att, 1)
        att1 = {'turn1655_plan_and_gates': plan_m.ands, 'proof_bytes': len(proof_m),
                'accepted_against_attacker_master_chain_code': True,
                'accepted_against_victim_master_chain_code': S.verify(fn, plan_m, mc_vic, proof_m),
                'median_verify_ms': row_m['median_verify_ms']}
        del fresh, fd
        log('attack 1: %s' % att1)
        plan_full = C.slice(list(k_bits) + roots, roots)
        plan_c = C.slice(roots, roots)
        proof_f, row_f = proof_row(S, fn, plan_full, victim, c_acct)
        log('account full-digest proof %s' % row_f)
        proof_c, row_c = proof_row(S, fn, plan_c, victim, c_acct)
        log('account chain-only proof %s' % row_c)
        wrong = bytes([c_acct[0] ^ 1]) + c_acct[1:]
        ctrl = {'wrong_c_acct': S.verify(fn, plan_c, wrong, proof_c),
                'truncated': S.verify(fn, plan_c, c_acct, proof_c[:-1]),
                'trailing': S.verify(fn, plan_c, c_acct, proof_c + bytes(1)),
                'full_plan_proof_under_chain_plan': S.verify(fn, plan_c, c_acct, proof_f)}
        proof_a, row_a = proof_row(S, fn, plan_c, attacker, ca, 1)
        anch = {'honest_proof_ok': True, 'honest_anchor_ok': anchor(K_acct, c_acct) == K00,
                'attacker_own_seed_proof_ok': True, 'attacker_anchor_ok': anchor(pmul(ka), ca) == K00,
                'attacker_with_victim_K_acct_anchor_ok': anchor(K_acct, ca) == K00}
    saved_b = row_f['proof_bytes'] - row_c['proof_bytes']
    checks = {
        'bench_source_unchanged': sha(BENCH) == hb,
        'master_prefix_identical_to_turn1655': prefix_identical,
        'master_and_counts_match_turn1655': m_full == T1655['full_digest_and'] and m_chain == T1655['chain_code_and'],
        'circuit_matches_bip32_reference': all(all(x.values()) for x in corr),
        'public_derivation_consistent': ref_consistent,
        'att1_own_seed_accepted': att1['accepted_against_attacker_master_chain_code'],
        'att1_victim_chain_rejected': not att1['accepted_against_victim_master_chain_code'],
        'slice_removes_only_last_level': all(regions[n]['and_removed_by_slice'] == 0 for n in ('master', 'level1_84h', 'level2_0h'))
                                         and regions['level3_0h']['and_removed_by_slice'] > 0,
        'plan_ands_match_marking': plan_full.ands == a_full and plan_c.ands == a_chain,
        'controls_rejected': not any(ctrl.values()),
        'anchor_honest_accepts': anch['honest_anchor_ok'],
        'anchor_attacker_rejected': not anch['attacker_anchor_ok'] and not anch['attacker_with_victim_K_acct_anchor_ok'],
        'account_proof_larger_than_turn1655': row_c['proof_bytes'] > T1655['chain_code_bytes'],
    }
    g = finish_1654(st1654)
    log('Turn 1654 rerun rc %s blockers %s' % (g.get('rc'), g.get('remaining_blockers')))
    blockers = list(g.get('remaining_blockers') or [])
    vote = 'APPROVE_NEXT_TURN' if g.get('rc') == 0 and not blockers else 'VETO'
    finding = ('SR1-F30 NON-BLOCKING (v0.10, SIT-BIP-0501): Turn 1655 proves a MASTER chain-code preimage. That value '
               'is never on chain, so with a claimant-supplied chain code any seed passes (attacker proof accepted, '
               'victim chain rejected). Anchoring at the account chain code m/84h/0h/0h lets the verifier derive K_00 '
               'publicly with no EC gates, but needs %d AND gates (%d secret SHA-512 compressions vs 2): the chain-only '
               'proof is %d B (%.2fx Turn 1655, %.0fx the 30,000 B target). Dependency slicing saves %d AND gates / %d B '
               '(%.3f%%), all in the last hardened level.' % (
                   a_chain, 2 + 4 * len(PATH), row_c['proof_bytes'], row_c['proof_bytes'] / T1655['chain_code_bytes'],
                   row_c['proof_bytes'] / TARGET_B, a_full - a_chain, saved_b, 100.0 * saved_b / row_f['proof_bytes']))
    report = {
        'schema': 'sitoshi/redteam/sr1-f30-and-v09-rerun/1', 'source_sha256': sha(__file__),
        'bench_sha256': hb,
        'partA_sr1': {
            'path': 'm/84h/0h/0h (anchor) -> K_00 = m/84h/0h/0h/0/0 derived publicly by the verifier',
            'secret_sha512_compressions': {'turn1655_master': 2, 'account_anchor': 2 + 4 * len(PATH)},
            'master_and_full': m_full, 'master_and_chain_only': m_chain,
            'account_and_full': a_full, 'account_and_chain_only': a_chain, 'regions': regions,
            'circuit_vs_reference': corr, 'attack1_master_unanchored': att1,
            'account_full_digest_proof': row_f, 'account_chain_only_proof': row_c,
            'attacker_account_proof': row_a, 'controls': ctrl, 'anchoring': anch,
            'slice_saved_bytes': saved_b, 'turn1655': T1655,
            'ratio_vs_turn1655_chain_proof': round(row_c['proof_bytes'] / T1655['chain_code_bytes'], 4),
            'ratio_vs_30000B_target': round(row_c['proof_bytes'] / TARGET_B, 1)},
        'checks': checks, 'nonblocking': [finding],
        'partB_v09': {'rerun_turn1654': g, 'remaining_blockers': blockers, 'vote': vote,
                      'fix': FIX if blockers else None},
        'remaining_blockers': blockers, 'vote': vote,
        'veto_policy': 'Red-Team casts APPROVE on the turn after a gate reports remaining_blockers == [].',
        'scope': ('Part A: ZKBoo-style 3-party opened-view proofs from Turn 1655 (219 rounds); circuit is Turn 1655 Circuit '
                  'with hardened CKDpriv added; one host, warm verify; no QROM claim. Anchoring rejects the two tested '
                  'attacker inputs; general soundness of a chain-code anchor with an unbound K_acct rests on HMAC-SHA512 '
                  'behaving as a random oracle (a forger must hit a fixed point K = K_00 - H(c, K||0..)G). Standard '
                  'BIP-44/49/84/86 paths assumed; I_L >= n cases ignored (prob 2^-127). Part B: Turn 1654 lexical scan.'),
        'status': 'PASS' if all(checks.values()) else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not all(checks.values()):
        print('FAIL: checks %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: SR1-F30 master proof accepts attacker seed (victim rejected); account anchor %d ANDs, chain-only proof %d B '
          '(%.2fx T1655, %.0fx 30 KB); slice saves %d B, last level only; anchor rejects attacker; v0.9 blockers %d -> %s' % (
              a_chain, row_c['proof_bytes'], row_c['proof_bytes'] / T1655['chain_code_bytes'], row_c['proof_bytes'] / TARGET_B,
              saved_b, len(blockers), vote))
    return 0


if __name__ == '__main__':
    sys.exit(main())
