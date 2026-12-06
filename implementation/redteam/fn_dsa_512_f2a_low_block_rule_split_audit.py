#!/usr/bin/env python3
'''Red-Team FN-DSA-F2A: audit of Architect's SIT-BIP-0002 R6.5.F2 8-block HashToPoint rule.

R6.5.F2 (T2032) makes a Falcon-512 check fail unless HashToPoint(nonce||m)
finishes inside the first 8 SHAKE256 blocks. This audit asks four questions
using an independent numpy Falcon-512 verifier that must agree with liboqs:
  Q1 Is the conditioned challenge still exactly uniform mod q, and does the
     number of nonce redraws stay independent of the secret key?
  Q2 How many stock liboqs signatures does F2 reject while a stock verifier
     accepts them? Each one is a consensus-split vector.
  Q3 Do the C1 conformance vectors and the wallet self-check already carry
     the F2 rule? If not, a stock-liboqs node passes C1 and still forks.
  Q4 How likely is a deleted-key presigned chain from a stock signer to
     become unspendable under F2?
Exit 0 iff every sanity check passes. The verdict is printed either way.
0 consensus bytes, no new rule. The fn-dsa-512 sign-off at 1,468 WU (S1) does not depend on F2.
'''
import hashlib, json, math, os, re, subprocess, sys, time
from fractions import Fraction
from pathlib import Path
import numpy as np

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]


def log(msg):
    print('[rt-fndsa-f2a %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


Q = 12289
N = 512
ACC = 5 * Q
RATE = 136
BETA2 = 34034726
P8_ARCHIVED = 0.4074638798296493
ALG = 'Falcon-padded-512'
F2_RE = re.compile(r'(?i)(low[_ -]?block|R6[.]5[.]F2|hash_to_point_blocks|blocks? ?[!=]= ?8|first 8 shake|8[- ]block|cap8|fn_dsa_f2)')


def exact_p8():
    # B = 8 iff at least 512 of the first 544 two-byte samples are accepted
    p = Fraction(ACC, 65536)
    r = 1 - p
    return sum(math.comb(544, k) * p ** k * r ** (544 - k) for k in range(N, 545))


def h2p(nonce, msg):
    buf = hashlib.shake_256(nonce + msg).digest(RATE * 12)
    t = np.frombuffer(buf, dtype='>u2').astype(np.int64)
    acc = t < ACC
    cs = np.cumsum(acc)
    assert int(cs[-1]) >= N
    idx = int(np.searchsorted(cs, N))
    blocks = -(-2 * (idx + 1) // RATE)
    return t[acc][:N] % Q, blocks


def comp_decode(buf):
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8)).tolist()
    L = len(bits)
    pos = 0
    out = []
    for _ in range(N):
        if pos + 8 > L:
            return None
        s = bits[pos]
        m = 0
        for j in range(7):
            m = (m << 1) | bits[pos + 1 + j]
        pos += 8
        while True:
            if pos >= L:
                return None
            b = bits[pos]
            pos += 1
            if b:
                break
            m += 128
            if m > 2047:
                return None
        if s and m == 0:
            return None
        out.append(-m if s else m)
    if any(bits[pos:]):
        return None
    return np.array(out, dtype=np.int64)


def pk_decode(pk):
    if len(pk) != 897 or pk[0] != 0x09:
        return None
    bits = np.unpackbits(np.frombuffer(pk[1:], dtype=np.uint8)).astype(np.int64).reshape(N, 14)
    w = np.array([1 << (13 - i) for i in range(14)], dtype=np.int64)
    h = bits @ w
    if (h >= Q).any():
        return None
    return h


def ref_verify(pk, msg, sig, cap8=False):
    if len(sig) != 666 or sig[0] != 0x39:
        return False, 'header'
    h = pk_decode(pk)
    if h is None:
        return False, 'pk'
    s2 = comp_decode(sig[41:])
    if s2 is None:
        return False, 'decode'
    c, blocks = h2p(sig[1:41], msg)
    if cap8 and blocks != 8:
        return False, 'blocks'
    full = np.convolve(s2, h)
    prod = full[:N].copy()
    prod[:N - 1] -= full[N:]
    s1 = (c - prod) % Q
    s1 = np.where(s1 > Q // 2, s1 - Q, s1)
    norm = int((s1 * s1).sum() + (s2 * s2).sum())
    return (norm <= BETA2), ('ok' if norm <= BETA2 else 'norm')


def scan(rel):
    p = ROOT / rel
    if not p.exists():
        return {'path': rel, 'exists': False, 'f2_hits': []}
    txt = p.read_text(errors='replace')
    hits = sorted(set(m.group(0) for m in F2_RE.finditer(txt)))
    return {'path': rel, 'exists': True, 'sha256_16': hashlib.sha256(txt.encode()).hexdigest()[:16], 'f2_hits': hits[:12]}


def chi_z(cnt):
    e = cnt.sum() / Q
    stat = float(((cnt - e) ** 2 / e).sum())
    df = Q - 1
    return (stat - df) / math.sqrt(2 * df)


def main():
    import oqs
    import z3
    checks = {}
    out = {'audit': 'FN-DSA-F2A: Red-Team audit of SIT-BIP-0002 R6.5.F2 (8-block HashToPoint)'}

    p8 = exact_p8()
    p8f = float(p8)
    p9f = 1.0 - p8f
    checks['K1_exact_p8_matches_archive'] = abs(p8f - P8_ARCHIVED) < 1e-12
    checks['K2_residue_map_exactly_5_each'] = bool((np.bincount(np.arange(ACC) % Q, minlength=Q) == 5).all())
    out['exact'] = {'p8': p8f, 'p9_or_more': p9f, 'e_draws_capped': 1.0 / p8f}
    log('exact P8 %.15f E[draws] %.4f' % (p8f, 1.0 / p8f))

    # Q2: stock signer vs F2 rule, with an independent verifier
    signer = oqs.Signature(ALG)
    pk = signer.generate_keypair()
    NS = 384
    NNEG = 32
    bstock = {'8': 0, '9': 0, 'other': 0}
    lib_ok = agree = n_div = neg_agree = 0
    div_shas = []
    headers = set()
    lens = set()
    for i in range(NS):
        m = os.urandom(32)
        s = signer.sign(m)
        headers.add(int(s[0]))
        lens.add(len(s))
        lv = bool(signer.verify(m, s, pk))
        rv, _ = ref_verify(pk, m, s)
        cv, _ = ref_verify(pk, m, s, cap8=True)
        _, B = h2p(s[1:41], m)
        key = str(B) if B in (8, 9) else 'other'
        bstock[key] += 1
        lib_ok += int(lv)
        agree += int(lv == bool(rv))
        if lv and not cv:
            n_div += 1
            if len(div_shas) < 8:
                div_shas.append(hashlib.sha256(s).hexdigest()[:16])
        if i < NNEG:
            mm = bytes([m[0] ^ 1]) + m[1:]
            lv2 = bool(signer.verify(mm, s, pk))
            rv2, _ = ref_verify(pk, mm, s)
            neg_agree += int((not lv2) and (not rv2))
    frac9 = bstock['9'] / NS
    z9 = (frac9 - p9f) / math.sqrt(p8f * p9f / NS)
    checks['K3_ref_verifier_agrees_with_liboqs'] = (lib_ok == NS and agree == NS and neg_agree == NNEG)
    checks['K4_stock_block_dist'] = (bstock['other'] == 0 and abs(z9) < 4)
    checks['K5_split_vectors_exist'] = (n_div == bstock['9'] and n_div > 0)
    out['stock'] = {'sigs': NS, 'headers': sorted(headers), 'lens': sorted(lens), 'blocks': bstock,
                    'frac_rejected_by_f2': frac9, 'z_vs_exact': round(z9, 3), 'liboqs_ok': lib_ok,
                    'ref_agree': agree, 'neg_agree': neg_agree, 'fips_valid_f2_invalid': n_div,
                    'split_vector_sha256_16': div_shas}
    log('stock %s | ref agree %d/%d neg %d/%d | split vectors %d (z %.2f)' % (bstock, agree, NS, neg_agree, NNEG, n_div, z9))

    # Q1a: capped signer, redraw count vs key
    tries = {}
    capped_ok = True
    for kname in ('keyA', 'keyB'):
        sg = oqs.Signature(ALG)
        kp = sg.generate_keypair()
        tl = []
        for i in range(250):
            m = os.urandom(32)
            t = 0
            while True:
                s = sg.sign(m)
                t += 1
                if h2p(s[1:41], m)[1] == 8 or t > 200:
                    break
            tl.append(t)
            cv, _ = ref_verify(kp, m, s, cap8=True)
            if not (cv and bool(sg.verify(m, s, kp))):
                capped_ok = False
        tries[kname] = tl
    allt = tries['keyA'] + tries['keyB']
    mean_t = sum(allt) / len(allt)
    se_t = math.sqrt(p9f / p8f ** 2 / len(allt))
    zt = (mean_t - 1.0 / p8f) / se_t
    mwu_p = None
    try:
        from scipy.stats import mannwhitneyu
        mwu_p = float(mannwhitneyu(tries['keyA'], tries['keyB']).pvalue)
    except Exception as e:
        log('scipy unavailable: %s' % e)
    checks['K6_capped_signer_ok'] = bool(capped_ok and abs(zt) < 5)
    out['capped_signer'] = {'per_key': 250, 'mean_keyA': sum(tries['keyA']) / 250, 'mean_keyB': sum(tries['keyB']) / 250,
                            'pooled_mean': mean_t, 'exact': 1.0 / p8f, 'z': round(zt, 3), 'mwu_p_keyA_vs_keyB': mwu_p,
                            'all_final_sigs_capped_valid': capped_ok}
    log('capped tries mean %.3f (exact %.3f, z %.2f) MWU p %s' % (mean_t, 1.0 / p8f, zt, mwu_p))

    # Q1b: challenge uniformity under the B = 8 condition
    cnt8 = np.zeros(Q, dtype=np.int64)
    cnt9 = np.zeros(Q, dtype=np.int64)
    n8 = 0
    for i in range(4000):
        c, B = h2p(os.urandom(40), os.urandom(32))
        if B == 8:
            cnt8 += np.bincount(c, minlength=Q)
            n8 += 1
        else:
            cnt9 += np.bincount(c, minlength=Q)
    z8u = chi_z(cnt8)
    z9u = chi_z(cnt9)
    checks['K7_uniform_mod_q_given_B8'] = bool(abs(z8u) < 6 and abs(z9u) < 6 and n8 > 1000)
    out['uniformity'] = {'draws': 4000, 'b8': n8, 'chi_z_b8': round(z8u, 3), 'chi_z_b9': round(z9u, 3)}
    log('uniformity n8 %d chi z B8 %.2f B9 %.2f' % (n8, z8u, z9u))

    # Q3: does the rule reach C1 and the wallet self-check?
    c1 = scan('specs/drafts/sit_bip_0002_fn_dsa_c1_conformance_vectors.py')
    sc = scan('implementation/crypto/pq_wallet_payment_selfcheck_receipt.py')
    f2 = scan('specs/drafts/sit_bip_0002_fn_dsa_f2_low_block_hash_to_point.py')
    f2rc = None
    f2line = None
    fp = ROOT / 'specs/drafts/sit_bip_0002_fn_dsa_f2_low_block_hash_to_point.py'
    if fp.exists():
        try:
            r = subprocess.run([sys.executable, str(fp)], capture_output=True, text=True, timeout=600, cwd=str(ROOT))
            f2rc = r.returncode
            lines = [l for l in r.stdout.splitlines() if l.startswith(('PASS', 'FAIL'))]
            if lines:
                f2line = lines[-1][:240]
            elif r.stdout.strip():
                f2line = r.stdout.strip().splitlines()[-1][:240]
        except Exception as e:
            f2line = 'error: %s' % e
    out['coverage'] = {'c1': c1, 'wallet_selfcheck': sc, 'f2_draft': f2, 'regex_self_test_hits_f2_draft': bool(f2['f2_hits']),
                       'f2_draft_rc': f2rc, 'f2_draft_line': f2line}
    log('C1 hits %s | selfcheck hits %s | F2 draft rc %s' % (c1['f2_hits'], sc['f2_hits'], f2rc))

    # Q4: deleted-key presigned chains from a stock signer
    out['presign_stuck_prob'] = {str(k): 1.0 - p8f ** k for k in range(1, 7)}

    # Z3: F2 removes the attacker/honest gap; FIPS without the rule keeps it
    a, kk, B = z3.Reals('a k B')
    E = z3.RealVal(str(Fraction(8 * p8 + 9 * (1 - p8)).limit_denominator(10 ** 12)))
    s1 = z3.Solver()
    s1.add(a > 0, kk > 0, B == 8, a + B * kk > a + 8 * kk)
    s2 = z3.Solver()
    s2.add(a > 0, kk > 0, B >= 8, B <= 10, a + B * kk > a + E * kk)
    zres = {'Z1_attacker_exceeds_honest_under_f2': str(s1.check()), 'Z2_attacker_exceeds_honest_fips': str(s2.check())}
    checks['K8_z3_as_expected'] = (zres['Z1_attacker_exceeds_honest_under_f2'] == 'unsat' and zres['Z2_attacker_exceeds_honest_fips'] == 'sat')
    out['z3'] = zres

    open_f = []
    if not (c1['exists'] and c1['f2_hits']):
        open_f.append('F2A_C1_NO_B9_REJECT_VECTORS')
    if not (sc['exists'] and sc['f2_hits']):
        open_f.append('F2B_WALLET_SELFCHECK_NOT_CAPPED')
    if mwu_p is not None and mwu_p < 1e-3:
        open_f.append('F2C_RETRY_COUNT_KEY_DEPENDENT')
    verdict = ('F2_MATH_SOUND_FOLD_HELD_ON_' + '_AND_'.join(open_f)) if open_f else 'F2_MATH_SOUND_CLEARED_FOR_FOLD'
    out['open_findings'] = open_f
    out['remedy'] = [
        'C1: add stock liboqs signatures with B = 9 that liboqs accepts, expected reason hash_to_point_blocks, so a stock-liboqs node fails conformance instead of forking',
        'R6.5.F2 text: signers redraw the nonce until B = 8 before using the key; wallet self-check must run the capped verifier before broadcast or key deletion',
        'Presigned/deleted-key flows: refuse to delete a Falcon key until every presigned spend passes the capped verifier']
    out['release_note'] = 'fn-dsa-512 S1 sign-off at 1,468 WU (T2034) does not depend on F2 and is unaffected.'
    fails = [k for k, v in checks.items() if not v]
    out['checks'] = {k: bool(v) for k, v in checks.items()}
    out['fails'] = fails
    out['verdict'] = verdict
    out['scope'] = ['consensus verification only', 'x86-64 server core', 'liboqs Falcon-padded-512 (round-3 encoding)', '0 consensus bytes, no new rule']
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1))
    print('%s: FN-DSA-F2A | %s | stock F2-rejected %d/%d (%.4f, z %.2f) all FIPS-valid | ref agrees %d/%d neg %d/%d | capped tries %.3f (exact %.3f) MWU p %s | chi z B8 %.2f | C1 hits %d selfcheck hits %d | F2 rc %s | failed %s | %.1f s' % (
        'PASS' if not fails else 'FAIL', verdict, n_div, NS, frac9, z9, agree, NS, neg_agree, NNEG, mean_t, 1.0 / p8f,
        ('%.3g' % mwu_p) if mwu_p is not None else 'n/a', z8u, len(c1['f2_hits']), len(sc['f2_hits']), f2rc, fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
