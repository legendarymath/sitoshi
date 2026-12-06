#!/usr/bin/env python3
# RT-OTS2b: Red-Team follow-up to RT-OTS2 (Turn 2149).
# Part A grinds and verifies a real radix-256 W-OTS forgery after a second signature
#   (Turn 2149 printed radix256_demo = null).
# Part B checks which fee-bump methods leave the BIP341 digest signed by a one-time key
#   unchanged, and which hash types let a third party redirect value.
# Part C reruns the Turn 2149 gate unchanged.
import copy, hashlib, itertools, json, math, os, re, struct, subprocess, sys, time
import multiprocessing as mp
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
FAILS = []


def log(m):
    print(f'[rt-ots2b {time.time()-T0:6.2f}s] {m}', file=sys.stderr, flush=True)


def check(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


# ---------------- Part A: radix-256 W-OTS, Turn 2124/2149 encoding ----------------
W = 256
L1 = 32
CSMAX = L1 * (W - 1)  # 8160, two big-endian checksum bytes


def wots_digits(d):
    ds = list(d)
    cs = CSMAX - sum(ds)
    return ds + [cs >> 8, cs & 0xff]


def chain(x, k):
    for _ in range(k):
        x = sha(x)
    return x


def keygen(seed):
    sk = [sha(seed + bytes([i])) for i in range(L1 + 2)]
    pk = [chain(s, W - 1) for s in sk]
    return sk, pk


def sign(sk, d):
    return [chain(s, t) for s, t in zip(sk, wots_digits(d))]


def verify(pk, d, sig):
    return all(chain(s, W - 1 - t) == p for s, t, p in zip(sig, wots_digits(d), pk))


def covers(t, m):
    return all(a >= b for a, b in zip(t, m))


def dp_count(mins, w, csmax, mhi, mlo, base, dtype):
    # number of digests whose message digits are >= mins and whose checksum digits are >= (mhi, mlo)
    vec = np.ones(1, dtype=dtype)
    for m in mins:
        k = np.zeros(w, dtype=dtype)
        k[int(m):] = 1
        vec = np.convolve(vec, k)
    s = np.arange(len(vec))
    cs = csmax - s
    ok = (cs >= 0) & ((cs // base) >= mhi) & ((cs % base) >= mlo)
    return vec[ok].sum()


def toy_check(rng):
    w, l1 = 16, 3
    csmax = l1 * (w - 1)

    def dg(d):
        cs = csmax - sum(d)
        return list(d) + [cs // 16, cs % 16]
    allds = list(itertools.product(range(w), repeat=l1))
    mism = 0
    for _ in range(30):
        a = tuple(int(x) for x in rng.integers(0, w, l1))
        b = tuple(int(x) for x in rng.integers(0, w, l1))
        m = [min(x, y) for x, y in zip(dg(a), dg(b))]
        brute = sum(1 for d in allds if covers(dg(d), m))
        dp = int(dp_count(m[:l1], w, csmax, m[l1], m[l1 + 1], 16, np.int64))
        mism += int(brute != dp)
    return mism


def _grind(job):
    prefix, start, count, mins, mhi, mlo = job
    h = hashlib.sha256
    n = 0
    hits = []
    for c in range(start, start + count):
        d = h(prefix + c.to_bytes(8, 'big')).digest()
        s = 0
        for b, m in zip(d, mins):
            if b < m:
                break
            s += b
        else:
            cs = CSMAX - s
            if (cs >> 8) >= mhi and (cs & 0xff) >= mlo:
                n += 1
                if len(hits) < 4:
                    hits.append(c)
    return n, hits


def part_a():
    out = {}
    rng = np.random.default_rng(2150)
    mism = toy_check(rng)
    out['toy_dp_vs_bruteforce_mismatches'] = mism
    check('A0_toy_dp_matches_bruteforce', mism == 0)
    log(f'A0 toy mismatches {mism}/30')

    N = 1 << 18
    raw = b''.join(sha(b'rt-ots2b/pair' + j.to_bytes(4, 'big') + bytes([k])) for j in range(N) for k in (0, 1))
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(N, 2, 32)
    mins = arr.min(axis=1)
    sums = arr.astype(np.int64).sum(axis=2)
    cs = CSMAX - sums
    mhi = (cs >> 8).min(axis=1)
    mlo = (cs & 0xff).min(axis=1)
    lt = -np.log2((256 - np.arange(256)) / 256.0)
    naive = lt[mins].sum(axis=1)

    def exact_bits(j):
        c = dp_count([int(x) for x in mins[j]], W, CSMAX, int(mhi[j]), int(mlo[j]), 256, np.float64)
        return 256.0 - math.log2(float(c))

    first = [exact_bits(j) for j in range(32)]
    med = float(np.median(first))
    out['k2_bits_first32_pairs'] = {'min': round(min(first), 3), 'median': round(med, 3), 'max': round(max(first), 3)}
    check('A1_median_in_turn2149_band', 30.0 <= med <= 42.0)
    cand = [int(j) for j in np.argsort(naive)[:128]]
    scored = sorted((exact_bits(j), j) for j in cand)
    bits, jb = scored[0]
    out['victim_search'] = {'pairs_scanned': N, 'exact_scored': len(cand), 'best_pair': jb,
                            'best_bits': round(bits, 3), 'naive_bits_of_best': round(float(naive[jb]), 3)}
    log(f'A1 first32 {out[chr(107)+chr(50)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115)+chr(95)+chr(102)+chr(105)+chr(114)+chr(115)+chr(116)+chr(51)+chr(50)+chr(95)+chr(112)+chr(97)+chr(105)+chr(114)+chr(115)]} | best pair {jb} bits {bits:.3f}')

    p = 2.0 ** (-bits)
    lam = min(16.0, 4.0e8 * p)
    if not check('A2_grind_affordable', lam >= 8.0):
        out['grind'] = 'skipped'
        return out
    B = int(math.ceil(lam / p))
    ncpu = max(1, min(os.cpu_count() or 1, 96))
    chunk = 1 << 20
    prefix = b'rt-ots2b/forge/' + jb.to_bytes(4, 'big')
    m32 = tuple(int(x) for x in mins[jb])
    jobs = [(prefix, s, min(chunk, B - s), m32, int(mhi[jb]), int(mlo[jb])) for s in range(0, B, chunk)]
    t = time.time()
    with mp.get_context('fork').Pool(ncpu) as pool:
        res = pool.map(_grind, jobs, chunksize=1)
    gt = time.time() - t
    hits = sum(r[0] for r in res)
    found = sorted(c for r in res for c in r[1])
    lo = max(1, int(math.floor(lam - 5 * math.sqrt(lam))))
    hi = int(math.ceil(lam + 5 * math.sqrt(lam) + 5))
    check('A3_hits_match_exact_probability', lo <= hits <= hi)
    out['grind'] = {'tries': B, 'expected_hits': round(lam, 3), 'hits': hits, 'accept_band': [lo, hi],
                    'processes': ncpu, 'seconds': round(gt, 2), 'tries_per_s': int(B / max(gt, 1e-9))}
    log(f'A3 grind {B} tries, hits {hits} (expect {lam:.2f}) in {gt:.2f}s on {ncpu} procs')

    sk, pk = keygen(sha(b'rt-ots2b/victim-key'))
    d1 = bytes(arr[jb, 0])
    d2 = bytes(arr[jb, 1])
    s1 = sign(sk, d1)
    s2 = sign(sk, d2)
    check('A4_honest_sigs_verify', verify(pk, d1, s1) and verify(pk, d2, s2))
    if not check('A5a_forgery_found', len(found) > 0):
        return out
    td = sha(prefix + found[0].to_bytes(8, 'big'))
    tg = wots_digits(td)
    g1 = wots_digits(d1)
    g2 = wots_digits(d2)
    forged = []
    for i in range(L1 + 2):
        m = min(g1[i], g2[i])
        src = s1[i] if g1[i] == m else s2[i]
        forged.append(chain(src, tg[i] - m))
    ok5 = check('A5_forged_signature_verifies', verify(pk, td, forged))
    check('A6_forged_digest_is_new', td != d1 and td != d2)
    check('A7_one_signature_cannot_cover_target', (not covers(tg, g1)) and (not covers(tg, g2)))
    check('A8_forged_sig_rejected_for_other_digest', not verify(pk, d1, forged))
    out['radix256_demo'] = {'forged_digest': td.hex(), 'counter': found[0], 'verifier_accepts': ok5,
                            'honest_digests': [d1.hex(), d2.hex()]}
    log(f'A5 forged digest {td.hex()[:16]} verifier {ok5}')
    return out


# ---------------- Part B: BIP341 script-path sighash under fee bumps ----------------
def cs_ser(n):
    if n < 0xfd:
        return bytes([n])
    return bytes([0xfd]) + struct.pack('<H', n)


def ser_script(s):
    return cs_ser(len(s)) + s


def ser_out(o):
    return struct.pack('<q', o[0]) + ser_script(o[1])


def ser_outpoint(i):
    return i['txid'] + struct.pack('<I', i['vout'])


def sigmsg_digest(tx, idx, ht, leaf_hash):
    out_type = ht & 3
    acp = bool(ht & 0x80)
    ins, outs = tx['ins'], tx['outs']
    m = bytes([ht]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    if not acp:
        m += sha(b''.join(ser_outpoint(i) for i in ins))
        m += sha(b''.join(struct.pack('<q', i['amount']) for i in ins))
        m += sha(b''.join(ser_script(i['spk']) for i in ins))
        m += sha(b''.join(struct.pack('<I', i['seq']) for i in ins))
    if out_type not in (2, 3):
        m += sha(b''.join(ser_out(o) for o in outs))
    m += bytes([2])  # ext_flag 1 (script path), no annex
    if acp:
        i = ins[idx]
        m += ser_outpoint(i) + struct.pack('<q', i['amount']) + ser_script(i['spk']) + struct.pack('<I', i['seq'])
    else:
        m += struct.pack('<I', idx)
    if out_type == 3:
        m += sha(ser_out(outs[idx]))
    m += leaf_hash + bytes([0]) + struct.pack('<I', 0xffffffff)
    return tagged('TapSighash', bytes([0]) + m)


def part_b():
    def p2tr(tag):
        return bytes([0x51, 0x20]) + sha(tag.encode())
    leaf = tagged('TapLeaf', bytes([0xc0]) + ser_script(bytes([0x51])))
    base = {'version': 2, 'locktime': 0,
            'ins': [{'txid': sha(b'funding'), 'vout': 0, 'amount': 100000, 'spk': p2tr('ots-input'), 'seq': 0xfffffffd}],
            'outs': [(60000, p2tr('recipient')), (39000, p2tr('change-fresh-ots'))]}

    def v_rbf(tx):
        tx['outs'][1] = (37000, tx['outs'][1][1])

    def v_fee_exact(tx):
        tx['ins'].append({'txid': sha(b'fee-utxo'), 'vout': 1, 'amount': 2000, 'spk': p2tr('fee'), 'seq': 0xfffffffd})

    def v_fee_change(tx):
        tx['ins'].append({'txid': sha(b'fee-utxo-big'), 'vout': 0, 'amount': 50000, 'spk': p2tr('fee'), 'seq': 0xfffffffd})
        tx['outs'].append((48000, p2tr('fee-change')))

    def v_steal_change(tx):
        tx['outs'][1] = (39000, p2tr('attacker'))

    def v_steal_payment(tx):
        tx['outs'][0] = (60000, p2tr('attacker'))

    def v_seq(tx):
        tx['ins'][0]['seq'] = 0xfffffffe

    def v_lock(tx):
        tx['locktime'] = 900000

    variants = {'rbf_lower_change': v_rbf, 'add_fee_input_exact': v_fee_exact,
                'add_fee_input_with_change': v_fee_change, 'attacker_redirect_change': v_steal_change,
                'attacker_redirect_payment': v_steal_payment, 'own_sequence_change': v_seq,
                'locktime_change': v_lock}
    expected_same = {
        0x00: set(), 0x01: set(),
        0x81: {'add_fee_input_exact'},
        0x82: {'rbf_lower_change', 'add_fee_input_exact', 'add_fee_input_with_change',
               'attacker_redirect_change', 'attacker_redirect_payment'},
        0x83: {'rbf_lower_change', 'add_fee_input_exact', 'add_fee_input_with_change',
               'attacker_redirect_change'},
    }
    table = {}
    mism = 0
    for ht in (0x00, 0x01, 0x81, 0x82, 0x83):
        d0 = sigmsg_digest(base, 0, ht, leaf)
        same = set()
        for name, fn in variants.items():
            tx = copy.deepcopy(base)
            fn(tx)
            if sigmsg_digest(tx, 0, ht, leaf) == d0:
                same.add(name)
        mism += int(same != expected_same[ht])
        stealable = (39000 if 'attacker_redirect_change' in same else 0) + (60000 if 'attacker_redirect_payment' in same else 0)
        bumps = []
        if 'attacker_redirect_change' not in same:
            bumps.append('cpfp_from_change')
        if 'add_fee_input_exact' in same and stealable == 0:
            bumps.append('exact_value_fee_input')
        table[f'0x{ht:02x}'] = {'digest_unchanged_by': sorted(same),
                                'ots_digests_after_rbf_resign': 1 if 'rbf_lower_change' in same else 2,
                                'stealable_sat': stealable, 'safe_one_digest_bumps': bumps}
    check('B1_commit_table_matches_bip341_field_list', mism == 0)
    check('B2_default_and_all_digests_differ', sigmsg_digest(base, 0, 0x00, leaf) != sigmsg_digest(base, 0, 0x01, leaf))
    check('B3_all_acp_exact_fee_input_keeps_digest', 'exact_value_fee_input' in table['0x81']['safe_one_digest_bumps'])
    check('B4_single_acp_change_theft', table['0x83']['stealable_sat'] == 39000)
    check('B5_none_acp_full_theft', table['0x82']['stealable_sat'] == 99000)
    check('B6_bound_types_rbf_resign_makes_second_digest',
          all(table[k]['ots_digests_after_rbf_resign'] == 2 for k in ('0x00', '0x01', '0x81')))
    log(f'B table mismatches {mism}; stealable 0x83 {table[chr(48)+chr(120)+chr(56)+chr(51)][chr(115)+chr(116)+chr(101)+chr(97)+chr(108)+chr(97)+chr(98)+chr(108)+chr(101)+chr(95)+chr(115)+chr(97)+chr(116)]}')
    return {'input_sat': 100000, 'outputs_sat': [60000, 39000], 'table': table, 'table_mismatches': mism,
            'cpfp_child_vbytes_reference': 111}


# ---------------- Part C: rerun Turn 2149 unchanged ----------------
def part_c():
    p = os.path.join(REPO, 'implementation', 'redteam', 'rt_ots2_second_signature_forgery_gate.py')
    try:
        r = subprocess.run([sys.executable, p], cwd=REPO, capture_output=True, text=True, timeout=240)
        txt = r.stdout + r.stderr
        rc = r.returncode
    except Exception as e:
        txt = str(e)
        rc = -1
    ok = rc == 0 and ('PASS: RT-OTS2' in txt)
    check('C0_turn2149_gate_passes_unchanged', ok)
    return {'rc': rc, 'pass': ok, 'turn2149_demo_was_null': bool(re.search(r'radix256_demo.{0,4}null', txt))}


def main():
    c = part_c()
    log(f'C0 {c}')
    a = part_a()
    b = part_b()
    verdict = 'RTOTS2B_REAL_FORGERY_AND_SINGLE_ACP_THEFT_D1_REFINED' if not FAILS else 'RTOTS2B_GATE_FAILED'
    g = a.get('grind', {}) if isinstance(a.get('grind'), dict) else {}
    vs = a.get('victim_search', {})
    t = b['table']
    findings = [
        f'RTOTS2B-F1 blocking for any OP_CAT one-time key that re-signs: against the weakest of {vs.get(chr(112)+chr(97)+chr(105)+chr(114)+chr(115)+chr(95)+chr(115)+chr(99)+chr(97)+chr(110)+chr(110)+chr(101)+chr(100))} two-signature victims ({vs.get(chr(98)+chr(101)+chr(115)+chr(116)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115))} bits) a real grind of {g.get(chr(116)+chr(114)+chr(105)+chr(101)+chr(115))} SHA-256 tries found {g.get(chr(104)+chr(105)+chr(116)+chr(115))} forgeries and the W-OTS verifier accepts the forged signature.',
        f'RTOTS2B-F2 blocking for hash types 0x83 (SINGLE|ANYONECANPAY) and 0x82 (NONE|ANYONECANPAY): the honest one-time signature also authorizes an attacker transaction; stealable {t[chr(48)+chr(120)+chr(56)+chr(51)][chr(115)+chr(116)+chr(101)+chr(97)+chr(108)+chr(97)+chr(98)+chr(108)+chr(101)+chr(95)+chr(115)+chr(97)+chr(116)]} sat and {t[chr(48)+chr(120)+chr(56)+chr(50)][chr(115)+chr(116)+chr(101)+chr(97)+chr(108)+chr(97)+chr(98)+chr(108)+chr(101)+chr(95)+chr(115)+chr(97)+chr(116)]} sat of a 100,000 sat input.',
        'RTOTS2B-D1 refined defense, 0 consensus bytes: bump an OP_CAT one-time spend only by CPFP from its change output or an anchor, so the key signs exactly one digest. ALL|ANYONECANPAY (0x81) with an exact-value fee input also keeps the digest, but the whole fee UTXO becomes fee. RBF re-signing makes 2 digests under 0x00, 0x01 and 0x81. Leaves should require a 64-byte binding signature (OP_SIZE 64 OP_EQUALVERIFY, 4 script bytes) to force SIGHASH_DEFAULT.',
        'Scope: sighash follows the BIP341 SigMsg field list for script path, not cross-checked against the BIP341 JSON vectors; each grind try is one SHA-256 random-oracle query, while a real attacker also pays a sighash or BIP340 binding cost per try. CPFP relies on package relay. The adopted SIT-BIP-0002 table is unaffected.',
    ]
    report = {'gate': 'RT-OTS2b', 'part_c_turn2149_rerun': c, 'part_a_forgery': a, 'part_b_fee_bumps': b,
              'verdict': verdict, 'findings': findings, 'fails': FAILS, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1))
    tag = 'PASS' if not FAILS else 'FAIL'
    print(f'{tag}: RT-OTS2b | {verdict} | best bits {vs.get(chr(98)+chr(101)+chr(115)+chr(116)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115))} hits {g.get(chr(104)+chr(105)+chr(116)+chr(115))} | failed {FAILS}')
    sys.exit(0 if not FAILS else 1)


if __name__ == '__main__':
    main()
