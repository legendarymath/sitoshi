#!/usr/bin/env python3
# Red-Team Turn 26: third-party witness malleation of SIT-BIP-0002 PQ spends.
#
# A) Draft R6 (Turn 21) accepts a key-omitting input and also a redundant
#    disclosure (vector 'redundant_disclosure'). BIP-341 SigMsg does not commit
#    to witness items, so any relay node can paste the key into omitted slots
#    without changing the txid. Core keeps the first-seen wtxid for a txid, so
#    the heavier copy can displace the owner's. We size that inflation from the
#    Turn 9/15/20 receipts and use Z3 to show that a canonical disclosure rule
#    (CD: key present in the lowest-index input of its (alg_id, commitment)
#    group, empty everywhere else) admits exactly one witness layout and keeps
#    the full first-use saving.
# B) Byte-mutation fuzz of liboqs signatures: can a third party edit a valid
#    PQ signature so that it still verifies (signature-level wtxid malleability)?
import hashlib
import json
import os
import sys
import time

import oqs
from z3 import And, Bool, If, Int, Not, Optimize, Or, Solver, Sum, sat, unsat

OUT = 'implementation/redteam/witness_malleability.json'
FAIL = []

# ---- A. weight model calibrated to archived receipts ---------------------
KEY_EXTRA_WU = (31390 - 26130) // 4   # 1315 WU per added ML-DSA-44 key item
OMIT_WIT_B = 2474 - 50                # Turn 15: key-omitting input witness bytes
IN_NONWIT_B = 41
TX_OVERHEAD_B = 10
OUT_B = 31                            # reproduces Turn 15 stripped size 369 B


def weight(n, k):
    stripped = TX_OVERHEAD_B + IN_NONWIT_B * n + OUT_B
    return 4 * stripped + 2 + n * OMIT_WIT_B + k * KEY_EXTRA_WU


def inflation_cases():
    if weight(8, 4) != 26130 or weight(8, 8) != 31390:
        FAIL.append('weight model does not reproduce Turn 9 receipts')
    if TX_OVERHEAD_B + IN_NONWIT_B * 8 + OUT_B != 369:
        FAIL.append('stripped size does not reproduce Turn 15 (369 B)')
    rows = []
    cases = [(8, 4, 'Turn 9 interleaved tx'), (8, 1, 'one key, 8 UTXOs'),
             (32, 1, 'one key, 32 UTXOs'), (128, 1, 'one key, 128 UTXOs')]
    for n, keys, note in cases:
        w_min, w_max = weight(n, keys), weight(n, n)
        vb_min, vb_max = w_min / 4, w_max / 4
        rows.append({
            'case': note, 'inputs': n, 'distinct_keys': keys,
            'owner_WU': w_min, 'inflated_WU': w_max, 'added_WU': w_max - w_min,
            'owner_vB': vb_min, 'inflated_vB': vb_max,
            'feerate_retained': round(w_min / w_max, 4),
            'feerate_drop_pct': round(100 * (1 - w_min / w_max), 2),
            'owner_rbf_extra_fee_sat_at_1_sat_per_vB': round(vb_min, 1),
            'owner_rbf_extra_fee_sat_at_0.1_sat_per_vB': round(vb_min * 0.1, 1),
        })
    return rows


# ---- A. Z3: R6 admits many layouts per txid; CD admits exactly one --------
def z3_disclosure(n=8):
    g = [Int('g%d' % i) for i in range(n)]
    base = [And(x >= 0, x < n) for x in g]

    def r6(x):
        return [Or([And(g[j] == g[i], x[j]) for j in range(n)]) for i in range(n)]

    def cd(x):
        rules = [x[0]]
        for i in range(1, n):
            rules.append(x[i] == Not(Or([g[j] == g[i] for j in range(i)])))
        return rules

    def cnt(x):
        return Sum([If(v, 1, 0) for v in x])

    d = [Bool('d%d' % i) for i in range(n)]
    e = [Bool('e%d' % i) for i in range(n)]
    differ = Or([d[i] != e[i] for i in range(n)])
    res = {}

    def q(name, cons, expect):
        s = Solver()
        s.add(*cons)
        r = s.check()
        res[name] = str(r)
        if r != expect:
            FAIL.append('z3 %s: got %s, expected %s' % (name, r, expect))

    q('r6_two_layouts_same_txid', base + r6(d) + r6(e) + [differ], sat)
    q('r6_same_size_swap', base + r6(d) + r6(e) + [differ, cnt(d) == cnt(e)], sat)
    q('cd_two_layouts_same_txid', base + cd(d) + cd(e) + [differ], unsat)
    q('cd_layout_violates_r6', base + cd(d) + [Not(And(r6(d)))], unsat)
    q('r6_layout_lighter_than_cd', base + cd(d) + r6(e) + [cnt(e) < cnt(d)], unsat)
    o = Optimize()
    o.add(*(base + r6(d) + r6(e)))
    o.maximize(cnt(e) - cnt(d))
    o.check()
    extra = o.model().eval(cnt(e) - cnt(d)).as_long()
    res['r6_max_extra_disclosures'] = extra
    if extra != n - 1:
        FAIL.append('r6 max extra disclosures %d != %d' % (extra, n - 1))
    return res


# ---- B. signature-level malleability fuzz --------------------------------
def norm(s):
    return ''.join(c for c in s.lower() if c.isalnum())


def pick_mechs():
    enabled = list(oqs.get_enabled_sig_mechanisms())
    out = {}
    for label, want in [('ML-DSA-44', 'mldsa44'), ('Falcon-padded-512', 'falconpadded512')]:
        hit = [m for m in enabled if norm(m) == want]
        out[label] = hit[0] if hit else None
    slh = [m for m in enabled if 'sha2' in norm(m) and '128s' in norm(m)
           and ('slh' in norm(m) or 'sphincs' in norm(m))]
    slh.sort(key=lambda m: (1 if 'prehash' in norm(m) else 0,
                            0 if 'pure' in norm(m) else 1 if 'simple' in norm(m) else 2,
                            len(m)))
    out['SLH-DSA-SHA2-128s'] = slh[0] if slh else None
    return out


def safe_verify(s, msg, sig, pk):
    try:
        return bool(s.verify(msg, sig, pk))
    except Exception:
        return False


def fuzz(label, mech, expect_len):
    msg = hashlib.sha256(b'sitoshi/redteam/witness-malleability').digest()
    with oqs.Signature(mech) as s:
        pk = s.generate_keypair()
        sig = s.sign(msg)
        sig2 = s.sign(msg)
        L = len(sig)
        row = {'mechanism': mech, 'sig_len': L, 'expected_len': expect_len}
        if L != expect_len:
            FAIL.append('%s: sig length %d != %d' % (label, L, expect_len))
        if not safe_verify(s, msg, sig, pk):
            FAIL.append('%s: honest signature rejected' % label)
            return row
        tz = 0
        while tz < L and sig[L - 1 - tz] == 0:
            tz += 1
        same_len, len_changed = [], []
        tried = [0]
        t0 = time.perf_counter()

        def chk(m, tag):
            tried[0] += 1
            if m != sig and safe_verify(s, msg, m, pk):
                (same_len if len(m) == L else len_changed).append(tag)

        for b in range(L):
            m = bytearray(sig)
            m[b] ^= 1 << (b % 8)
            chk(bytes(m), 'flip byte %d bit %d' % (b, b % 8))
        edges = sorted(set(list(range(min(32, L))) + list(range(max(0, L - 32), L))))
        for b in edges:
            for bit in range(8):
                if bit == b % 8:
                    continue
                m = bytearray(sig)
                m[b] ^= 1 << bit
                chk(bytes(m), 'flip byte %d bit %d' % (b, bit))
        for b in range(L - tz, L):
            m = bytearray(sig)
            m[b] = 0xff
            chk(bytes(m), 'padding byte %d set to 0xff' % b)
        chk(sig + bytes([0]), 'append 0x00')
        chk(sig[:-1], 'truncate 1 byte')
        row.update({
            'mutations_tried': tried[0],
            'accepted_same_length': len(same_len),
            'accepted_same_length_examples': same_len[:5],
            'accepted_length_changed': len(len_changed),
            'accepted_length_changed_examples': len_changed[:5],
            'trailing_zero_bytes': tz,
            'signer_resign_differs': sig2 != sig,
            'fuzz_s': round(time.perf_counter() - t0, 2),
            'verdict': 'MALLEABLE (same-length third-party edit verifies)' if same_len
                       else 'no same-length malleation found under fuzz',
            'note': 'length-changing edits are refused by R5.2 exact-length rule before verify',
        })
        return row


def main():
    t0 = time.perf_counter()
    result = {'A_inflation': inflation_cases(), 'A_z3_disclosure_n8': z3_disclosure(8)}
    ver = getattr(oqs, 'oqs_version', None)
    result['liboqs_version'] = ver() if callable(ver) else 'unknown'
    mechs = pick_mechs()
    fz, skipped = {}, []
    for label, L in [('ML-DSA-44', 2420), ('Falcon-padded-512', 666), ('SLH-DSA-SHA2-128s', 7856)]:
        if mechs.get(label) is None:
            skipped.append(label)
            continue
        fz[label] = fuzz(label, mechs[label], L)
    result['B_signature_fuzz'] = fz
    result['skipped'] = skipped
    result['elapsed_s'] = round(time.perf_counter() - t0, 2)
    result['failures'] = FAIL
    result['scope'] = ('Weight model calibrated to Turn 9/15/20 receipts; Z3 over all group '
                       'assignments of 8 inputs; liboqs byte-mutation fuzz, one key per scheme. '
                       'Mempool effect assumes Core first-seen same-txid policy (no witness replacement).')
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, 'w') as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))
    for r in result['A_inflation']:
        print('[A] %-22s owner=%d WU inflated=%d WU feerate -%.2f%%' % (
            r['case'], r['owner_WU'], r['inflated_WU'], r['feerate_drop_pct']))
    print('[A] z3 %s' % json.dumps(result['A_z3_disclosure_n8']))
    for label, r in fz.items():
        print('[B] %-18s tried=%s same-length accepted=%s len-changed accepted=%s trailing-zero=%s' % (
            label, r.get('mutations_tried'), r.get('accepted_same_length'),
            r.get('accepted_length_changed'), r.get('trailing_zero_bytes')))
    for label in skipped:
        print('[SKIP] %s not enabled in this liboqs build' % label)
    if FAIL:
        print('[FAIL] ' + '; '.join(FAIL))
        sys.exit(1)
    print('[PASS] model reproduces Turn 9/15; CD unique and minimal (UNSAT); fuzz complete')


if __name__ == '__main__':
    main()
