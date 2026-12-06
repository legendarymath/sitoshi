#!/usr/bin/env python3
'''SIT-BIP-0501 R9.7: fused-carry arithmetization of the R9.5 hash-only relation (answers Red-Team SR1-F40).

Problem. SR1-F40 (Turn 1736): R9.5 priced its width from R9's circuit, where k_par and H_in were public.
With both private, the floor is 214,729 ANDs + 512 = 215,241 bits, above the Turn 1712 limit of 212,870 bits
(tau = 15). Publishing H_in still leaves about 219,017 bits. Publishing c_par or the pad midstates is NOT
allowed: a quantum forger recovers k_par from K_par = K_acct - I_L*G by Shor. c_par, and every value that
would let someone recompute the HMAC from it, must stay private (R9.6/F41 known-k_par mode).

Route around it. Keep the statement. Change only how the circuit is arithmetized. A chain of 2-input
adders needs k-1 carries per bit position to add k words mod 2^64. A fused k-input adder commits the column
carry as an integer in ceil(log2 k) bits. Each committed carry bit is the GF(2) polynomial
bit_{j+1}(sum x_i + c_in). By Lucas's theorem this is the elementary symmetric polynomial e_{2^(j+1)} over the
multiset {x_i, c0, c1, c1, c2 x4}. Its multilinear degree is at most 8 for k <= 8. QuickSilver over VOLE-in-the-head
checks degree-d constraints using d-1 extra masks; committed width counts committed bits, not products.

Rule text (replaces the circuit description in R9.5-2; R9.5-1, -3, -5, -6 and R9.6 are unchanged):
 R9.7-1 Circuit. SHA-512 inside HMAC uses fused additions:
        e' = d + h + S1(e) + Ch + K_t + W_t,  a' = h + S1(e) + Ch + K_t + W_t + S0(a) + Maj,
        W_t = W_t-16 + s0 + W_t-7 + s1, and 2-input feed-forward. Constants fold into one word.
 R9.7-2 Commitments. For each fused add with k non-constant-folded inputs, the prover commits 63*ceil(log2 k) carry bits.
        Sum bits are linear (parity) and are not committed. Ch and Maj are committed only when nonlinear (64 bits).
 R9.7-3 Constraints. Each committed carry bit gives one constraint of degree at most 8.
        The width adds (d_max - 1)*2*lambda mask bits.
 R9.7-4 Width admission. A proof is admissible only if its committed width fits the F38 frontier at the
        current measured P (Turn 1712: 212,870 bits). Verifier CPU (F36) is debited under R9.1 and must be measured natively.
'''
import hashlib
import hmac
import json
import math
import random
import sys
import time
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'redteam'))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

M64 = (1 << 64) - 1
KEY_BITS = 256
X_BITS = 256
F40_FLOOR = 215241
F40_FIX_EST = 219017
R95_CLAIMED = 204406
STANDARD_TX_WU = 400000
BLOCK_CAP = 3998812
FIXTURES = 8
RECORDS = 96


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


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


def lin(w, f):
    return (f(w[0]), w[1])


def words_of(b):
    return [int.from_bytes(b[8 * i:8 * i + 8], 'big') for i in range(len(b) // 8)]


def wbytes(ws):
    return b''.join(v.to_bytes(8, 'big') for v, _ in ws)


# ------------------------------------------------------------------ column lemma (exhaustive)
def column_lemma(k):
    nb = (k - 1).bit_length()
    n = k + nb
    xmask = (1 << k) - 1
    polys, degs, monos = [], [], 0
    for j in range(nb):
        tt = [((bin(a & xmask).count('1') + (a >> k)) >> (j + 1)) & 1 for a in range(1 << n)]
        anf = tt[:]
        for i in range(n):
            for a in range(1 << n):
                if (a >> i) & 1:
                    anf[a] ^= anf[a ^ (1 << i)]
        ms = [m for m in range(1 << n) if anf[m]]
        monos += len(ms)
        degs.append(max((bin(m).count('1') for m in ms), default=0))
        polys.append(ms)
    cases = 0
    for a in range(1 << n):
        s = bin(a & xmask).count('1') + (a >> k)
        require(s >> (nb + 1) == 0, 'column sum must fit nb+1 bits for every carry-in pattern')
        q = 0
        for j, ms in enumerate(polys):
            v = 0
            for m in ms:
                if (m & a) == m:
                    v ^= 1
            q |= v << j
        for cout in range(1 << nb):
            cases += 1
            accept_poly = (cout == q)
            accept_int = (s == (s & 1) + 2 * cout)
            require(accept_poly == accept_int, f'column lemma k={k} a={a} cout={cout}')
    return {'k': k, 'carry_bits': nb, 'max_degree': max(degs), 'monomials': monos, 'cases': cases}


# ------------------------------------------------------------------ word-level accounting
class Acc:
    def __init__(self, fused, rng):
        self.fused = fused
        self.bits = {'add': 0, 'ch': 0, 'maj': 0}
        self.shapes = {}
        self.records = []
        self.rng = rng

    def add(self, ops):
        priv = [v for v, p in ops if p]
        const = sum(v for v, p in ops if not p) & M64
        total = sum(v for v, _ in ops) & M64
        if not priv:
            return (total, False)
        words = priv + ([const] if const else [])
        k = len(words)
        if k == 1:
            return (total, True)
        nb = (k - 1).bit_length()
        self.bits['add'] += 63 * nb if self.fused else 63 * (k - 1)
        self.shapes[k] = self.shapes.get(k, 0) + 1
        if self.fused:
            z, carries = column_add(words, k, nb)
            require(z == total, 'fused column adder must equal native sum')
            if len(self.records) < RECORDS and self.rng.random() < 0.2:
                self.records.append((words, nb, carries))
        return (total, True)

    def ch(self, e, f, g):
        v = ((e[0] & f[0]) ^ (~e[0] & g[0])) & M64
        p = e[1] or f[1] or g[1]
        if e[1] and (f[1] or g[1]):
            self.bits['ch'] += 64
        return (v, p)

    def maj(self, a, b, c):
        v = (a[0] & b[0]) ^ (a[0] & c[0]) ^ (b[0] & c[0])
        np_ = a[1] + b[1] + c[1]
        if np_ >= 2:
            self.bits['maj'] += 64
        return (v, np_ > 0)

    def total(self):
        return sum(self.bits.values())


def column_add(words, k, nb):
    c, z, carries = 0, 0, []
    for i in range(64):
        s = sum((w >> i) & 1 for w in words) + c
        z |= (s & 1) << i
        if i < 63:
            c = s >> 1
            require(c <= k - 1 and c < (1 << nb), 'carry range')
            carries.append(c)
    return z, carries


def column_ok(words, cin, cout, i, nb):
    s = sum((w >> i) & 1 for w in words) + cin
    return (s >> 1) == cout and (s >> (nb + 1)) == 0


def compress(acc, h, w16):
    w = list(w16)
    for t in range(16, 80):
        s0 = lin(w[t - 15], lambda x: rotr(x, 1) ^ rotr(x, 8) ^ (x >> 7))
        s1 = lin(w[t - 2], lambda x: rotr(x, 19) ^ rotr(x, 61) ^ (x >> 6))
        w.append(acc.add([w[t - 16], s0, w[t - 7], s1]))
    a, b, c, d, e, f, g, hh = h
    for t in range(80):
        S1 = lin(e, lambda x: rotr(x, 14) ^ rotr(x, 18) ^ rotr(x, 41))
        S0 = lin(a, lambda x: rotr(x, 28) ^ rotr(x, 34) ^ rotr(x, 39))
        ch = acc.ch(e, f, g)
        mj = acc.maj(a, b, c)
        K = (KC[t], False)
        if acc.fused:
            e2 = acc.add([d, hh, S1, ch, K, w[t]])
            a2 = acc.add([hh, S1, ch, K, w[t], S0, mj])
        else:
            t1 = acc.add([hh, S1, ch, K, w[t]])
            t2 = acc.add([S0, mj])
            e2 = acc.add([d, t1])
            a2 = acc.add([t1, t2])
        hh, g, f, e, d, c, b, a = g, f, e, e2, c, b, a, a2
    return [acc.add([x, y]) for x, y in zip(h, [a, b, c, d, e, f, g, hh])]


def hmac_circuit(fused, h_in_public, key, x, acct, rng):
    acc = Acc(fused, rng)
    kb = key + bytes(96)
    iv = [(v, False) for v in IV]
    ipw = [(v, i < 4) for i, v in enumerate(words_of(bytes(b ^ 0x36 for b in kb)))]
    opw = [(v, i < 4) for i, v in enumerate(words_of(bytes(b ^ 0x5c for b in kb)))]
    IS = compress(acc, iv, ipw)
    OS = compress(acc, iv, opw)
    m = bytes(1) + x + acct.to_bytes(4, 'big')
    blk = m + b'\x80' + bytes(111 - len(m)) + ((128 + len(m)) * 8).to_bytes(16, 'big')
    mw = [(v, i <= 4) for i, v in enumerate(words_of(blk))]
    H = compress(acc, IS, mw)
    hin = wbytes(H)
    oblk = hin + b'\x80' + bytes(111 - 64) + ((128 + 64) * 8).to_bytes(16, 'big')
    ow = [(v, i < 8 and not h_in_public) for i, v in enumerate(words_of(oblk))]
    out = compress(acc, OS, ow)
    ok = (wbytes(out) == hmac.digest(key, m, 'sha512')
          and hin == hashlib.sha512(bytes(b ^ 0x36 for b in kb) + m).digest())
    return acc, ok


def fit(width):
    row = {'width_bits': width}
    for label, p in (('P_T1710', f38.P_T1710), ('P_T1712', f38.P_T1712)):
        taus = [t for t in range(1, f38.K + 1) if f38.z3_check(t, width, p) == z3.sat]
        cell = {'sat_taus': len(taus)}
        if taus:
            t0 = min(taus)
            cell['min_tau'] = t0
            cell['proof_bytes_min_tau'] = -(-(t0 * width + (t0 - 1) * f38.TWO_LAMBDA) // 8)
        row[label] = cell
    return row


def tx_weight(n, proof_bytes):
    return proof_bytes + 296 + 176 * n + (8 if n + 1 >= 253 else 0) + 32  # R9.5 wire, unchanged


def main():
    rng = random.Random(1739)
    lemmas = [column_lemma(k) for k in range(2, 9)]
    dmax_all = max(l['max_degree'] for l in lemmas)
    require(dmax_all <= 8, 'constraint degree must be <= 8 for k <= 8')

    configs = {'R95_standard_private_Hin': (False, False), 'R95_standard_public_Hin': (False, True),
               'R97_fused_private_Hin': (True, False), 'R97_fused_public_Hin': (True, True)}
    counts, shapes, recs = {}, {}, []
    for name, (fused, hp) in configs.items():
        best = None
        for n in range(FIXTURES):
            s = hashlib.sha512(b'Sitoshi/R9.7/fixture/%d' % n).digest()
            acc, ok = hmac_circuit(fused, hp, s[:32], s[32:], 0x80000000 + n, rng)
            require(ok, name + ' must equal hashlib HMAC-SHA512 and inner digest')
            if best is None or acc.total() > best.total():
                best = acc
            if fused and n == 0 and not hp:
                recs = acc.records
        counts[name] = dict(best.bits, total=best.total())
        shapes[name] = {str(k): v for k, v in sorted(best.shapes.items())}

    used_k = sorted({int(k) for nm in configs if configs[nm][0] for k in shapes[nm]})
    require(max(used_k) <= 8, 'fused shapes must be covered by the lemma')
    dmax = max(l['max_degree'] for l in lemmas if l['k'] in used_k)
    masks = (dmax - 1) * f38.TWO_LAMBDA

    passed = rejected = 0
    for words, nb, carries in recs:
        good = all(column_ok(words, carries[i - 1] if i else 0, carries[i], i, nb) for i in range(63))
        passed += good
        i = rng.randrange(63)
        bad = list(carries)
        bad[i] ^= 1 << rng.randrange(nb)
        rejected += not column_ok(words, bad[i - 1] if i else 0, bad[i], i, nb)
    require(len(recs) >= 16 and passed == rejected == len(recs), 'honest carries accepted, flipped carries rejected')

    widths = {}
    for name, (fused, _) in configs.items():
        widths[name] = counts[name]['total'] + KEY_BITS + X_BITS + (masks if fused else 0)
    fits = {k: fit(v) for k, v in widths.items()}

    b10, r10 = f38.frontier(f38.P_T1710)
    b12, r12 = f38.frontier(f38.P_T1712)
    l10, l12 = r10[b10][2], r12[b12][2]
    require((b10, l10) == (14, 228093) and l12 == 212870, 'F38 frontiers')
    require(widths['R95_standard_private_Hin'] > l12 and fits['R95_standard_private_Hin']['P_T1712']['sat_taus'] == 0,
            'standard accounting must reproduce F40: R9.5 does not fit T1712')
    require(widths['R97_fused_private_Hin'] < widths['R95_standard_private_Hin'], 'fused must be smaller')
    w97 = widths['R97_fused_private_Hin']
    require(w97 <= l12 and fits['R97_fused_private_Hin']['P_T1712']['sat_taus'] > 0,
            'R9.7 with private H_in must fit the Turn 1712 frontier')
    require(fits['R97_fused_private_Hin']['P_T1710']['sat_taus'] > 0, 'R9.7 must fit the Turn 1710 frontier')

    panels = []
    for label in ('P_T1710', 'P_T1712'):
        cell = fits['R97_fused_private_Hin'][label]
        B = cell['proof_bytes_min_tau']
        require(B <= f38.CAP, 'proof bytes within F38 cap')
        n_max = max(n for n in range(1, 256) if tx_weight(n, B) <= STANDARD_TX_WU)
        per_block = BLOCK_CAP // tx_weight(n_max, B)
        panels.append({'timing': label, 'tau': cell['min_tau'], 'proof_bytes': B, 'n_max_standard': n_max,
                       'tx_weight': tx_weight(n_max, B), 'proofs_per_block_wire_bound': per_block})

    constraints = counts['R97_fused_private_Hin']['add']
    findings = [
        'SR1-F40 reproduced by an independent word-level count: standard R9.5 needs %d bits (Red-Team floor %d, model %s), above %d.' % (
            widths['R95_standard_private_Hin'], F40_FLOOR, '229,852', l12),
        'R9.7 fused-carry width %d bits with H_in private (incl. %d mask bits for degree %d): %d below the Turn 1712 limit, %d below the F40 floor.' % (
            w97, masks, dmax, l12 - w97, F40_FLOOR - w97),
        'Publishing H_in is unnecessary: the private-H_in R9.7 circuit already fits; the public-H_in variant (%d bits) is reported only for comparison.' % widths['R97_fused_public_Hin'],
        'Column lemma exhaustive for k=2..8 over every carry-in pattern (%d cases): polynomial acceptance equals the integer column relation; max degree %d.' % (
            sum(l['cases'] for l in lemmas), dmax_all),
        'Statement, wire, D binding and the R9.6/F41 forgery bound are unchanged; c_par stays private (publishing it would let a Shor forger, who knows k_par, prove).',
        'Still open: F36. %d carry constraints of degree <= %d need a measured native QuickSilver verifier at tau %d/%d under the R9.1 debit.' % (
            constraints, dmax, panels[0]['tau'], panels[1]['tau'])]
    out = {
        'draft': 'SIT-BIP-0501 R9.7 fused-carry arithmetization of the R9.5 relation',
        'column_lemmas': lemmas,
        'committed_bits': counts,
        'fused_add_shapes_k': shapes,
        'widths': widths,
        'frontier_fits': fits,
        'frontiers': {'l_max_T1710': l10, 'tau_T1710': b10, 'l_max_T1712': l12, 'tau_T1712': b12},
        'mutation': {'records': len(recs), 'honest_accepted': passed, 'flipped_rejected': rejected},
        'panels_R97_private_Hin': panels,
        'references': {'r95_claimed': R95_CLAIMED, 'f40_floor': F40_FLOOR, 'f40_fix_estimate': F40_FIX_EST},
        'findings': findings,
        'scope': 'Word-level privacy folding (conservative versus bit-level folding). Width and bytes use the F38 model unchanged. The F38 l_max was calibrated on degree-2 gate checks, so degree-8 verifier CPU is unmeasured (F36). Synthetic keys; no bitcoind.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: R9.7 width %d <= T1712 %d (standard R9.5 %d unsat); degree %d; lemma k=2..8 exhaustive; %d/%d carry mutations rejected' % (
        w97, l12, widths['R95_standard_private_Hin'], dmax, rejected, len(recs)))


if __name__ == '__main__':
    main()
