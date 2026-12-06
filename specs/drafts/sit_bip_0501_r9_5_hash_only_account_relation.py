#!/usr/bin/env python3
'''SIT-BIP-0501 R9.5: hash-only SR-1H account relation (answers Red-Team SR1-F38 and SR1-F39).

Problem. R9.1/R9.4 asked the proof to show k_acct*G = K_acct for a private scalar. F38 showed
that step needs >= 501,573 AND bits in a binary VOLE; F39 showed an F_p bridge alone costs
65,536 bits. Either way the witness overflows l_max = 228,093 bits (tau = 14).

Route around it. In BIP-32, k_acct = k_par + I_L and c_acct = I_R, where
I_L || I_R = HMAC-SHA512(c_par, 0x00 || ser256(k_par) || ser32(account)). Publish I_L. The
proof then needs no curve arithmetic at all: it shows knowledge of a key and message that
hash to the published 64 bytes. The verifier does no extra elliptic-curve work either.

Rule text (replaces R9.3-5; everything else in R9.3 is unchanged):
 R9.5-1 Statement wire, 110 + 9n bytes: R9.3 wire with I_L (32 bytes) inserted after c_acct:
        purpose | coin_type | account_index | K_acct (33) | c_acct (32) | I_L (32) | n | claims.
 R9.5-2 Private relation under D: there exist 32-byte strings (c_par, x) with
        HMAC-SHA512(c_par, 0x00 || x || ser32(account_index)) = I_L || c_acct.
        The circuit does no secp256k1 arithmetic and no scalar range checks, and K_par appears nowhere.
 R9.5-3 D = TaggedHash(Sitoshi/SR1H/BIP86/statement/v5, genesis | wire | per-claim fields | m_i), so
        I_L is an authenticated public input. The verifier does NOT check I_L against any curve point:
        no authenticated point exists to check it against.
 R9.5-4 Soundness target. The forger chooses x and I_L freely, so the binding target is c_acct
        (256 bits). Generic cost: 2^(256-t) classical, ~2^((256-t)/2) Grover iterations of a
        4-compression HMAC, for 2^t simultaneous targets. Red-Team must compare this with F32.
 R9.5-5 Disclosure. K_par = K_acct - I_L*G becomes derivable. k_par, k_acct, c_par stay secret
        classically. Two R9.5 proofs from different accounts of one wallet reveal the same K_par
        and are therefore linkable. Wallets must warn about this.
 R9.5-6 Pricing and activation: R9.1 debit W_SR1 = max(B, ceil(4e6 T/(1.2P))) with T a measured
        full native verify (F36). SR-1H stays non-activatable until F31-F36 close.
'''
import hashlib
import hmac
import json
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'regtest'))
sys.path.insert(0, str(ROOT / 'implementation' / 'redteam'))
import sr1h_bip86_funded_payment_binding as s  # noqa: E402  Turn 1713 EC/encoding helpers
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

T0 = time.time()
TAG = 'Sitoshi/SR1H/BIP86/statement/v5'
H = 0x80000000
PURPOSE = 0x80000056
COIN_TYPE = 0x80000000
ZERO = bytes(1)
X_PRIVATE_BITS = 256          # conservative: k_par counted as extra private input over R9's count
F38_PRIVATE_FLOOR = 705723
F39_FLOOR = 269686
STANDARD_TX_WU = 400000
BLOCK_CAP = 3998812
ACCOUNTS = (H, H + 1, H + 7, 2**32 - 1)
GENESIS = bytes.fromhex('0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206')


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def hmac512(key, msg):
    return hmac.digest(key, msg, 'sha512')


def relation(c_par, x, account_index, il, c_acct):
    '''R9.5-2, the only statement the proof establishes: SHA-512 only.'''
    if any(len(v) != 32 for v in (c_par, x, il, c_acct)):
        return False
    if not (H <= account_index < 2**32):
        return False
    return hmac512(c_par, ZERO + x + s.be(account_index, 4)) == il + c_acct


def derive(c_par, k_par, idx):
    d = hmac512(c_par, ZERO + s.be(k_par) + s.be(idx, 4))
    il = int.from_bytes(d[:32], 'big')
    require(il < s.N, 'fixture IL out of range')
    k_acct = (k_par + il) % s.N
    require(k_acct != 0, 'fixture zero child')
    return d[:32], d[32:], k_acct


def fixtures():
    out = []
    for i in range(16):
        seed = bytes([i])
        c_par = hashlib.sha256(b'SIT-R9.5/c_par' + seed).digest()
        k_par = int.from_bytes(hashlib.sha256(b'SIT-R9.5/k_par' + seed).digest(), 'big') % (s.N - 1) + 1
        idx = ACCOUNTS[i % 4]
        il, c_acct, k_acct = derive(c_par, k_par, idx)
        out.append({'c_par': c_par, 'k_par': k_par, 'idx': idx, 'il': il, 'c_acct': c_acct,
                    'k_acct': k_acct, 'K_acct': s.mul(k_acct)})
    return out


def wire(f, il=None, claims=((0, 0, 0),)):
    il = f['il'] if il is None else il
    head = (s.be(PURPOSE, 4) + s.be(COIN_TYPE, 4) + s.be(f['idx'], 4) + s.compressed(f['K_acct'])
            + f['c_acct'] + il + bytes([len(claims)]))
    return head + b''.join(s.le(i, 4) + bytes([b]) + s.be(c, 4) for i, b, c in claims)


def proof_input(w, n):
    return s.tagged(TAG, GENESIS + w + bytes(32) * n)


def flip(b, bit=0):
    a = bytearray(b)
    a[bit // 8] ^= 1 << (bit % 8)
    return bytes(a)


def neg(p):
    return (p[0], (-p[1]) % s.P)


def tx_weight(n, proof_bytes):
    # Linear fit to Turn 1723's published table (B = 30,000): 30,296 + 176 n, +8 WU once the
    # input-count varint widens; +32 WU for the I_L field added by R9.5-1.
    return proof_bytes + 296 + 176 * n + (8 if n + 1 >= 253 else 0) + 32


def vole_bytes(tau, width):
    return -(-(tau * width + (tau - 1) * f38.TWO_LAMBDA) // 8)


def main():
    fx = fixtures()

    honest = sum(relation(f['c_par'], s.be(f['k_par']), f['idx'], f['il'], f['c_acct']) for f in fx)
    require(honest == 16, 'honest relation must hold 16/16')

    consistent = sum(s.plus(s.mul(f['k_par']), s.mul(int.from_bytes(f['il'], 'big'))) == f['K_acct'] for f in fx)
    require(consistent == 16, 'published I_L must equal BIP-32 IL')

    rejected = 0
    total_mut = 0
    for j, f in enumerate(fx):
        x = s.be(f['k_par'])
        muts = [
            (f['c_par'], x, f['idx'], flip(f['il'], j * 13 % 256), f['c_acct']),
            (f['c_par'], x, f['idx'], f['il'], flip(f['c_acct'], j * 7 % 256)),
            (f['c_par'], x, f['idx'] ^ 1, f['il'], f['c_acct']),
            (flip(f['c_par'], j * 11 % 256), x, f['idx'], f['il'], f['c_acct']),
            (f['c_par'], flip(x, j * 5 % 256), f['idx'], f['il'], f['c_acct']),
            (f['c_par'], x, f['idx'] & 0x7FFFFFFF, f['il'], f['c_acct']),
        ]
        for m in muts:
            total_mut += 1
            rejected += not relation(*m)
    require(rejected == total_mut == 96, 'every mutation must fail the relation')

    d_bound = sum(proof_input(wire(f), 1) != proof_input(wire(f, il=flip(f['il'])), 1) for f in fx)
    require(d_bound == 16, 'I_L must be bound into D')
    require(all(len(wire(f)) == 110 + 9 for f in fx), 'wire length 110 + 9n')

    secret_free = sum(all(sec not in wire(f) for sec in (s.be(f['k_par']), s.be(f['k_acct']), f['c_par'])) for f in fx)
    require(secret_free == 16, 'wire must not carry any secret')

    kpar_derivable = sum(s.plus(f['K_acct'], neg(s.mul(int.from_bytes(f['il'], 'big')))) == s.mul(f['k_par']) for f in fx)
    require(kpar_derivable == 16, 'disclosure check')

    f0 = fx[0]
    il_b, _, k_b = derive(f0['c_par'], f0['k_par'], H + 1)
    link = s.plus(s.mul(k_b), neg(s.mul(int.from_bytes(il_b, 'big')))) == s.plus(f0['K_acct'], neg(s.mul(int.from_bytes(f0['il'], 'big'))))
    require(link, 'cross-account linkage expected')

    width = f38.R9_WITNESS + X_PRIVATE_BITS
    best, rows = f38.frontier(f38.P_T1710)
    lmax = rows[best][2]
    require((best, lmax) == (14, 228093), 'must reproduce F38 frontier')
    require(f38.z3_check(best, width, f38.P_T1710) == z3.sat, 'width must be admissible at tau=14')
    fit_taus = [t for t in range(1, f38.K + 1) if f38.z3_check(t, width, f38.P_T1710) == z3.sat]
    b12, r12 = f38.frontier(f38.P_T1712)
    l12 = r12[b12][2]
    fits12 = width <= l12 and f38.z3_check(b12, width, f38.P_T1712) == z3.sat
    require(fits12, 'width must also fit the Turn 1712 re-timed frontier')

    for n, published in ((64, 41560), (128, 52824), (255, 75184)):
        require(tx_weight(n, 30000) - 32 == published, f'fit to Turn 1723 table at n={n}')

    panels = []
    for label, tau in (('P_T1710', best), ('P_T1712', b12)):
        B = vole_bytes(tau, width)
        require(B <= f38.CAP, f'proof bytes at tau={tau}')
        n_max = max(n for n in range(1, 256) if tx_weight(n, B) <= STANDARD_TX_WU)
        per_block = BLOCK_CAP // tx_weight(n_max, B)
        panels.append({'timing': label, 'tau': tau, 'proof_bytes': B, 'n_max_standard': n_max,
                       'tx_weight': tx_weight(n_max, B), 'proofs_per_block_wire_bound': per_block,
                       'inputs_per_day_wire_bound': per_block * n_max * 144})

    forgery = [{'log2_targets': t, 'classical_log2_hmac': 256 - t, 'grover_log2_iterations': (256 - t) / 2,
                'sha512_compressions_per_hmac': 4} for t in (0, 20, 32)]

    out = {
        'draft': 'SIT-BIP-0501 R9.5 hash-only account relation',
        'relation': {'honest': honest, 'bip32_consistent': consistent, 'mutations_rejected': f'{rejected}/{total_mut}',
                     'I_L_bound_in_D': d_bound, 'wire_secret_free': secret_free},
        'disclosure': {'K_par_derivable': kpar_derivable, 'same_wallet_accounts_linkable': link},
        'width': {'witness_bits': width, 'l_max_T1710': lmax, 'tau': best, 'slack_bits': lmax - width,
                  'admissible_taus_T1710': len(fit_taus), 'l_max_T1712': l12, 'tau_T1712': b12,
                  'vs_F38_floor': F38_PRIVATE_FLOOR, 'vs_F39_floor': F39_FLOOR},
        'panels': panels,
        'forgery_target_c_acct_256': forgery,
        'findings': [
            f'F38/F39 width CLOSED by removal: the proof contains no secp256k1 step and no F_p bridge; witness {width} bits <= l_max {lmax} (tau={best}), slack {lmax - width}; {len(fit_taus)} tree counts admissible.',
            f'Turn 1712 re-timed frontier: l_max {l12} at tau={b12}; the width still fits.',
            'Relation holds 16/16 and matches BIP-32 (k_par*G + I_L*G = K_acct) 16/16; 96/96 mutations rejected; I_L changes D 16/16; no secret bytes appear on the wire.',
            'Trade-off 1: the forger chooses x and I_L freely, so the target is the 256-bit c_acct alone. Red-Team must rule whether this matches the F32 multi-target bound.',
            'Trade-off 2: K_par becomes derivable (16/16), and two R9.5 proofs from one wallet are linkable. Classical secrecy of k_par, k_acct and c_par is unaffected.',
            'Still open: F36. CPU here models leaf expansion only; a measured full native verifier (seed openings + columns + QuickSilver over the HMAC circuit) at tau 14 or 15 must meet 1.2P/10.'
        ],
        'scope': 'Relation checked directly in Python, not proven. Width and bytes use the F38 model imported unchanged. Throughput is wire-bound and ignores F36 CPU. Synthetic wallets; no bitcoind.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f'PASS: R9.5 width {width} <= {lmax} (tau={best}); T1712 {l12} (tau={b12}); 96/96 mutations rejected; n_max {panels[0]["n_max_standard"]} claims at {panels[0]["proof_bytes"]} B')


if __name__ == '__main__':
    main()
