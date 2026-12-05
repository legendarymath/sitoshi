#!/usr/bin/env python3
"""SIT-BIP-0001 v0.7 draft rules DR-1..DR-4: recovery evidence for dormant
hashed-pubkey outputs (P2PKH / P2WPKH / P2SH-P2WPKH) that never enrolled.

NORMATIVE TEXT (Architect draft)

DR-1 Admissible evidence. Quantum-era evidence that authorizes spending a
     dormant hashed-pubkey output that never enrolled is ADMISSIBLE only if all
     of the following hold:
     (a) its root secret is not derivable from any of these views: chain-only,
         exported account xpub, address reuse, PSBT BIP32-derivation fields,
         PSBT_GLOBAL_XPUB, or a CRQC query against any disclosed public key;
     (b) it binds the specific funded outpoint and destination;
     (c) the carrying transaction fits MAX_STANDARD_TX_WEIGHT (400,000 WU).
DR-2 Locator. A wallet that receives a sponsored CR-R4 commitment SHOULD save
     the sponsor's change scriptPubKey in its backup as the primary locator
     (Turn 837: 34 B, +0 WU). The 1,000-sat owner marker output (Turn 833:
     +124 WU, +62 sat) is an OPTIONAL fallback.
DR-3 Citation scope. HASH160-preimage proofs (Turn 832) and xpub-rooted HD
     proofs (Turn 825) are informative research only. They MUST NOT be cited
     as authorization in rule text.
DR-4 Non-confiscation. As long as CR-R4 is the only class that satisfies
     DR-1, SIT-BIP-0001 MUST NOT freeze or restrict classical spends of
     dormant hashed-pubkey outputs that never enrolled. SIT-BIP-0401
     throttling stays informative confirmation advice.

This script (1) runs BIP32 to check DR-1(a)'s forgeability input on the
BIP84 'abandon...about' wallet, (2) computes BIP141 weights of the measured
proofs, and (3) asks Z3 whether any class other than CR-R4 is admissible.
"""
import hashlib, hmac, json, sys

# ---------------- secp256k1 / BIP32 (pure Python) ----------------
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def padd(a, b):
    if a is None: return b
    if b is None: return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0: return None
    if a == b:
        l = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        l = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (l * l - a[0] - b[0]) % P
    return (x, (l * (a[0] - x) - a[1]) % P)

def pmul(k, pt=G):
    r = None
    while k:
        if k & 1: r = padd(r, pt)
        pt = padd(pt, pt); k >>= 1
    return r

def ser(pt):
    return bytes([2 + (pt[1] & 1)]) + pt[0].to_bytes(32, 'big')

def hmac512(k, d):
    return hmac.new(k, d, hashlib.sha512).digest()

def ckd_priv(k, c, i):
    if i >= 2**31:
        data = b'\x00' + k.to_bytes(32, 'big') + i.to_bytes(4, 'big')
    else:
        data = ser(pmul(k)) + i.to_bytes(4, 'big')
    I = hmac512(c, data)
    return (int.from_bytes(I[:32], 'big') + k) % N, I[32:]

def ckd_pub(K, c, i):
    assert i < 2**31, 'hardened child is not derivable from public data'
    I = hmac512(c, ser(K) + i.to_bytes(4, 'big'))
    return padd(pmul(int.from_bytes(I[:32], 'big')), K), I[32:]

B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58check_decode(s):
    n = 0
    for ch in s: n = n * 58 + B58.index(ch)
    raw = n.to_bytes((n.bit_length() + 7) // 8, 'big')
    raw = b'\x00' * (len(s) - len(s.lstrip('1'))) + raw
    body, chk = raw[:-4], raw[-4:]
    ok = hashlib.sha256(hashlib.sha256(body).digest()).digest()[:4] == chk
    return body, ok

def hash160(b):
    try:
        return hashlib.new('ripemd160', hashlib.sha256(b).digest()).hexdigest()
    except Exception:
        return None

H = 2**31
MNEMONIC = ' '.join(['abandon'] * 11 + ['about'])
BIP84_ZPUB = ('zpub6rFR7y4Q2AijBEqTUquhVz398htDFrtymD9xYYfG1m4wAcvPhXNfE3EfH1r1'
              'ADqtfSdVCToUG868RvUUkgDKf31mGDtKsAYz2oz2AGutZYs')
BIP84_FIRST_PUB = '0330d54fd0dd420a6e5f8d3624f5f3482cae350f79d5f0753bf5beef9c2d91af3c'

def xpub_forgery_check(n_children=5):
    seed = hashlib.pbkdf2_hmac('sha512', MNEMONIC.encode(), b'mnemonic', 2048)
    I = hmac512(b'Bitcoin seed', seed)
    k, c = int.from_bytes(I[:32], 'big'), I[32:]
    for i in (84 + H, 0 + H, 0 + H):
        k, c = ckd_priv(k, c, i)
    acct_K, acct_c = pmul(k), c          # exactly what an exported xpub reveals
    ek, ec = ckd_priv(k, c, 0)           # owner path (private)
    eK, eC = ckd_pub(acct_K, acct_c, 0)  # attacker path (xpub only)
    rows = []
    for i in range(n_children):
        owner = ser(pmul(ckd_priv(ek, ec, i)[0]))
        attacker = ser(ckd_pub(eK, eC, i)[0])
        rows.append({'index': i, 'match': owner == attacker,
                     'pubkey': owner.hex(), 'hash160': hash160(owner)})
    body, chk_ok = b58check_decode(BIP84_ZPUB)
    vector_match = (chk_ok and len(body) == 78 and body[13:45] == acct_c
                    and body[45:78] == ser(acct_K))
    return {
        'children_checked': n_children,
        'xpub_path_equals_seed_path': sum(r['match'] for r in rows),
        'bip84_account_zpub_match': bool(vector_match),
        'bip84_first_pubkey_match': rows[0]['pubkey'] == BIP84_FIRST_PUB,
        'rows': rows,
    }

# ---------------- BIP141 weight of a recovery spend ----------------
CONSENSUS_WU, STANDARD_WU = 4_000_000, 400_000
STRIPPED_1IN_1OUT = 4 + 1 + 41 + 1 + 31 + 4   # 82 B, P2WPKH-sized output

def varint_len(n):
    return 1 if n < 0xfd else 3 if n <= 0xffff else 5 if n <= 0xffffffff else 9

def recovery_tx_weight(proof_bytes):
    witness = 2 + 1 + varint_len(proof_bytes) + proof_bytes
    return STRIPPED_1IN_1OUT * 4 + witness

def max_proof_under(limit):
    lo, hi = 0, limit
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if recovery_tx_weight(mid) <= limit: lo = mid
        else: hi = mid - 1
    return lo

VIEWS = ['chain_only', 'account_xpub', 'address_reuse', 'psbt_derivation',
         'psbt_global_xpub', 'crqc_on_disclosed_key']

# Measured inputs, cited by turn. tx_weight=None means a proof that is carried in the witness.
CLASSES = {
    'E0_cr_r4_precrqc_commitment': {
        'source': 'Turns 831/833/837 regtest', 'proof_bytes': 0, 'tx_weight': 616,
        'forgeable_under': [], 'binds_output': True},
    'E1_hash160_preimage_proof': {
        'source': 'Turn 832 size; Turn 836 forgery', 'proof_bytes': 11_012_643, 'tx_weight': None,
        'forgeable_under': ['account_xpub', 'address_reuse', 'psbt_derivation', 'psbt_global_xpub'],
        'binds_output': True},
    'E2_xpub_rooted_hd_proof': {
        'source': 'Turn 825 forgery', 'proof_bytes': None, 'tx_weight': None,
        'forgeable_under': ['account_xpub', 'psbt_global_xpub', 'crqc_on_disclosed_key'],
        'binds_output': True},
    'E3_seed_to_first_hardened': {
        'source': 'Turn 826', 'proof_bytes': 9_755_143, 'tx_weight': None,
        'forgeable_under': [], 'binds_output': False},
    'E4_seed_to_master_hmac': {
        'source': 'Turn 820', 'proof_bytes': 3_307_784, 'tx_weight': None,
        'forgeable_under': [], 'binds_output': False},
}

def evaluate():
    out = {}
    for name, c in CLASSES.items():
        w = c['tx_weight']
        if w is None and c['proof_bytes'] is not None:
            w = recovery_tx_weight(c['proof_bytes'])
        fits_std = w is not None and w <= STANDARD_WU
        fits_cons = w is not None and w <= CONSENSUS_WU
        unforgeable = not c['forgeable_under']
        out[name] = {
            'source': c['source'], 'proof_bytes': c['proof_bytes'], 'tx_weight_wu': w,
            'fits_standard': fits_std, 'fits_consensus': fits_cons,
            'unforgeable_all_views': unforgeable, 'binds_output': c['binds_output'],
            'forgeable_under': c['forgeable_under'],
            'x_over_standard': None if w is None else round(w / STANDARD_WU, 2),
            'admissible_dr1': unforgeable and c['binds_output'] and fits_std,
        }
    return out

def z3_check(table):
    try:
        import z3
    except Exception:
        return {'available': False}
    s = z3.Solver()
    adm = {}
    for name, r in table.items():
        a = z3.Bool('adm_' + name)
        s.add(a == z3.And(z3.BoolVal(r['unforgeable_all_views']),
                          z3.BoolVal(r['binds_output']),
                          z3.BoolVal(r['fits_standard'])))
        adm[name] = a
    others = [v for k, v in adm.items() if not k.startswith('E0')]
    s.push(); s.add(z3.Or(*others)); alt = str(s.check()); s.pop()
    s.push(); s.add(adm['E0_cr_r4_precrqc_commitment']); e0 = str(s.check()); s.pop()
    # Is any proof size above E3/E4's measured bytes within the standard limit? (expect unsat)
    p = z3.Int('p')
    s.push()
    s.add(p >= min(3_307_784, 9_755_143), STRIPPED_1IN_1OUT * 4 + 2 + 1 + 5 + p <= STANDARD_WU)
    seed_fit = str(s.check()); s.pop()
    return {'available': True, 'non_e0_admissible': alt, 'e0_admissible': e0,
            'seed_rooted_measured_fits_standard': seed_fit}

def main():
    forge = xpub_forgery_check()
    table = evaluate()
    z = z3_check(table)
    max_std = max_proof_under(STANDARD_WU)
    max_cons = max_proof_under(CONSENSUS_WU)
    admissible = [k for k, r in table.items() if r['admissible_dr1']]

    assert forge['xpub_path_equals_seed_path'] == forge['children_checked'], forge
    assert admissible == ['E0_cr_r4_precrqc_commitment'], admissible
    assert recovery_tx_weight(max_std) <= STANDARD_WU < recovery_tx_weight(max_std + 1)
    assert table['E4_seed_to_master_hmac']['fits_consensus'] and not table['E4_seed_to_master_hmac']['fits_standard']
    assert not table['E1_hash160_preimage_proof']['fits_consensus']
    assert not table['E3_seed_to_first_hardened']['fits_consensus']
    if z.get('available'):
        assert z['non_e0_admissible'] == 'unsat' and z['e0_admissible'] == 'sat'
        assert z['seed_rooted_measured_fits_standard'] == 'unsat'

    locator = {'turn837_change_script_locator_bytes': 34, 'turn837_extra_wu': 616 - 616,
               'turn833_owner_marker_extra_wu': 740 - 616, 'turn833_owner_marker_extra_sat': 372 - 310,
               'turn837_candidate_blocks': 2, 'turn837_full_scan_blocks': 20}
    report = {
        'schema': 'sitoshi/dormant-recovery-evidence-rule/1',
        'rules': ['DR-1 admissible evidence', 'DR-2 sponsor change-script locator',
                  'DR-3 citation scope', 'DR-4 non-confiscation'],
        'xpub_forgery_bip32': {k: v for k, v in forge.items() if k != 'rows'},
        'xpub_forgery_rows': forge['rows'],
        'max_proof_bytes_standard': max_std, 'max_proof_bytes_consensus': max_cons,
        'turn832_over_standard_proof_budget': round(11_012_643 / max_std, 2),
        'evidence_classes': table, 'admissible_classes': admissible,
        'locator': locator, 'z3': z, 'views_modeled': VIEWS,
        'scope': ('Rule draft. Inputs are measured council results cited by turn. Weights model a '
                  '1-in/1-out spend with the proof as one witness item. No claim is made about '
                  'unmeasured proof systems. A future seed-rooted proof that binds the funded output and '
                  'is at most max_proof_bytes_standard would satisfy DR-1 and reopen DR-4.'),
        'result': 'PASS',
        'verify_cmd': 'python3 specs/drafts/sit_bip_dormant_recovery_evidence_rule.py',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS DR-1: admissible=%s; xpub path = seed path %d/%d; max standard proof %d B; '
          'Turn 832 x%.2f; z3 non-E0=%s' % (admissible, forge['xpub_path_equals_seed_path'],
          forge['children_checked'], max_std, 11_012_643 / max_std, z.get('non_e0_admissible')))
    return 0

if __name__ == '__main__':
    sys.exit(main())
