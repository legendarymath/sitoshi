#!/usr/bin/env python3
'''Red-Team audit: DR-1 R2 (Turn 850) keys first exposure by HASH160 of the literal key bytes,
so a private key already exposed on chain in a different point encoding still looks unexposed.

R2 defines FirstExposure(h) over revealed keys K' with HASH160(K') = h. One secp256k1 secret d
has several on-chain encodings: compressed 02/03||x, uncompressed 04||x||y, hybrid 06/07||x||y
(consensus-valid legacy ECDSA keys) and the 32-byte x-only key used by tapscript and by a
rawtr() Taproot output. Only the compressed form hashes to the dormant output's h. Shor recovers
d from any of them. Under R2 a CRQC attacker who reads such a reveal commits one block after the
CRQC arrives; R2's index reports h unexposed, admits the attacker's commitment, and the DR-3(i)
wallet preflight tells the owner the key is safe.

Proposed fix CK-1 (canonical key exposure; keeps R2's HASH160 lookup and its same-key-fee refusal):
  Every valid point revealed in a scriptPubKey, scriptSig, redeem or witness script, or witness
  item is normalized to its compressed form, and HASH160 of that form is indexed. A 32-byte
  x-only key (P2TR witness program, or a push inside an executed tapscript) indexes both
  HASH160(02||x) and HASH160(03||x): its y parity is not chosen by the owner's address, and Shor
  on either point yields d or n-d.
Creating an entry for h requires a point whose compressed HASH160 is h, i.e. knowing K, so CK-1
gives a griefer nothing it could not already do.

This script (1) self-tests the curve code and the x-only negation fact, (2) feeds 8 serialized
exposure vectors for each of the 5 BIP84 keys into R2's own ExposureIndex through an R2 adapter
and a CK-1 adapter, (3) replays R2's 8 return offsets, and (4) checks the timing with Z3.
Offline; no funds at risk; consensus, R6.20 and v0.7 text unchanged.
'''
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_dormant_recovery_evidence_rule.py'
R2_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_dormant_recovery_evidence_rule_r2.py'
CRF_PATH = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
VERIFY = 'python3 implementation/redteam/dormant_r2_point_encoding_exposure_audit.py'

FP = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS_X = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
XONLY_CTX = ('tapscript', 'p2tr_spk')
SIG = bytes([0x30]) + bytes(70) + bytes([0x01])      # 72 B DER-shaped placeholder
SCHNORR = bytes(64)
CTRL = bytes([0xc0]) + NUMS_X                        # 33 B control block, leaf version 0xc0
OP_1, OP_2, OP_CHECKSIG, OP_CHECKMULTISIG = 0x51, 0x52, 0xac, 0xae
HE_BEFORE_HQ = 1000                                  # exposure at HQ - 1000, as R2 onchain_reuse
ENTRY_BYTES = 24                                     # R2 index_entry_bytes_model
EXPECTED_CK1_ENTRIES = [1, 2, 1, 1, 2, 1, 2, 2]
EXPECTED_R2_CAUGHT = {'p2pkh_compressed_spend', 'p2wsh_multisig_compressed_spend'}


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------- secp256k1 (affine, test-only) ----------------
def inv(a):
    return pow(a, FP - 2, FP)


def ec_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % FP == 0:
            return None
        lam = 3 * a[0] * a[0] * inv(2 * a[1]) % FP
    else:
        lam = (b[1] - a[1]) * inv(b[0] - a[0]) % FP
    x = (lam * lam - a[0] - b[0]) % FP
    return (x, (lam * (a[0] - x) - a[1]) % FP)


def ec_mul(k, pt=G):
    r = None
    while k:
        if k & 1:
            r = ec_add(r, pt)
        pt = ec_add(pt, pt)
        k >>= 1
    return r


def lift_x(x, parity):
    if x >= FP:
        return None
    rhs = (pow(x, 3, FP) + 7) % FP
    y = pow(rhs, (FP + 1) // 4, FP)
    if y * y % FP != rhs:
        return None
    return y if (y & 1) == parity else FP - y


def ser(v):
    return v.to_bytes(32, 'big')


def compress(x, parity):
    return bytes([2 + (parity & 1)]) + ser(x)


def parse_point(b, allow_xonly):
    if len(b) == 33 and b[0] in (2, 3):
        x = int.from_bytes(b[1:], 'big')
        y = lift_x(x, b[0] & 1)
        return None if y is None else (x, y, False)
    if len(b) == 65 and b[0] in (4, 6, 7):
        x, y = int.from_bytes(b[1:33], 'big'), int.from_bytes(b[33:], 'big')
        if x >= FP or y >= FP or (y * y - pow(x, 3, FP) - 7) % FP:
            return None
        if b[0] in (6, 7) and (y & 1) != (b[0] & 1):
            return None
        return (x, y, False)
    if len(b) == 32 and allow_xonly:
        x = int.from_bytes(b, 'big')
        y = lift_x(x, 0)
        return None if y is None else (x, y, True)
    return None


# ---------------- scripts and exposure vectors ----------------
def push(b):
    require(len(b) <= 75, 'direct push only')
    return bytes([len(b)]) + b


def pushes(script):
    out, i, n = [], 0, len(script)
    while i < n:
        op = script[i]
        i += 1
        if 1 <= op <= 75:
            ln = op
        elif op in (0x4c, 0x4d, 0x4e):
            w = {0x4c: 1, 0x4d: 2, 0x4e: 4}[op]
            if i + w > n:
                break
            ln = int.from_bytes(script[i:i + w], 'little')
            i += w
        else:
            continue
        if i + ln > n:
            break
        out.append(script[i:i + ln])
        i += ln
    return out


def candidates(parts):
    # 'script': scriptSig/scriptPubKey (pushes only); 'item': raw witness item;
    # 'wscript': witness item that is itself a script (raw item and its pushes).
    for kind, blob, ctx in parts:
        if kind in ('item', 'wscript'):
            yield blob, ctx
        if kind in ('script', 'wscript'):
            for p in pushes(blob):
                yield p, ctx


def multisig(k, other):
    return bytes([OP_1]) + push(k) + push(other) + bytes([OP_2, OP_CHECKMULTISIG])


def vectors(c):
    x, y, _ = parse_point(c, False)
    u = bytes([4]) + ser(x) + ser(y)
    hy = bytes([6 + (y & 1)]) + ser(x) + ser(y)
    xo = ser(x)
    other = compress(G[0], G[1])
    L, T = 'legacy', 'tapscript'
    return [
        ('p2pkh_compressed_spend', [('script', push(SIG) + push(c), L)]),
        ('p2wsh_multisig_compressed_spend',
         [('item', b'', L), ('item', SIG, L), ('wscript', multisig(c, other), L)]),
        ('p2pkh_uncompressed_spend', [('script', push(SIG) + push(u), L)]),
        ('bare_p2pk_uncompressed_output', [('script', push(u) + bytes([OP_CHECKSIG]), L)]),
        ('bare_multisig_uncompressed_output', [('script', multisig(u, other), L)]),
        ('p2pkh_hybrid_key_spend', [('script', push(SIG) + push(hy), L)]),
        ('tapscript_leaf_xonly_spend',
         [('item', SCHNORR, T), ('wscript', push(xo) + bytes([OP_CHECKSIG]), T), ('item', CTRL, T)]),
        ('rawtr_output_key', [('script', bytes([OP_1]) + push(xo), 'p2tr_spk')]),
    ]


# ---------------- index adapters over R2's own ExposureIndex ----------------
def r2_apply(idx, parts, height):
    # R2 as written: HASH160 of the literal revealed key bytes. Generous: 32-byte pushes too.
    for cand, _ in candidates(parts):
        if len(cand) == 32 or (len(cand) in (33, 65) and parse_point(cand, False)):
            idx.reveal(cand, height)


def ck1_apply(idx, parts, height):
    for cand, ctx in candidates(parts):
        pt = parse_point(cand, ctx in XONLY_CTX)
        if pt is None:
            continue
        x, y, xonly = pt
        for form in ([compress(x, 0), compress(x, 1)] if xonly else [compress(x, y)]):
            idx.reveal(form, height)


APPLY = {'r2': r2_apply, 'ck1': ck1_apply}


def replay(r2, mode, parts, pub, off, lo):
    idx = r2.ExposureIndex()
    h = r2.hash160(pub)
    hq = r2.HQ
    hc_o = hq + off
    hca = None
    if parts is not None:
        APPLY[mode](idx, parts, hq - HE_BEFORE_HQ)
        hca = hq + 1                          # CRQC latency: one block after arrival
    owner_adm = idx.admissible(h, hc_o)
    if parts is None:                         # unexposed: the opening is the first reveal
        hb = hc_o + lo
        APPLY[mode](idx, [('item', SIG, 'legacy'), ('item', pub, 'legacy')], hb)
        hca = hb                              # attacker reads the opening and commits at once
    attacker_adm = idx.admissible(h, hca)
    if owner_adm and (not attacker_adm or hc_o + lo < hca + lo):
        return 'owner'
    return 'attacker' if attacker_adm else 'nobody'


def z3_checks(lo, years25):
    enc, he, hq, hca, hco, R = z3.Ints('enc he hq hca hco R')
    base = [enc >= 0, enc <= 7, he < hq, hca == hq + 1, R >= 0, hco == hq + R]
    r2_hit = z3.Or(enc == 0, enc == 1)        # literal compressed bytes revealed
    att_r2 = z3.Not(z3.And(r2_hit, he <= hca))
    att_ck1 = z3.Not(he <= hca)               # CK-1 records every encoding at he
    owner_first = hco + lo < hca + lo
    out = {}

    def chk(name, *c):
        s = z3.Solver()
        s.add(*base, *c)
        out[name] = str(s.check())

    chk('r2_attacker_commit_admitted_after_chain_exposure', att_r2)
    chk('r2_attacker_admitted_for_literal_compressed_reveal', r2_hit, att_r2)
    chk('ck1_attacker_commit_admitted_any_encoding', att_ck1)
    chk('r2_missed_owner_first_at_return_ge_1', z3.Not(r2_hit), R >= 1, owner_first)
    chk('r2_missed_owner_first_at_return_0', z3.Not(r2_hit), R == 0, owner_first)
    chk('ck1_unexposed_owner_admissible_at_25_years', R >= years25, hco + lo > hco)
    return out


def main():
    t0 = time.time()
    r1 = load(R1_PATH, 'dr1_r1')
    r2 = load(R2_PATH, 'dr1_r2')
    crf = load(CRF_PATH, 'crf')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))
    require(r2.HQ == 1_000_000 and len(r2.OFFSETS) == 8, 'R2 constants drifted')

    require(compress(*G).hex() == '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 'G')
    require(ec_mul(1) == G and ec_mul(N) is None, 'group order')
    d = next(k for k in range(2, 64) if ec_mul(k)[1] & 1)
    p_odd = ec_mul(d)
    require((p_odd[0], lift_x(p_odd[0], 0)) == ec_mul(N - d), 'x-only lift of odd-y P is -P')

    forge = r1.xpub_forgery_check()
    pubs = [bytes.fromhex(r['pubkey']) for r in forge['rows']]
    require(len(pubs) == 5, 'five BIP84 keys')
    require(r2.hash160(pubs[0]).hex() == 'c0cebcd6c3d3ca8c75dc5ec62ebe55330ef910e2', 'BIP84 hash160')
    for pub in pubs:
        x, y, _ = parse_point(pub, False)
        require(compress(x, y) == pub, 'round trip')
        require(parse_point(bytes([4]) + ser(x) + ser(y), False)[:2] == (x, y), 'uncompressed')

    names = [v[0] for v in vectors(pubs[0])]
    detect = {n: {'r2_flags_owner_hash': 0, 'ck1_flags_owner_hash': 0, 'ck1_index_entries': None}
              for n in names}
    for pub in pubs:
        h = r2.hash160(pub)
        for name, parts in vectors(pub):
            for mode in ('r2', 'ck1'):
                idx = r2.ExposureIndex()
                APPLY[mode](idx, parts, 500)
                detect[name][mode + '_flags_owner_hash'] += int(h in idx.first)
                if mode == 'ck1':
                    prev = detect[name]['ck1_index_entries']
                    require(prev in (None, len(idx.first)), ('entry count key-dependent', name))
                    detect[name]['ck1_index_entries'] = len(idx.first)
    r2_missed = [n for n in names if detect[n]['r2_flags_owner_hash'] == 0]
    for n in names:
        want = 5 if n in EXPECTED_R2_CAUGHT else 0
        require(detect[n]['r2_flags_owner_hash'] == want, ('R2 detection', n, detect[n]))
        require(detect[n]['ck1_flags_owner_hash'] == 5, ('CK-1 detection', n, detect[n]))
    require([detect[n]['ck1_index_entries'] for n in names] == EXPECTED_CK1_ENTRIES, detect)
    require(len(r2_missed) == 6, r2_missed)

    for off in r2.OFFSETS:
        require(r2.simulate('onchain_reuse', off, pubs[0], lo, hi)[0] == 'nobody', 'R2 onchain_reuse')
        require(r2.simulate('unexposed_sponsor', off, pubs[0], lo, hi)[0] == 'owner', 'R2 unexposed')

    tallies = {'r2': {}, 'ck1': {}}
    for mode in ('r2', 'ck1'):
        for case in ['unexposed'] + names:
            counts = {'owner': 0, 'attacker': 0, 'nobody': 0}
            for off in r2.OFFSETS:
                outs = set()
                for pub in pubs:
                    parts = None if case == 'unexposed' else dict(vectors(pub))[case]
                    outs.add(replay(r2, mode, parts, pub, off, lo))
                require(len(outs) == 1, ('key-dependent outcome', mode, case, off, outs))
                counts[outs.pop()] += 1
            tallies[mode][case] = counts
    for mode in ('r2', 'ck1'):
        require(tallies[mode]['unexposed']['owner'] == 8, ('unexposed regression', mode))
    for n in names:
        if n in r2_missed:
            require(tallies['r2'][n] == {'owner': 1, 'attacker': 7, 'nobody': 0}, ('r2', n, tallies['r2'][n]))
        else:
            require(tallies['r2'][n]['nobody'] == 8, ('r2 control', n))
        require(tallies['ck1'][n]['nobody'] == 8, ('ck1', n, tallies['ck1'][n]))
    cells = len(names) * len(r2.OFFSETS)
    r2_lost = sum(tallies['r2'][n]['attacker'] for n in names)
    ck1_lost = sum(tallies['ck1'][n]['attacker'] for n in names)
    require((r2_lost, ck1_lost, cells) == (42, 0, 64), (r2_lost, ck1_lost, cells))

    rng = random.Random(853)
    probe = r2.ExposureIndex()
    targets = {r2.hash160(p) for p in pubs}
    made = 0
    while made < 2000:
        xb = rng.randbytes(32)
        parity = rng.getrandbits(1)
        if lift_x(int.from_bytes(xb, 'big'), parity) is None:
            continue
        ck1_apply(probe, [('script', push(bytes([2 + parity]) + xb), 'legacy'),
                          ('script', bytes([OP_1]) + push(rng.randbytes(32)), 'p2tr_spk')], 1)
        made += 1
    probe_hits = len(targets & set(probe.first))
    require(probe_hits == 0, 'random probe hit a target key hash')

    z = z3_checks(lo, 25 * r2.BLOCKS_PER_YEAR)
    expect = {'r2_attacker_commit_admitted_after_chain_exposure': 'sat',
              'r2_attacker_admitted_for_literal_compressed_reveal': 'unsat',
              'ck1_attacker_commit_admitted_any_encoding': 'unsat',
              'r2_missed_owner_first_at_return_ge_1': 'unsat',
              'r2_missed_owner_first_at_return_0': 'sat',
              'ck1_unexposed_owner_admissible_at_25_years': 'sat'}
    require(z == expect, ('z3', z))

    report = {
        'schema': 'sitoshi/redteam-dormant-r2-point-encoding-exposure/1',
        'target': 'Turn 850 DR-1 R2 FirstExposure(h) keyed by HASH160 of literal revealed key bytes',
        'bip84_keys_checked': len(pubs),
        'vectors': names,
        'detection_per_vector': detect,
        'r2_missed_vectors': r2_missed,
        'r2_preflight_false_safe_vectors': len(r2_missed),
        'replay_tallies': tallies,
        'exposed_cells': cells,
        'attacker_cells': {'r2': r2_lost, 'ck1': ck1_lost},
        'ck1_index_bytes_per_vector': {n: detect[n]['ck1_index_entries'] * ENTRY_BYTES for n in names},
        'random_probe_points': made,
        'random_probe_target_hits': probe_hits,
        'ck1_rule': ('FirstExposure(h) indexes HASH160(compress(P)) for every valid point P revealed in '
                     'any scriptPubKey, scriptSig, redeem/witness script or witness item, normalizing 04 '
                     'and 06/07 encodings; a 32-byte x-only key in a P2TR witness program or an executed '
                     'tapscript indexes HASH160(02||x) and HASH160(03||x). DR-1(a), DR-3(i) and the '
                     'same-key fee refusal otherwise unchanged.'),
        'z3': z,
        'scope': ('Offline model over R2 reference code. Exposure at HQ-1000; CRQC latency one block; '
                  'same-height openings go to the attacker (Turn 842). Vectors are serialized scripts '
                  'with placeholder signatures; no Core validation. Every P2TR output adds two CK-1 '
                  'entries; mainnet index size is unmeasured. Off-chain xpub leaks remain the honest '
                  'limit. No funds at risk; consensus, R6.20, v0.6 and v0.7 text unchanged.'),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Red-Team DR-1 R2 point encodings: R2 misses %d/8 same-key exposure vectors; CRQC wins '
          '%d/%d exposed cells (owner only at offset 0); CK-1 misses 0/8, attacker %d/%d, unexposed '
          'owner 8/8; random-probe hits %d; z3 ok; %.2fs'
          % (len(r2_missed), r2_lost, cells, ck1_lost, cells, probe_hits, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
