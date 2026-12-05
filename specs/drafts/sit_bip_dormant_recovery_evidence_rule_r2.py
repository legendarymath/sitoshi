#!/usr/bin/env python3
"""SIT-BIP-0001 DR-1..DR-4, revision R2: recovery evidence for dormant hashed-pubkey
outputs (P2PKH / P2WPKH / P2SH-P2WPKH) that never enrolled.

Why R2. Turn 846 (implementation/redteam/dormant_dr1_precrqc_window_audit.py) showed
that R1's evidence class E0, a 'CR-R4 commitment made before a CRQC exists', has two
problems. (1) Frozen CR-F1 opens a commitment only at depth 144..2016, so a pre-CRQC
commitment recovers no owner who returns more than 2,015 blocks after the CRQC arrives.
(2) 'Before a CRQC' is not a function of chain data, so no node can evaluate it. R2
removes the CRQC predicate and uses a height the chain already records.

NORMATIVE TEXT (Architect draft R2, supersedes R1 DR-1 and DR-4)

Definitions. For a hashed-pubkey output O let h = HASH160(K) be its key hash.
FirstExposure(h) is the lowest active-chain block height containing any scriptSig,
witness or bare script that reveals a public key K' with HASH160(K') = h. The index is
keyed by key hash, not by scriptPubKey, so a reveal through any one of the three
encodings exposes all three. This index is the key-hash form of the SIT-BIP-0401
exposed-key classification.

DR-1 (R2) Admissible evidence. The only admissible quantum-era authorization for a
     never-enrolled hashed-pubkey output O is a CR-F1 opening of commitment C where:
     (a) FirstExposure(h) > height(C), or h has never been exposed. A reveal inside
         block height(C), including C's own fee inputs, counts as exposure. A
         commitment funded by a coin locked to the same key is therefore inadmissible.
     (b) C is opened at depth 144..2016 (CR-F1, unchanged).
     (c) O is spent once; the first confirmed admissible opening wins.
     The rule depends only on chain data. It contains no CRQC-arrival predicate.
DR-2 Locator. The wallet SHOULD back up the sponsor's change scriptPubKey (Turn 837:
     34 B, +0 WU). When the sponsor creates no change, it SHOULD instead back up the
     script of a sponsor input (Turn 844: a 444 WU commitment). The 1,000-sat owner
     marker (Turn 833: +124 WU) remains OPTIONAL.
DR-3 Wallet duties (policy, not consensus). Before broadcasting C a wallet MUST:
     (i) confirm that FirstExposure(h) is unset in every encoding; (ii) fund C from a
     sponsor or from a key whose hash differs from h; (iii) treat any key covered by an
     exported xpub, PSBT_GLOBAL_XPUB or a PSBT derivation field as exposed, because
     consensus cannot see off-chain disclosure; (iv) broadcast the opening at maturity
     and fee-bump it so it confirms within 143 blocks. HASH160-preimage proofs
     (Turn 832) and xpub-rooted HD proofs (Turn 825) stay informative only.
DR-4 (R2) Non-confiscation. SIT-BIP-0001 MUST NOT burn or permanently freeze any output.
     A future activation MAY restrict direct classical spends of an output whose key
     is unexposed at spend time to the CR-F1 path, because DR-1(a) keeps that path
     open at every return time. Outputs whose keys are exposed keep classical spends,
     subject only to SIT-BIP-0401 advisory limits. No evidence class can tell their
     owner from a CRQC holder.

This script (1) self-tests HASH160 against the BIP84 vector, (2) shows that one
key-hash index covers all three encodings while a scriptPubKey index misses
cross-encoding reveals, (3) replays Turn 846's 8 return offsets under R2 for four
exposure cases on 5 BIP84 keys, and (4) checks the timing claims with Z3.
"""
import hashlib
import importlib.util
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_dormant_recovery_evidence_rule.py'
CRF_PATH = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
VERIFY = 'python3 specs/drafts/sit_bip_dormant_recovery_evidence_rule_r2.py'
BLOCKS_PER_YEAR = 52560
OFFSETS = (0, 1008, 2015, 2016, BLOCKS_PER_YEAR, 6 * BLOCKS_PER_YEAR,
           12 * BLOCKS_PER_YEAR, 25 * BLOCKS_PER_YEAR)   # Turn 846's offsets
HQ = 1_000_000                                            # modeled CRQC arrival height
MAX_SAFE_DELAY = 143


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------- RIPEMD-160 (hashlib, pure-Python fallback) ----------------
_M = 0xFFFFFFFF
_RL = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15, 7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
       3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12, 1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
       4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]
_RR = [5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12, 6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
       15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13, 8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
       12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]
_SL = [11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8, 7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
       11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5, 11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
       9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]
_SR = [8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6, 9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
       9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5, 15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
       8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]
_KL = [0x00000000, 0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xA953FD4E]
_KR = [0x50A28BE6, 0x5C4DD124, 0x6D703EF3, 0x7A6D76E9, 0x00000000]


def _rol(x, n):
    return ((x << n) | (x >> (32 - n))) & _M


def _f(j, x, y, z):
    if j == 0: return x ^ y ^ z
    if j == 1: return (x & y) | (~x & _M & z)
    if j == 2: return (x | (~y & _M)) ^ z
    if j == 3: return (x & z) | (y & ~z & _M)
    return x ^ (y | (~z & _M))


def _rmd160_pure(msg):
    h = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
    ml = len(msg) * 8
    msg = msg + b'\x80' + b'\x00' * ((55 - len(msg)) % 64) + ml.to_bytes(8, 'little')
    for off in range(0, len(msg), 64):
        X = [int.from_bytes(msg[off + 4 * i: off + 4 * i + 4], 'little') for i in range(16)]
        al, bl, cl, dl, el = h
        ar, br, cr, dr, er = h
        for j in range(80):
            r = j // 16
            t = (_rol((al + _f(r, bl, cl, dl) + X[_RL[j]] + _KL[r]) & _M, _SL[j]) + el) & _M
            al, el, dl, cl, bl = el, dl, _rol(cl, 10), bl, t
            t = (_rol((ar + _f(4 - r, br, cr, dr) + X[_RR[j]] + _KR[r]) & _M, _SR[j]) + er) & _M
            ar, er, dr, cr, br = er, dr, _rol(cr, 10), br, t
        t = (h[1] + cl + dr) & _M
        h[1] = (h[2] + dl + er) & _M
        h[2] = (h[3] + el + ar) & _M
        h[3] = (h[4] + al + br) & _M
        h[4] = (h[0] + bl + cr) & _M
        h[0] = t
    return b''.join(x.to_bytes(4, 'little') for x in h)


def ripemd160(b):
    try:
        return hashlib.new('ripemd160', b).digest()
    except Exception:
        return _rmd160_pure(b)


def ripemd_backend():
    try:
        hashlib.new('ripemd160', b'')
        return 'hashlib'
    except Exception:
        return 'pure-python'


def hash160(b):
    return ripemd160(hashlib.sha256(b).digest())


# ---------------- encodings and the key-hash exposure index ----------------
def encodings(pub):
    h = hash160(pub)
    p2wpkh = b'\x00\x14' + h
    return {'p2pkh': b'\x76\xa9\x14' + h + b'\x88\xac',
            'p2wpkh': p2wpkh,
            'p2sh_p2wpkh': b'\xa9\x14' + hash160(p2wpkh) + b'\x87'}, h


class ExposureIndex:
    """FirstExposure(h): lowest height revealing a pubkey with HASH160 = h."""
    def __init__(self):
        self.first = {}

    def reveal(self, pub, height):
        h = hash160(pub)
        if h not in self.first or height < self.first[h]:
            self.first[h] = height

    def admissible(self, h160, hc):
        # DR-1(a): a pure function of chain data (the index and commitment height).
        fe = self.first.get(h160)
        return fe is None or fe > hc


class SpkIndex:
    """Strawman: exposure keyed by the spent scriptPubKey (what a P2WPKH-only scan sees)."""
    def __init__(self):
        self.seen = set()

    def reveal_via(self, spk):
        self.seen.add(spk)

    def exposed(self, spk):
        return spk in self.seen


def cross_encoding_check(pubs):
    hash_misses = spk_misses = pairs = 0
    for pub in pubs:
        encs, h = encodings(pub)
        for via, spk_via in encs.items():
            hidx, sidx = ExposureIndex(), SpkIndex()
            hidx.reveal(pub, 100)
            sidx.reveal_via(spk_via)
            for other, spk_other in encs.items():
                if other == via:
                    continue
                pairs += 1
                if hidx.admissible(h, 100):
                    hash_misses += 1
                if not sidx.exposed(spk_other):
                    spk_misses += 1
    return {'cross_encoding_pairs': pairs, 'key_hash_index_misses': hash_misses,
            'scriptpubkey_index_misses': spk_misses}


# ---------------- R2 recovery replay ----------------
def simulate(kind, off, pub, lo, hi, delay=0, latency=1):
    """Return 'owner', 'attacker' or 'nobody', plus whether a DR-3 wallet preflight flags it."""
    idx = ExposureIndex()
    h = hash160(pub)
    hc_o = HQ + off
    preflight_flags = False
    if kind == 'onchain_reuse':
        idx.reveal(pub, HQ - 1000)
        preflight_flags = True
    if kind == 'same_key_fee':
        idx.reveal(pub, hc_o)          # fee input witness lands in the commitment block
        preflight_flags = True         # wallet sees fee key hash == protected hash
    owner_adm = idx.admissible(h, hc_o)

    if kind in ('onchain_reuse', 'same_key_fee'):
        # The attacker learns K no earlier than the exposure height, so any attacker commitment
        # confirms at or after FirstExposure and is inadmissible too.
        hca = max(HQ + latency, idx.first[h])
        attacker_adm = idx.admissible(h, hca)
        require(not owner_adm and not attacker_adm, ('exposed case admitted', kind, off))
        return 'nobody', preflight_flags

    if kind == 'unexposed_sponsor':
        hb = hc_o + lo                  # owner broadcasts opening at maturity
        h_open = hb + delay
        require(owner_adm and lo + delay <= hi, ('owner window', off, delay))
        idx.reveal(pub, h_open)         # opening confirms; first on-chain exposure
        hca = hb                        # best case: attacker reads mempool, commits next block
        if idx.admissible(h, hca) and hca + lo <= h_open:
            return 'attacker', preflight_flags
        return 'owner', preflight_flags

    if kind == 'offchain_xpub':
        # Consensus cannot see the xpub leak; the attacker commits at HQ+latency.
        hca = HQ + latency
        require(owner_adm and idx.admissible(h, hca), 'offchain case should look unexposed')
        owner_open = hc_o + lo + delay
        attacker_open = hca + lo
        return ('owner' if owner_open < attacker_open else 'attacker'), preflight_flags
    raise ValueError(kind)


def r1_precrqc_best_case(off, lo, hi):
    hc = HQ - 1
    h_open = max(HQ + off, hc + lo)
    return lo <= h_open - hc <= hi


def z3_checks(lo, hi):
    import z3
    out = {}
    hc, fe = z3.Ints('hc fe')
    s = z3.Solver(); s.add(fe == hc, fe > hc)
    out['same_key_funded_commitment_admissible'] = str(s.check())

    hq, R, hco, hb, D, hca = z3.Ints('hq R hco hb D hca')
    base = [R >= 0, hco == hq + R, hb == hco + lo, D >= 0, lo + D <= hi, hca >= hb]
    fe_o = hb + D
    attacker_wins = z3.And(fe_o > hca, hca + lo <= hb + D)
    s = z3.Solver(); s.add(*base, D <= MAX_SAFE_DELAY, attacker_wins)
    out['unexposed_attacker_first_any_return_delay_le_143'] = str(s.check())
    s = z3.Solver(); s.add(*base, D == MAX_SAFE_DELAY + 1, attacker_wins)
    out['unexposed_attacker_first_delay_144'] = str(s.check())
    s = z3.Solver(); s.add(*base, z3.Not(fe_o > hco))
    out['unexposed_owner_commitment_ever_inadmissible'] = str(s.check())
    s = z3.Solver(); s.add(*base, R >= 25 * BLOCKS_PER_YEAR, fe_o > hco)
    out['unexposed_owner_admissible_at_25_years'] = str(s.check())
    hca2 = z3.Int('hca2')
    s = z3.Solver(); s.add(R >= 1, hco == hq + R, hca2 == hq + 1, hca2 < hco)
    out['offchain_leak_attacker_commits_first'] = str(s.check())
    return out


def main():
    t0 = time.time()
    r1 = load(R1_PATH, 'dr1_r1')
    crf = load(CRF_PATH, 'crf')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))

    require(ripemd160(b'').hex() == '9c1185a5c5e9fc54612808977ee8f548b2258d31', 'rmd160 empty')
    require(ripemd160(b'abc').hex() == '8eb208f7e05d987a9b044a8e98c6b087f15a0bfc', 'rmd160 abc')
    require(_rmd160_pure(b'abc').hex() == '8eb208f7e05d987a9b044a8e98c6b087f15a0bfc', 'pure rmd160')

    forge = r1.xpub_forgery_check()
    require(forge['xpub_path_equals_seed_path'] == forge['children_checked'] == 5, forge)
    pubs = [bytes.fromhex(r['pubkey']) for r in forge['rows']]
    require(hash160(pubs[0]).hex() == 'c0cebcd6c3d3ca8c75dc5ec62ebe55330ef910e2', 'BIP84 hash160')

    cross = cross_encoding_check(pubs)
    require(cross['key_hash_index_misses'] == 0 and cross['cross_encoding_pairs'] == 30, cross)
    require(cross['scriptpubkey_index_misses'] == 30, cross)

    kinds = ('unexposed_sponsor', 'same_key_fee', 'onchain_reuse', 'offchain_xpub')
    rows = []
    tallies = {k: {'owner': 0, 'attacker': 0, 'nobody': 0, 'preflight_flagged': 0} for k in kinds}
    for off in OFFSETS:
        row = {'return_offset_blocks': off, 'return_offset_years': round(off / BLOCKS_PER_YEAR, 3),
               'r1_precrqc_e0_best_case': r1_precrqc_best_case(off, lo, hi)}
        for k in kinds:
            outcomes = {simulate(k, off, p, lo, hi) for p in pubs}
            require(len(outcomes) == 1, ('key-dependent outcome', k, off, outcomes))
            who, flagged = outcomes.pop()
            row[k] = who
            tallies[k][who] += 1
            tallies[k]['preflight_flagged'] += int(flagged)
        rows.append(row)
    n = len(OFFSETS)
    r1_count = sum(r['r1_precrqc_e0_best_case'] for r in rows)
    require(r1_count == 3, ('R1 baseline drift', r1_count))
    require(tallies['unexposed_sponsor']['owner'] == n, tallies)
    require(tallies['same_key_fee']['nobody'] == n and tallies['same_key_fee']['attacker'] == 0, tallies)
    require(tallies['same_key_fee']['preflight_flagged'] == n, tallies)
    require(tallies['onchain_reuse']['nobody'] == n, tallies)
    require(tallies['offchain_xpub']['owner'] == 1 and tallies['offchain_xpub']['attacker'] == n - 1, tallies)

    delays = (0, MAX_SAFE_DELAY, MAX_SAFE_DELAY + 1, hi - lo)
    delay_rows = []
    for d in delays:
        who, _ = simulate('unexposed_sponsor', 25 * BLOCKS_PER_YEAR, pubs[0], lo, hi, delay=d)
        delay_rows.append({'opening_delay_blocks': d, 'winner': who})
    require([r['winner'] for r in delay_rows] == ['owner', 'owner', 'attacker', 'attacker'], delay_rows)

    z = z3_checks(lo, hi)
    expect = {'same_key_funded_commitment_admissible': 'unsat',
              'unexposed_attacker_first_any_return_delay_le_143': 'unsat',
              'unexposed_attacker_first_delay_144': 'sat',
              'unexposed_owner_commitment_ever_inadmissible': 'unsat',
              'unexposed_owner_admissible_at_25_years': 'sat',
              'offchain_leak_attacker_commits_first': 'sat'}
    require(z == expect, ('z3', z))

    report = {
        'schema': 'sitoshi/dormant-recovery-evidence-rule/2',
        'supersedes': 'Turn 840 DR-1 E0 (pre-CRQC) and DR-4 (R1)',
        'resolves': 'Turn 846 Red-Team finding (E0 expiry 3/8; CRQC predicate undecidable)',
        'rules': ['DR-1 R2 first-exposure admissibility', 'DR-2 change/input-script locators',
                  'DR-3 wallet duties', 'DR-4 R2 non-confiscation'],
        'crf1_window_blocks': [lo, hi],
        'ripemd160_backend': ripemd_backend(),
        'bip84_keys_checked': len(pubs),
        'cross_encoding': cross,
        'return_rows': rows,
        'recovered_by_owner': {k: '%d/%d' % (tallies[k]['owner'], n) for k in kinds},
        'tallies': tallies,
        'r1_precrqc_e0_best_case': '%d/%d' % (r1_count, n),
        'opening_delay_sweep_at_25_years': delay_rows,
        'locators': {'change_script_bytes': 34, 'change_script_extra_wu': 0,
                     'no_change_commitment_wu': 444, 'with_change_commitment_wu': 616,
                     'owner_marker_extra_wu': 124},
        'index_entry_bytes_model': 24,
        'z3': z,
        'scope': ('Rule draft and offline height model. CRQC arrives at HQ with 1-block latency; '
                  'the attacker learns an unexposed key from the owner opening in the mempool and '
                  'commits in the next block; same-height openings go to the attacker (Turn 842). '
                  'Off-chain exposure (xpub/PSBT) is invisible to consensus and remains the honest '
                  'limit. The FirstExposure index costs about 24 B per exposed key hash (20 B hash + '
                  '4 B height); its mainnet entry count and build time are unmeasured. No funds at '
                  'risk; consensus, R6.20 and published v0.7 text unchanged.'),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS DR-1 R2: unexposed %s, same-key fee refused %d/%d (0 lost), on-chain reuse no path %d/%d, '
          'xpub leak %s; R1 pre-CRQC %d/%d; cross-encoding misses key-hash 0/30 vs spk 30/30; z3 ok; %.2fs'
          % (report['recovered_by_owner']['unexposed_sponsor'], tallies['same_key_fee']['nobody'], n,
             tallies['onchain_reuse']['nobody'], n, report['recovered_by_owner']['offchain_xpub'],
             r1_count, n, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
