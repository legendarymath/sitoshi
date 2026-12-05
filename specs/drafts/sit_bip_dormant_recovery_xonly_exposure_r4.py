#!/usr/bin/env python3
'''DR-1 R4 (XK-1): index first on-chain key exposure by x-coordinate, look it up at CR-F opening.

Turn 857 (Red-Team) showed DR-1 R2 misses 6/8 same-key encodings and proposed CK-1: normalize every
revealed point to compressed form and index HASH160 of it (both parities for x-only keys). CK-1 is
still keyed by one parity-specific encoding, and its reference adapter only reads top-level pushes.
Three further same-secret exposures slip through:
  * taproot_control_block_internal_key: a BIP341 script-path spend reveals the internal key x(P)
    in control block bytes [1:33]; it is not a 02/03/04 push and not a tapscript push.
  * negated_point_compressed_spend: compress(-P) = (parity^1)||x. Shor on -P yields n-d, hence d,
    but HASH160 differs from the owner's program.
  * p2sh_multisig_redeem_script: keys inside the redeemScript (last scriptSig push of a P2SH spend).
    CK-1 text names redeem scripts; its adapter does not descend into them.

DR-1 R4 rule text (XK-1):
  (a) FirstExposureX(X) = lowest confirmed height of a block revealing a valid secp256k1 point with
      x-coordinate x, where X = HASH160(ser32(x)). One 24 B entry (20 B X + 4 B height) per x.
  (b) Revealed points: every push or witness item parsing as a valid point in 02/03, 04 or 06/07
      form in any scriptPubKey, scriptSig, P2SH redeemScript, P2WSH witnessScript or witness item;
      every 32-byte v1 witness program; every 32-byte push in a revealed tapscript leaf; and the
      internal key bytes [1:33] of every BIP341 control block.
  (c) At CR-F opening validation the node takes P from the opening witness (already required to
      HASH160 to the P2WPKH program), computes X from x(P), and requires FirstExposureX(X) > the
      commitment height (absent = infinity). The commitment itself is opaque, so no lookup is ever
      needed before P is known. Same-key fee refusal, DR-3 R3 ladder and RL-2 gate are unchanged.
  (d) Over-inclusion is safe: an entry equal to the owner's X exists only if x(P) was put on chain
      (or on a 160-bit collision), which is real exposure. A griefer who learns x from the opening
      can only create an entry at or after the opening, which is after the commitment.
Offline model; no funds at risk; consensus, R6.20 and published v0.7 text unchanged.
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
RT_PATH = ROOT / 'implementation' / 'redteam' / 'dormant_r2_point_encoding_exposure_audit.py'
CRF_PATH = ROOT / 'specs' / 'drafts' / 'sit_commit_reveal_v02_freeze.py'
VERIFY = 'python3 specs/drafts/sit_bip_dormant_recovery_xonly_exposure_r4.py'
ENTRY_BYTES = 24
HE_BEFORE_HQ = 1000
MODES = ('r2', 'ck1', 'xk1')
NEW_VECTORS = ('taproot_control_block_internal_key', 'negated_point_compressed_spend',
               'p2sh_multisig_redeem_script')
R2_CAUGHT = {'p2pkh_compressed_spend', 'p2wsh_multisig_compressed_spend'}


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def new_vectors(rt, c):
    x, y, _ = rt.parse_point(c, False)
    other = rt.compress(*rt.G)
    other_x = rt.ser(rt.G[0])
    neg = rt.compress(x, (y & 1) ^ 1)
    redeem = rt.multisig(c, other)
    L, T = 'legacy', 'tapscript'
    return [
        ('taproot_control_block_internal_key',
         [('item', rt.SCHNORR, T), ('wscript', rt.push(other_x) + bytes([rt.OP_CHECKSIG]), T),
          ('item', bytes([0xc0]) + rt.ser(x), T)]),
        ('negated_point_compressed_spend', [('script', rt.push(rt.SIG) + rt.push(neg), L)]),
        ('p2sh_multisig_redeem_script',
         [('p2sh_sig', bytes([0]) + rt.push(rt.SIG) + rt.push(redeem), L)]),
    ]


def to_rt(parts):
    # What the Turn 857 adapters see: a P2SH scriptSig is an ordinary scriptSig to them.
    return [('script' if k == 'p2sh_sig' else k, b, c) for k, b, c in parts]


def xk1_points(rt, parts):
    xs = set()
    script_path = any(k == 'wscript' and c == 'tapscript' for k, _, c in parts)
    last = len(parts) - 1
    for i, (kind, blob, ctx) in enumerate(parts):
        xonly_ok = ctx in rt.XONLY_CTX
        cands = []
        if kind in ('item', 'wscript'):
            cands.append(blob)
        if kind in ('script', 'wscript', 'p2sh_sig'):
            ps = rt.pushes(blob)
            cands.extend(ps)
            if kind == 'p2sh_sig' and ps:
                cands.extend(rt.pushes(ps[-1]))          # redeemScript is parsed as a script
        if (script_path and i == last and kind == 'item' and ctx == 'tapscript'
                and len(blob) >= 33 and (len(blob) - 33) % 32 == 0):
            pt = rt.parse_point(blob[1:33], True)        # BIP341 control block internal key
            if pt:
                xs.add(pt[0])
        for cnd in cands:
            pt = rt.parse_point(cnd, xonly_ok)
            if pt:
                xs.add(pt[0])
    return xs


class XIndex:
    def __init__(self, h160, rt):
        self.first, self.h160, self.rt = {}, h160, rt

    def key(self, x):
        return self.h160(x.to_bytes(32, 'big'))

    def apply(self, parts, height):
        for x in xk1_points(self.rt, parts):
            k = self.key(x)
            if k not in self.first or height < self.first[k]:
                self.first[k] = height


class Probe:
    def __init__(self, mode, pub, r2, rt):
        self.mode, self.rt = mode, rt
        if mode == 'xk1':
            self.idx = XIndex(r2.hash160, rt)
            self.key = self.idx.key(rt.parse_point(pub, False)[0])
        else:
            self.idx = r2.ExposureIndex()
            self.key = r2.hash160(pub)

    def apply(self, parts, h):
        if self.mode == 'xk1':
            self.idx.apply(parts, h)
        else:
            self.rt.APPLY[self.mode](self.idx, to_rt(parts), h)

    def adm(self, hc):
        fe = self.idx.first.get(self.key)
        return fe is None or fe > hc

    def flagged(self):
        return self.key in self.idx.first


def replay(mode, parts, pub, off, lo, r2, rt):
    p = Probe(mode, pub, r2, rt)
    hq = r2.HQ
    hc_o = hq + off
    if parts is not None:
        p.apply(parts, hq - HE_BEFORE_HQ)
        hca = hq + 1
    else:
        hb = hc_o + lo
        p.apply([('item', rt.SIG, 'legacy'), ('item', pub, 'legacy')], hb)
        hca = hb
    owner = p.adm(hc_o)
    att = p.adm(hca)
    if owner and (not att or hc_o + lo < hca + lo):
        return 'owner'
    return 'attacker' if att else 'nobody'


def z3_checks(lo, years25):
    enc, he, hq, hca, hco, R, hc, hb, hg, hca2 = z3.Ints('enc he hq hca hco R hc hb hg hca2')
    base = [enc >= 0, enc <= 10, he < hq, hca == hq + 1, R >= 0, hco == hq + R]
    ck1_hit = enc <= 7
    att_ck1 = z3.Not(z3.And(ck1_hit, he <= hca))
    att_xk1 = z3.Not(he <= hca)
    out = {}

    def chk(name, *c):
        s = z3.Solver()
        s.add(*base, *c)
        out[name] = str(s.check())

    chk('ck1_attacker_admitted_on_new_vectors', att_ck1)
    chk('ck1_attacker_admitted_on_rt857_vectors', ck1_hit, att_ck1)
    chk('xk1_attacker_commit_admitted_any_vector', att_xk1)
    chk('xk1_griefer_entry_before_owner_commitment',
        hb >= hc + 143, hb <= hc + 1872, hg >= hb, hg <= hc)
    chk('xk1_attacker_after_opening_admissible', hca2 >= hb, z3.Not(hb <= hca2))
    chk('xk1_unexposed_owner_admissible_at_25_years', R >= years25, hc == hco, hb == hco + lo, hb > hc)
    return out


def main():
    t0 = time.time()
    r1 = load(R1_PATH, 'dr1_r1')
    r2 = load(R2_PATH, 'dr1_r2')
    rt = load(RT_PATH, 'rt857')
    crf = load(CRF_PATH, 'crf')
    lo, hi = crf.MATURE_MIN, crf.MATURE_MAX
    require((lo, hi) == (144, 2016), ('CR-F1 window', lo, hi))
    require(r2.HQ == 1_000_000 and len(r2.OFFSETS) == 8, 'R2 constants drifted')

    pubs = [bytes.fromhex(r['pubkey']) for r in r1.xpub_forgery_check()['rows']]
    require(len(pubs) == 5, 'five BIP84 keys')
    for pub in pubs:
        x, y, _ = rt.parse_point(pub, False)
        neg = rt.compress(x, (y & 1) ^ 1)
        require(rt.parse_point(neg, False)[:2] == (x, (rt.FP - y) % rt.FP), 'negated point parse')
        require(r2.hash160(neg) != r2.hash160(pub), 'negation changes HASH160')

    def allvec(pub):
        return rt.vectors(pub) + new_vectors(rt, pub)

    names = [n for n, _ in allvec(pubs[0])]
    require(len(names) == 11 and tuple(names[8:]) == NEW_VECTORS, names)

    detect = {n: {m: 0 for m in MODES} for n in names}
    entries = {n: {'ck1': None, 'xk1': None} for n in names}
    for pub in pubs:
        for name, parts in allvec(pub):
            for m in MODES:
                p = Probe(m, pub, r2, rt)
                p.apply(parts, 500)
                detect[name][m] += int(p.flagged())
                if m in ('ck1', 'xk1'):
                    prev = entries[name][m]
                    require(prev in (None, len(p.idx.first)), ('entry count key-dependent', m, name))
                    entries[name][m] = len(p.idx.first)
    for n in names:
        require(detect[n]['r2'] == (5 if n in R2_CAUGHT else 0), ('R2 detection', n, detect[n]))
        require(detect[n]['ck1'] == (0 if n in NEW_VECTORS else 5), ('CK-1 detection', n, detect[n]))
        require(detect[n]['xk1'] == 5, ('XK-1 detection', n, detect[n]))
    for n in names[:8]:
        require(entries[n]['xk1'] <= entries[n]['ck1'], ('XK-1 costlier than CK-1', n, entries[n]))
    require(entries['rawtr_output_key'] == {'ck1': 2, 'xk1': 1}, entries['rawtr_output_key'])

    tallies = {m: {} for m in MODES}
    for m in MODES:
        for case in ['unexposed'] + names:
            counts = {'owner': 0, 'attacker': 0, 'nobody': 0}
            for off in r2.OFFSETS:
                outs = set()
                for pub in pubs:
                    parts = None if case == 'unexposed' else dict(allvec(pub))[case]
                    outs.add(replay(m, parts, pub, off, lo, r2, rt))
                require(len(outs) == 1, ('key-dependent outcome', m, case, off, outs))
                counts[outs.pop()] += 1
            tallies[m][case] = counts
    missed = {'r2': [n for n in names if n not in R2_CAUGHT], 'ck1': list(NEW_VECTORS), 'xk1': []}
    for m in MODES:
        require(tallies[m]['unexposed'] == {'owner': 8, 'attacker': 0, 'nobody': 0}, ('unexposed', m))
        for n in names:
            want = {'owner': 1, 'attacker': 7, 'nobody': 0} if n in missed[m] else \
                {'owner': 0, 'attacker': 0, 'nobody': 8}
            require(tallies[m][n] == want, (m, n, tallies[m][n]))
    cells = len(names) * len(r2.OFFSETS)
    lost = {m: sum(tallies[m][n]['attacker'] for n in names) for m in MODES}
    require((lost['r2'], lost['ck1'], lost['xk1'], cells) == (63, 21, 0, 88), (lost, cells))

    rng = random.Random(864)
    probe = XIndex(r2.hash160, rt)
    targets = {probe.key(rt.parse_point(p, False)[0]) for p in pubs}
    made = 0
    while made < 2000:
        xb = rng.randbytes(32)
        par = rng.getrandbits(1)
        if rt.lift_x(int.from_bytes(xb, 'big'), par) is None:
            continue
        probe.apply([('script', rt.push(bytes([2 + par]) + xb), 'legacy'),
                     ('script', bytes([rt.OP_1]) + rt.push(rng.randbytes(32)), 'p2tr_spk')], 1)
        made += 1
    probe_hits = len(targets & set(probe.first))
    require(probe_hits == 0, 'random probe hit a target x')

    z = z3_checks(lo, 25 * r2.BLOCKS_PER_YEAR)
    expect = {'ck1_attacker_admitted_on_new_vectors': 'sat',
              'ck1_attacker_admitted_on_rt857_vectors': 'unsat',
              'xk1_attacker_commit_admitted_any_vector': 'unsat',
              'xk1_griefer_entry_before_owner_commitment': 'unsat',
              'xk1_attacker_after_opening_admissible': 'unsat',
              'xk1_unexposed_owner_admissible_at_25_years': 'sat'}
    require(z == expect, ('z3', z))

    report = {
        'schema': 'sitoshi/dormant-recovery-xonly-exposure/4',
        'supersedes': 'DR-1 R2 key-hash index (Turn 850); answers Turn 857 CK-1',
        'bip84_keys_checked': len(pubs),
        'vectors': names,
        'new_vectors_beyond_turn857': list(NEW_VECTORS),
        'detection_per_vector': detect,
        'missed_vectors': missed,
        'replay_tallies': tallies,
        'exposed_cells': cells,
        'attacker_cells': lost,
        'index_entries_per_vector': entries,
        'index_bytes_per_vector': {n: {m: entries[n][m] * ENTRY_BYTES for m in ('ck1', 'xk1')}
                                   for n in names},
        'p2tr_output_bytes': {'ck1': 2 * ENTRY_BYTES, 'xk1': ENTRY_BYTES},
        'random_probe_points': made,
        'random_probe_target_hits': probe_hits,
        'rule': ('DR-1 R4 XK-1: FirstExposureX(HASH160(ser32(x))) over every valid point in any encoding, '
                 'every v1 program, every tapscript 32-byte push, every control-block internal key and every '
                 'P2SH redeemScript/P2WSH witnessScript push; checked at CR-F opening using x(P) from the '
                 'opening witness; admissible iff FirstExposureX > commitment height.'),
        'z3': z,
        'scope': ('Offline model over the R2 and Turn 857 reference code. Exposure at HQ-1000, CRQC latency '
                  'one block, same-height openings to the attacker (Turn 842). Placeholder signatures; no Core '
                  'validation. Mainnet index size is unmeasured (bounty T-1853). Reorg handling inherits the '
                  'Turn 854 design but has not been rerun with x-keyed entries. Off-chain xpub leaks remain the '
                  'honest limit. No funds at risk; consensus, R6.20 and v0.7 text unchanged.'),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.time() - t0, 2),
        'result': 'PASS',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS DR-1 R4 XK-1: 11 vectors x 8 offsets; attacker cells R2 %d / CK-1 %d / XK-1 %d of %d; '
          'CK-1 misses %s; unexposed owner 8/8 all modes; P2TR entry %d B vs %d B; probe hits %d; z3 ok; %.2fs'
          % (lost['r2'], lost['ck1'], lost['xk1'], cells, ','.join(NEW_VECTORS), ENTRY_BYTES,
             2 * ENTRY_BYTES, probe_hits, report['wall_seconds']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
