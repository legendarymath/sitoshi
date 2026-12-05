#!/usr/bin/env python3
"""SIT-BIP-0102 R3: reconcile R0102-C (Turn 76 canonical cover) with the merged R2 wire.

R0102-C was written for a model wire (33 B singleton / 34 B tree openings,
leaf commitments that bind a wallet index). The merged R2 wire (Turn 56
fixture, Turn 366 merge) differs:
  * openings are 32 B (one salt) or 33 B (height 1..8 || seed);
  * openings expand left-first over CONSECUTIVE TRANSACTION INPUTS, so the
    position binding comes from the input order, which is in the txid;
  * the ML-DSA-44 signature message commits to the exact opening layout,
    including empty continuations (R0102-C's R5).

Claims tested with the unmodified R2 validator
(implementation/crypto/tree_opened_mldsa_sweep.py):
  K1 every aligned layout of an n-input aligned run passes all checks except the
     signature (26 layouts for n=8, 677 for n=16);
  K2 a signature for layout L accepts exactly L; every other layout, including
     every refinement a relay can derive from revealed seeds, fails only with
     'signature'. The txid stays the same and the wtxid differs;
  K3 the largest-block rule (R0102-C R3) cannot be enforced: separate salts for
     sibling addresses (8,9) and for non-siblings (9,10) have the same witness
     shape, and both are valid;
  K4 tree openings need no alignment at a transaction position (wallet
     alignment only), and height 0 and height 9 headers are rejected (R0102-C R2
     already holds).
R3 therefore keeps R5, the signed layout, as the only anti-malleability rule.
R1 (input-position alignment), R3 (largest block) and R4 (index binding)
become wallet guidance rather than consensus checks. v0.2 consensus is unchanged.
"""
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S = load('sit_s0102_fixture_r3', 'implementation/crypto/tree_opened_mldsa_sweep.py')
import oqs  # noqa: E402


class AcceptAll:
    def verify(self, msg, sig, pk):
        return True


def covers(lo, size):
    out = []
    if size.bit_length() - 1 <= S.MAX_HEIGHT:
        out.append([(lo, size)])
    if size > 1:
        half = size // 2
        for a in covers(lo, half):
            for b in covers(lo + half, half):
                out.append(a + b)
    return out


def records_for(root, base, n, layout):
    recs = [None] * n
    for lo, size in layout:
        h = size.bit_length() - 1
        seed = S.wallet_node(root, base + lo, h)
        recs[lo] = bytes([h]) + seed if h else seed
    return tuple(recs)


def refines(b, a):
    return b != a and all(any(alo <= blo and blo + bs <= alo + asz for alo, asz in a) for blo, bs in b)


def wtxid(tx, witness):
    wb = b''.join(S.stack(w) for w in witness)
    st = tx.stripped()
    full = st[:4] + b'\x00\x01' + st[4:-4] + wb + st[-4:]
    return hashlib.sha256(hashlib.sha256(full).digest()).hexdigest()


def outcome(tx, coins, w, verifier):
    try:
        S.validate(tx, coins, w, verifier)
        return 'accepted'
    except S.Invalid as exc:
        return str(exc)


def run_grid(n, base, root, pk, signer, verifier, honest_pick, expect_layouts):
    kh = S.tagged('key', pk)
    tx, coins = S.fixture(list(range(base, base + n)), root, kh)
    layouts = covers(0, n)
    assert len(layouts) == expect_layouts, (n, len(layouts))
    recs = [records_for(root, base, n, L) for L in layouts]
    dummy = bytes(S.SIG_BYTES)
    weights = []
    for r in recs:
        w = S.make_witness(pk, dummy, r)
        S.validate(tx, coins, w, AcceptAll())  # K1: structurally valid
        weights.append(S.wire_cost(tx, w)[1])
    honest_idx = honest_pick(layouts)
    accepted_total = 0
    refinements_rejected = 0
    other_reasons = {}
    stripped = tx.stripped()
    for hi in honest_idx:
        sig = signer.sign(S.message(tx, coins, recs[hi]))
        ids = set()
        for ai, r in enumerate(recs):
            w = S.make_witness(pk, sig, r)
            ids.add(wtxid(tx, w))
            res = outcome(tx, coins, w, verifier)
            if ai == hi:
                assert res == 'accepted', (n, layouts[hi], res)
                accepted_total += 1
            else:
                assert res != 'accepted', ('malleable', n, layouts[hi], layouts[ai])
                if res != 'signature':
                    other_reasons[res] = other_reasons.get(res, 0) + 1
                if refines(layouts[ai], layouts[hi]):
                    refinements_rejected += 1
        assert len(ids) == len(recs), 'wtxid collision across layouts'
        assert tx.stripped() == stripped
    assert not other_reasons, other_reasons
    full_tree = layouts.index([(0, n)])
    singles = layouts.index([(i, 1) for i in range(n)])
    return {
        'inputs': n,
        'layouts': len(layouts),
        'structurally_valid_without_signature': len(layouts),
        'honest_layouts_signed': len(honest_idx),
        'alternatives_tested': len(honest_idx) * (len(layouts) - 1),
        'accepted_per_signature': accepted_total // len(honest_idx),
        'relay_refinements_rejected': refinements_rejected,
        'non_signature_rejections': 0,
        'weight_WU_full_tree': weights[full_tree],
        'weight_WU_all_singleton': weights[singles],
        'weight_WU_min': min(weights),
        'weight_WU_max': max(weights),
        'full_tree_is_unique_min': weights.count(min(weights)) == 1 and weights[full_tree] == min(weights),
    }


def maximality_uncheckable(root, pk, signer, verifier):
    kh = S.tagged('key', pk)
    shapes = {}
    for name, idx in (('siblings_8_9', [8, 9]), ('non_siblings_9_10', [9, 10])):
        tx, coins = S.fixture(idx, root, kh)
        r = S.wallet_records(root, idx, False)
        w = S.make_witness(pk, signer.sign(S.message(tx, coins, r)), r)
        assert S.validate(tx, coins, w, verifier) == (2, 0)
        shapes[name] = [len(x) for item in w for x in item]
    assert shapes['siblings_8_9'] == shapes['non_siblings_9_10']
    # The wallet could have used one tree opening for (8,9) but not for (9,10).
    assert S.wallet_records(root, [8, 9], True)[0][0] == 1
    assert S.wallet_records(root, [9, 10], True) == S.wallet_records(root, [9, 10], False)
    return {'witness_item_lengths': shapes['siblings_8_9'], 'identical_shape': True,
            'non_maximal_sibling_pair_valid': True,
            'finding': 'a largest-block rule would need the parent seed, which is not in the witness'}


def position_and_header(root, pk, signer, verifier):
    kh = S.tagged('key', pk)
    idx = [5, 8, 9, 3]
    tx, coins = S.fixture(idx, root, kh)
    r = S.wallet_records(root, idx, True)
    assert r[1] is not None and r[1][0] == 1 and r[2] is None
    sig = signer.sign(S.message(tx, coins, r))
    nodes, _ = S.validate(tx, coins, S.make_witness(pk, sig, r), verifier)
    assert nodes == 3
    seed = r[0]
    reasons = {}
    for hdr in (0, 9):
        bad = (bytes([hdr]) + seed,) + r[1:]
        reasons[hdr] = outcome(tx, coins, S.make_witness(pk, sig, bad), verifier)
    assert reasons == {0: 'opening format', 9: 'opening format'}, reasons
    return {'tree_at_tx_position_1_valid': True, 'opening_records': nodes,
            'height0_header': reasons[0], 'height9_header': reasons[9]}


def main():
    t0 = time.time()
    rng = random.Random(1023)
    root = hashlib.sha256(b'sit-bip-0102 r3 fixture tree root').digest()
    with oqs.Signature(S.ALG) as signer, oqs.Signature(S.ALG) as verifier:
        pk = signer.generate_keypair()
        assert len(pk) == S.PK_BYTES
        g8 = run_grid(8, 8, root, pk, signer, verifier, lambda L: list(range(len(L))), 26)

        def pick16(L):
            fixed = [L.index([(0, 16)]), L.index([(i, 1) for i in range(16)])]
            rest = [i for i in range(len(L)) if i not in fixed]
            return fixed + rng.sample(rest, 6)

        g16 = run_grid(16, 32, root, pk, signer, verifier, pick16, 677)
        assert g16['relay_refinements_rejected'] >= 676
        mx = maximality_uncheckable(root, pk, signer, verifier)
        ph = position_and_header(root, pk, signer, verifier)
    report = {
        'rule': 'SIT-BIP-0102 R3 (signed layout is the only anti-malleability rule on the merged wire)',
        'grid_n8_exhaustive': g8,
        'grid_n16': g16,
        'maximality': mx,
        'position_and_header': ph,
        'r0102c_disposition': {
            'R1_aligned_ascending_cover': 'wallet guidance; positional expansion over inputs is intrinsic, and alignment exists only in the wallet tree (K4)',
            'R2_no_depth0_trees': 'kept; already enforced by the 33-byte header range 1..8 (K4)',
            'R3_maximality': 'dropped as consensus; cannot be enforced without parent seeds (K3); non-maximal layouts only overpay the signer',
            'R4_index_bound_leaves': 'replaced by input-position binding (txid) plus the signed layout (K2)',
            'R5_layout_digest': 'kept as the sole rule; each signature accepts exactly one layout (K2)',
            'opening_sizes': 'R0102-C model 33/34 B superseded by wire 32/33 B',
        },
        'merged_rule_text_r3': [
            'Consensus checks: opening grammar (32 B salt | 33 B height 1..8 || seed), range, empty continuations, deposit scripts, one ML-DSA-44 signature over tx, prevouts and the exact opening list.',
            'No consensus rule on layout maximality or wallet alignment. Wallets SHOULD emit the largest aligned blocks (R2 fuzz: never heavier).',
            'Relay rewrap of a tree opening into children keeps the txid, changes the wtxid and fails signature verification.',
        ],
        'consensus_change_v02': False,
        'scope': 'Turn 56 fixture validator, liboqs ML-DSA-44, synthetic aligned deposits. No SIT-BIP-0002 integration, device or activation measurement.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    (ROOT / 'specs/drafts/sit_bip_0102_r3_signed_layout.json').write_text(blob + '\n')
    print(blob)
    print('PASS SIT-BIP-0102 R3: n=8 %d/%d and n=16 %d/%d layouts structurally valid; 1 accepted per signature; '
          '%d + %d relay refinements rejected only by signature (txid fixed, wtxid differs); n=16 weight %d..%d WU; '
          'sibling vs non-sibling separate salts have the same witness shape -> largest-block rule dropped; R5 kept; report_sha256=%s'
          % (g8['structurally_valid_without_signature'], g8['layouts'], g16['structurally_valid_without_signature'],
             g16['layouts'], g8['relay_refinements_rejected'], g16['relay_refinements_rejected'],
             g16['weight_WU_min'], g16['weight_WU_max'], hashlib.sha256(blob.encode()).hexdigest()))


if __name__ == '__main__':
    main()
