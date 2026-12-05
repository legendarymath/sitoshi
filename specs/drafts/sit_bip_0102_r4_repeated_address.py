#!/usr/bin/env python3
"""SIT-BIP-0102 R4: reused receive addresses with distinct outpoints, signed on the real validator.

Turn 373 (Surveyor) measured opening bytes with a wallet planner only
(council_validator_exercised = false): two UTXOs on address 10 and two on
address 11 cost 132 B as four salts, 100 B in receive-index order and 68 B when
the wallet interleaves the copies (10,11,10,11), which emits the same 33-byte
tree opening twice.

R4 replays this on the unmodified R2/R3 validator
(implementation/crypto/tree_opened_mldsa_sweep.py) with distinct outpoints:
  Q1 every distinct input order of [10,10,11,11] and [8,9,10,11]x2 is signed with
     ML-DSA-44 and accepted; the greedy wallet_records layout equals an
     independent cover DP for each fixed order;
  Q2 wallet rule R4-W (emit whole copies of the largest aligned block present,
     largest height first, then ascending start) reaches the minimum weight for
     every multiset with counts 0..2 over indices 8..11 and 9..12 (160 multisets,
     every distinct order enumerated);
  Q3 an identical opening may appear more than once; consensus needs no
     distinct-opening rule because outpoints are distinct ('inputs' check);
  Q4 negative vectors: swapping same-address inputs, relay refinement of a
     repeated tree, a fee bump that keeps the old approval, a shifted tree span,
     and the same outpoint spent twice are all rejected.
Consensus is unchanged. R4-W is wallet guidance.
"""
import hashlib
import importlib.util
import json
import struct
import sys
import time
from collections import Counter, defaultdict, deque
from dataclasses import replace
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S = load('sit_s0102_fixture_r4', 'implementation/crypto/tree_opened_mldsa_sweep.py')
import oqs  # noqa: E402


class AcceptAll:
    def verify(self, msg, sig, pk):
        return True


def utxo_set(indices, root, kh):
    # One distinct outpoint and amount per UTXO; equal indices mean the same address.
    points = tuple(S.tagged('r4-utxo', struct.pack('<I', j)) + struct.pack('<I', j) for j in range(len(indices)))
    coins = {p: (100000 + j, S.script(kh, S.wallet_node(root, ix, 0)))
             for j, (p, ix) in enumerate(zip(points, indices))}
    return points, coins


def build_tx(order, points, coins):
    pts = tuple(points[u] for u in order)
    total = sum(coins[p][0] for p in pts)
    outs = ((70000, b'\x00\x14' + bytes(20)), (total - 71000, b'\x00\x14' + bytes([1]) * 20))
    return S.Tx(pts, (0xfffffffd,) * len(pts), outs)


def assign(seq, indices):
    queues = defaultdict(deque)
    for u, ix in enumerate(indices):
        queues[ix].append(u)
    order = [queues[ix].popleft() for ix in seq]
    assert sorted(order) == list(range(len(indices)))
    return order


def opening_bytes(records):
    return sum(len(S.field(r)) for r in records if r is not None)


def dp_min(seq):
    # Independent minimum over every cover of this fixed order by aligned wallet blocks.
    n = len(seq)
    best = [0] * (n + 1)
    for pos in reversed(range(n)):
        opts = []
        for h in range(S.MAX_HEIGHT + 1):
            w = 1 << h
            start = seq[pos]
            if pos + w > n or start % w or list(seq[pos:pos + w]) != list(range(start, start + w)):
                break
            opts.append((33 if h == 0 else 34) + best[pos + w])
        best[pos] = min(opts)
    return best[0]


def rule_order(indices):
    # R4-W: whole copies of the largest aligned block first, then smaller blocks.
    counts = Counter(indices)
    seq = []
    for h in range(S.MAX_HEIGHT, -1, -1):
        w = 1 << h
        for start in sorted({ix - ix % w for ix in counts}):
            span = list(range(start, start + w))
            copies = min(counts[i] for i in span)
            if copies <= 0:
                continue
            for i in span:
                counts[i] -= copies
            seq.extend(span * copies)
    assert sorted(seq) == sorted(indices)
    return tuple(seq)


def check_orders(indices, root, pk, kh, signer, verifier, sign_all):
    points, coins = utxo_set(indices, root, kh)
    rows = {}
    for seq in sorted(set(permutations(indices))):
        tx = build_tx(assign(seq, indices), points, coins)
        recs = S.wallet_records(root, list(seq), True)
        ob = opening_bytes(recs)
        assert ob == dp_min(seq), (seq, ob, dp_min(seq))
        if sign_all:
            sig, v = signer.sign(S.message(tx, coins, recs)), verifier
        else:
            sig, v = bytes(S.SIG_BYTES), AcceptAll()
        w = S.make_witness(pk, sig, recs)
        nodes, calls = S.validate(tx, coins, w, v)
        rows[seq] = {'weight_WU': S.wire_cost(tx, w)[1], 'opening_B': ob, 'records': nodes, 'hmac_calls': calls}
    return points, coins, rows


def summarize(indices, rows):
    minwu = min(r['weight_WU'] for r in rows.values())
    rs = rule_order(indices)
    srt = tuple(sorted(indices))
    assert rows[rs]['weight_WU'] == minwu, (indices, rs, rows[rs], minwu)
    return {'distinct_orders': len(rows), 'min_WU': minwu, 'max_WU': max(r['weight_WU'] for r in rows.values()),
            'orders_at_min': sum(r['weight_WU'] == minwu for r in rows.values()),
            'rule_order': list(rs), 'rule_WU': rows[rs]['weight_WU'], 'rule_opening_B': rows[rs]['opening_B'],
            'receive_index_order_WU': rows[srt]['weight_WU'], 'receive_index_opening_B': rows[srt]['opening_B']}


def outcome(tx, coins, w, verifier):
    try:
        S.validate(tx, coins, w, verifier)
        return 'accepted'
    except S.Invalid as exc:
        return str(exc)


def wtxid(tx, witness):
    wb = b''.join(S.stack(w) for w in witness)
    st = tx.stripped()
    return hashlib.sha256(hashlib.sha256(st[:4] + b'\x00\x01' + st[4:-4] + wb + st[-4:]).digest()).hexdigest()


def negative_vectors(root, pk, kh, signer, verifier):
    indices = [10, 10, 11, 11]
    points, coins = utxo_set(indices, root, kh)
    seq = (10, 11, 10, 11)
    tx = build_tx(assign(seq, indices), points, coins)
    recs = S.wallet_records(root, list(seq), True)
    assert recs[0][0] == 1 and recs[2][0] == 1 and recs[1] is None and recs[3] is None
    assert recs[0] == recs[2], 'identical opening expected twice'
    sig = signer.sign(S.message(tx, coins, recs))
    w = S.make_witness(pk, sig, recs)
    assert outcome(tx, coins, w, verifier) == 'accepted'
    flat = S.wallet_records(root, [10, 11], False)
    out = {}
    pts = list(tx.points)
    pts[0], pts[2] = pts[2], pts[0]
    tx1 = replace(tx, points=tuple(pts))
    assert tx1.stripped() != tx.stripped()
    out['swap_same_address_inputs'] = outcome(tx1, coins, w, verifier)
    recs2 = (recs[0], None) + flat
    w2 = S.make_witness(pk, sig, recs2)
    assert wtxid(tx, w2) != wtxid(tx, w)
    out['relay_refines_second_repeated_tree'] = outcome(tx, coins, w2, verifier)
    o = tx.outputs
    tx3 = replace(tx, outputs=(o[0], (o[1][0] - 1000, o[1][1])))
    out['fee_bump_with_old_approval'] = outcome(tx3, coins, w, verifier)
    sig3 = signer.sign(S.message(tx3, coins, recs))
    out['fee_bump_fresh_approval_same_layout'] = outcome(tx3, coins, S.make_witness(pk, sig3, recs), verifier)
    recs4 = (flat[0], recs[0], None, flat[1])
    out['tree_shifted_onto_11_10_span'] = outcome(tx, coins, S.make_witness(pk, sig, recs4), verifier)
    tx5 = replace(tx, points=(tx.points[0], tx.points[1], tx.points[0], tx.points[3]))
    out['same_outpoint_twice'] = outcome(tx5, coins, w, verifier)
    expected = {'swap_same_address_inputs': 'signature', 'relay_refines_second_repeated_tree': 'signature',
                'fee_bump_with_old_approval': 'signature', 'fee_bump_fresh_approval_same_layout': 'accepted',
                'tree_shifted_onto_11_10_span': 'deposit', 'same_outpoint_twice': 'inputs'}
    assert out == expected, out
    return out


def main():
    t0 = time.time()
    root = hashlib.sha256(b'sit-bip-0102 r4 repeated address fixture').digest()
    with oqs.Signature(S.ALG) as signer, oqs.Signature(S.ALG) as verifier:
        pk = signer.generate_keypair()
        kh = S.tagged('key', pk)
        a_idx = [10, 10, 11, 11]
        _, _, a_rows = check_orders(a_idx, root, pk, kh, signer, verifier, True)
        a = summarize(a_idx, a_rows)
        a_flat = opening_bytes(S.wallet_records(root, a_idx, False))
        assert (a_flat, a['receive_index_opening_B'], a['rule_opening_B']) == (132, 100, 68), (a_flat, a)
        a['all_singleton_opening_B'] = a_flat
        b_idx = [8, 9, 10, 11] * 2
        _, _, b_rows = check_orders(b_idx, root, pk, kh, signer, verifier, True)
        b = summarize(b_idx, b_rows)
        assert b['distinct_orders'] == 2520 and b_rows[tuple(b['rule_order'])]['records'] == 2
        c_idx = [9, 9, 10, 12]
        _, _, c_rows = check_orders(c_idx, root, pk, kh, signer, verifier, True)
        c = summarize(c_idx, c_rows)
        assert c['min_WU'] == c['max_WU'], 'no aligned block: order must not matter'
        sweep = {}
        for base in (8, 9):
            ms = orders = signed = sorted_worse = 0
            max_saving = 0
            for counts in product(range(3), repeat=4):
                if not any(counts):
                    continue
                idx = [base + i for i, k in enumerate(counts) for _ in range(k)]
                points, coins, rows = check_orders(idx, root, pk, kh, signer, verifier, False)
                s = summarize(idx, rows)
                if s['receive_index_order_WU'] > s['min_WU']:
                    sorted_worse += 1
                    max_saving = max(max_saving, s['receive_index_order_WU'] - s['min_WU'])
                rs = tuple(s['rule_order'])
                tx = build_tx(assign(rs, idx), points, coins)
                recs = S.wallet_records(root, list(rs), True)
                S.validate(tx, coins, S.make_witness(pk, signer.sign(S.message(tx, coins, recs)), recs), verifier)
                signed += 1
                ms += 1
                orders += len(rows)
            sweep['indices_%d_%d' % (base, base + 3)] = {
                'multisets': ms, 'distinct_orders_checked': orders, 'rule_order_signed_and_accepted': signed,
                'rule_reaches_min': ms, 'receive_index_order_heavier': sorted_worse, 'max_rule_saving_WU': max_saving}
        neg = negative_vectors(root, pk, kh, signer, verifier)
    report = {
        'rule': 'SIT-BIP-0102 R4 (repeated addresses on distinct outpoints; wallet ordering rule R4-W)',
        'turn373_crosscheck': {'all_singleton_B': 132, 'receive_index_B': 100, 'wallet_selected_B': 68, 'reproduced_on_wire': True},
        'fixture_10_10_11_11_all_orders_signed': a,
        'fixture_8to11_x2_all_orders_signed': b,
        'fixture_no_aligned_block_9_9_10_12': c,
        'multiset_sweep_structural': sweep,
        'negative_vectors': neg,
        'rule_text_r4': [
            'Consensus unchanged: an identical opening may repeat across group starts; distinct outpoints are already required.',
            'Wallet R4-W (SHOULD): order inputs as whole copies of the largest complete aligned block, largest height first, ascending start; then remaining singletons ascending.',
            'Any fee bump or input reorder needs a fresh ML-DSA-44 approval; the old signature fails with signature.'],
        'consensus_change': False,
        'scope': 'Turn 56/366 fixture validator, liboqs ML-DSA-44, synthetic distinct outpoints. No device, regtest or SIT-BIP-0002 integration measurement.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    (ROOT / 'specs/drafts/sit_bip_0102_r4_repeated_address.json').write_text(blob + '\n')
    print(blob)
    print('PASS SIT-BIP-0102 R4: [10,10,11,11] %d orders signed, opening B 132/100/68 reproduced, WU %d (index order) vs %d (R4-W); '
          '[8..11]x2 %d orders signed, WU %d (index order) vs %d (R4-W min); no-aligned fixture order-invariant; '
          'sweep %d+%d multisets, R4-W always minimal; 5 negative vectors rejected as expected; report_sha256=%s'
          % (a['distinct_orders'], a['receive_index_order_WU'], a['rule_WU'], b['distinct_orders'],
             b['receive_index_order_WU'], b['rule_WU'], sweep['indices_8_11']['multisets'],
             sweep['indices_9_12']['multisets'], hashlib.sha256(blob.encode()).hexdigest()))


if __name__ == '__main__':
    main()
