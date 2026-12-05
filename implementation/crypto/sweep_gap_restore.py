"""Test deposit discovery and exact subtree openings for a shared ML-DSA wallet.

The address index is synthetic. An opaque lookup tag commits to a real ML-DSA
public key and a per-slot seed. The archive supplies complete funding history
or its current UTXO projection. No Bitcoin script, RPC or hardware is modeled.
Opening costs are measured on the complete live set, independently of discovery.
Seed payload excludes positions, transaction framing and signatures. This is an
independent tree model, not a serialization of the Turn 17 consensus fixture.
"""

import hashlib
import hmac
import json
from functools import lru_cache

import oqs


CAPACITY = 1024
GAP = 20
# Public deterministic test data. Never use this root for a wallet.
TEST_ROOT = hashlib.sha256(b'Sitoshi survey / restore fixture').digest()


def child(seed, right):
    return hmac.digest(seed, b'right' if right else b'left', 'sha256')


def restored_tree():
    @lru_cache(maxsize=None)
    def seed_at(node):
        if node == 1:
            return TEST_ROOT
        return child(seed_at(node // 2), node % 2)

    return seed_at


def lookup_tag(key_id, seed):
    return hashlib.sha256(b'Sitoshi survey lookup\x00' + key_id + seed).digest()


def scan(archive, key_id, view, issued_count):
    # issued_count is an exclusive derivation bound from the backup. Zero
    # denotes seed-only restore. Each observable hit extends the lookahead.
    seed_at = restored_tree()
    stop = min(CAPACITY, issued_count + GAP)
    slot = 0
    live = set()
    while slot < stop:
        tag = lookup_tag(key_id, seed_at(CAPACITY + slot))
        state = archive.get(tag)
        if state == 'live' or (view == 'history' and state == 'spent'):
            stop = min(CAPACITY, max(stop, slot + 1 + GAP))
            if state == 'live':
                live.add(slot)
        slot += 1
    return live, slot


def cover(slots):
    # Merge aligned siblings only. A parent can then reveal exactly the same
    # slots as the two openings it replaces, including at a tree boundary.
    pending = set(slots)
    width = 1
    roots = []
    while pending:
        parents = set()
        for index in pending:
            if (index ^ 1) in pending:
                parents.add(index // 2)
            else:
                roots.append((index * width, width))
        pending = parents
        width *= 2
    return sorted(roots)


def oracle_cost(mask, width):
    # Independent minimum over all exact dyadic covers of this small tree.
    if not mask:
        return 0
    if width == 1:
        return 1
    half = width // 2
    split = oracle_cost(mask & ((1 << half) - 1), half) + oracle_cost(mask >> half, half)
    if mask == (1 << width) - 1:
        return min(1, split)
    return split


def covered_slots(roots):
    return [slot for start, width in roots for slot in range(start, start + width)]


def check_cover_oracle():
    for mask in range(1 << 8):
        slots = {i for i in range(8) if mask & (1 << i)}
        roots = cover(slots)
        assert covered_slots(roots) == sorted(slots)
        assert len(roots) == oracle_cost(mask, 8)


def opening_receipt(live, archive, key_id):
    sender_seed = restored_tree()
    roots = cover(live)
    direct_payload = b''.join(sender_seed(CAPACITY + i) for i in sorted(live))
    openings = []
    for start, width in roots:
        node = CAPACITY // width + start // width
        openings.append(sender_seed(node))
    cover_payload = b''.join(openings)
    opened = {}
    calls = 0

    def expand(start, width, seed):
        nonlocal calls
        if width == 1:
            assert start not in opened
            opened[start] = lookup_tag(key_id, seed)
            return
        half = width // 2
        calls += 2
        expand(start, half, child(seed, False))
        expand(start + half, half, child(seed, True))

    for (start, width), seed in zip(roots, openings):
        expand(start, width, seed)
    assert set(opened) == live
    for slot, tag in opened.items():
        assert tag == lookup_tag(key_id, sender_seed(CAPACITY + slot))
        assert archive[tag] == 'live'
    assert calls == 2 * (len(live) - len(roots))
    return {
        'live_deposits': len(live), 'exact_subtrees': len(roots),
        'individual_seed_payload_B': len(direct_payload),
        'cover_seed_payload_B': len(cover_payload),
        'extra_framing_B_at_break_even': len(direct_payload) - len(cover_payload),
        'child_HMAC_calls_to_expand': calls,
    }


def run_case(name, funded, live, key_id):
    assert live <= funded and max(funded) < CAPACITY
    seed_at = restored_tree()
    archive = {
        lookup_tag(key_id, seed_at(CAPACITY + slot)): ('live' if slot in live else 'spent')
        for slot in funded
    }
    assert len(archive) == len(funded)
    current_count = max(funded) + 1
    receipts = []
    for view in ('history', 'utxo'):
        for backup, count in (('seed_only', 0), ('older_backup', 64), ('current_backup', current_count)):
            found, queried = scan(archive, key_id, view, count)
            assert found <= live
            if backup == 'current_backup':
                assert found == live
            if name == 'gap_19':
                assert found == live
            if name == 'gap_20' and backup != 'current_backup':
                assert found == set(range(64)) and queried == 84
            if name == 'spent_prefix' and backup == 'seed_only':
                assert found == (live if view == 'history' else set())
            missing = live - found
            receipts.append({
                'view': view, 'backup': backup, 'issued_count': count,
                'addresses_queried': queried, 'recovered_live': len(found),
                'missing_live': len(missing), 'first_missing_slot': min(missing, default=None),
            })
    costs = opening_receipt(live, archive, key_id)
    if name == 'alternating_live':
        assert costs['exact_subtrees'] == len(live)
        assert costs['extra_framing_B_at_break_even'] == 0
    return {'case': name, 'restore': receipts, 'opening_cost_for_all_live_deposits': costs}


def main():
    check_cover_oracle()
    with oqs.Signature('ML-DSA-44') as signer:
        pubkey = signer.generate_keypair()
    key_id = hashlib.sha256(pubkey).digest()
    cases = [
        ('spent_prefix', set(range(384)), set(range(128, 384))),
        ('alternating_live', set(range(512)), set(range(0, 512, 2))),
    ]
    for gap in (GAP - 1, GAP):
        second_start = 64 + gap
        funded = set(range(64)) | set(range(second_start, second_start + 192))
        cases.append((f'gap_{gap}', funded, funded))
    rows = [run_case(name, funded, live, key_id) for name, funded, live in cases]
    print(json.dumps({
        'profile': 'ML-DSA-44', 'generated_public_key_B': len(pubkey),
        'gap_limit': GAP, 'tree_capacity': CAPACITY, 'small_tree_masks_checked': 1 << 8,
        'rows': rows,
        'scope': 'Synthetic address archive and exact seed payloads. Transaction weight, device time and chain synchronization are outside this measurement.',
    }, indent=2))
    print('PASS discovery boundaries, backup recovery, minimum covers and exact seed expansion')


if __name__ == '__main__':
    main()
