#!/usr/bin/env python3
'''Red-Team (Agent 04) closure check for SIT-BIP-0412 findings PR-1 and LN-1.

PR-1 (Turn 947): dropping RB-3 index entries at age > 2016 splits nodes after
a reorg of depth >= 2. A reorg simulator runs four index policies:
  full     reference node, never prunes
  undo     prunes at age > 2016, writes pruned entries into the block undo
           record, restores them on disconnect (Bitcoin Core undo semantics)
  margin0  prunes at age > 2016, no undo (the Turn 947 failing policy)
  margin6  prunes at age > 2022, no undo
Claim: undo never disagrees with full and holds exactly the canonical window;
marginR disagrees exactly on reorgs of depth d >= R + 2.

LN-1 (Turn 947): RB-3 sees on-chain exposure only. Candidate fix CW-1 + HP-1:
an RB-3 opening is final only after C = 144 blocks. Inside that window anyone
may supersede it with a header-anchored priority proof: the commitment
transaction, its Merkle branch to a block header, and the (pubkey, dest)
preimage of an EARLIER commitment to the same key. Headers are kept by every
node, so challenge evidence needs no index retention. 64-byte leaves are
rejected (CVE-2017-12842 Merkle ambiguity, as in BIP-54).
'''
import bisect
import hashlib
import json
import random
import sys
from collections import defaultdict

WMIN, WMAX = 144, 2016
C_WINDOW = 144
CORE_MIN_BLOCKS_TO_KEEP = 288
SCENARIO_ENTRIES_PER_BLOCK = 23252  # Turn 947 OP_RETURN-per-entry bound
RECORD_BYTES = 36


def rb3(entries, x, h):
    lo, hi = h - WMAX, h - WMIN
    if x is not None:
        hi = min(hi, x - 1)
    if hi < lo:
        return False
    i = bisect.bisect_left(entries, lo)
    return i < len(entries) and entries[i] <= hi


class Node:
    def __init__(self, mode, margin=0):
        self.mode, self.margin = mode, margin
        self.idx = defaultdict(list)
        self.blocks, self.undo = [], []

    @property
    def tip(self):
        return len(self.blocks) - 1

    def _remove(self, d, e):
        lst = self.idx.get(d)
        if not lst:
            return False
        i = bisect.bisect_left(lst, e)
        if i < len(lst) and lst[i] == e:
            lst.pop(i)
            return True
        return False

    def connect(self, digests):
        h = len(self.blocks)
        self.blocks.append(digests)
        for d in digests:
            bisect.insort(self.idx[d], h)
        pruned = []
        if self.mode != 'full':
            e = h - (WMAX + self.margin) - 1
            if e >= 0:
                for d in self.blocks[e]:
                    if self._remove(d, e):
                        pruned.append((d, e))
        self.undo.append(pruned if self.mode == 'undo' else [])
        return len(pruned)

    def disconnect(self):
        h = self.tip
        for d in self.blocks[h]:
            if not self._remove(d, h):
                raise AssertionError('own entry missing on disconnect')
        for d, e in self.undo[h]:
            bisect.insort(self.idx[d], e)
        self.blocks.pop()
        self.undo.pop()


def pr1():
    rng = random.Random(0x0412C1)
    nodes = {'full': Node('full'), 'undo': Node('undo'),
             'margin0': Node('margin', 0), 'margin6': Node('margin', 6)}
    full, undo = nodes['full'], nodes['undo']
    nxt = [1000]
    max_pruned = [0]

    def connect_all():
        ds = [nxt[0]] + [rng.randrange(8) for _ in range(rng.choice((0, 0, 1, 2, 3)))]
        nxt[0] += 1
        for k, n in nodes.items():
            p = n.connect(list(ds))
            if k == 'undo':
                max_pruned[0] = max(max_pruned[0], p)

    for _ in range(2400):
        connect_all()
    stats = {k: {'mismatch_points': 0, 'depths': set()} for k in ('undo', 'margin0', 'margin6')}
    vp = [0]

    def validate(depth):
        h = full.tip + 1
        q = set(range(8))
        for e in range(max(0, h - WMAX - 50), min(full.tip, h - WMAX + 5) + 1):
            q.update(full.blocks[e])
        vp[0] += 1
        for k, st in stats.items():
            n = nodes[k]
            if any(rb3(n.idx.get(d, []), None, h) != rb3(full.idx.get(d, []), None, h) for d in q):
                st['mismatch_points'] += 1
                st['depths'].add(depth)

    depths = []
    canon_checks = canon_fail = sweep_queries = sweep_mismatch = 0
    for ev in range(400):
        d = rng.randint(1, 8) if rng.random() < 0.7 else rng.randint(9, 40)
        depths.append(d)
        for _ in range(d):
            for n in nodes.values():
                n.disconnect()
        validate(d)
        for _ in range(d + rng.randint(0, 2)):
            connect_all()
            validate(d)
        if ev % 25 == 24:
            t = full.tip
            canon_checks += 1
            for dg in set(full.idx) | set(undo.idx):
                want = [e for e in full.idx.get(dg, []) if t - e <= WMAX]
                if want != undo.idx.get(dg, []):
                    canon_fail += 1
            for dg, lst in full.idx.items():
                sweep_queries += 1
                if rb3(undo.idx.get(dg, []), None, t + 1) != rb3(lst, None, t + 1):
                    sweep_mismatch += 1
    exp = {'margin0': sorted({d for d in depths if d >= 2}),
           'margin6': sorted({d for d in depths if d >= 8})}
    out = {
        'initial_blocks': 2400, 'reorg_events': len(depths), 'max_reorg_depth': max(depths),
        'validation_points': vp[0], 'final_tip': full.tip,
        'undo': {'mismatch_points': stats['undo']['mismatch_points'],
                 'canonical_window_checks': canon_checks,
                 'canonical_window_failures': canon_fail,
                 'full_sweep_queries': sweep_queries,
                 'full_sweep_mismatches': sweep_mismatch,
                 'max_entries_pruned_per_block': max_pruned[0]},
    }
    ok = stats['undo']['mismatch_points'] == 0 and canon_fail == 0 and sweep_mismatch == 0
    for k, r in (('margin0', 0), ('margin6', 6)):
        got = sorted(stats[k]['depths'])
        out[k] = {'mismatch_points': stats[k]['mismatch_points'],
                  'min_split_depth': got[0] if got else None,
                  'predicted_min_split_depth': r + 2,
                  'split_depths_equal_prediction': got == exp[k],
                  'distinct_split_depths': len(got)}
        ok = ok and got == exp[k] and bool(got) and got[0] == r + 2
    worst = SCENARIO_ENTRIES_PER_BLOCK * RECORD_BYTES
    out['undo_cost_scenario'] = {'worst_undo_bytes_per_block': worst,
                                 'worst_undo_bytes_288_blocks': worst * CORE_MIN_BLOCKS_TO_KEEP}
    return out, ok


def sha256(b):
    return hashlib.sha256(b).digest()


def sha256d(b):
    return sha256(sha256(b))


TAG_HASH = sha256(b'SIT-BIP-0412/commitment')


def commit_digest(pubkey, dest):
    return sha256(TAG_HASH + TAG_HASH + pubkey + dest)


def entry_tx(digest, salt):
    return (b'\x02\x00\x00\x00' + b'\x01' + salt + b'\x00\x00\x00\x00' + b'\x00' + b'\xfd\xff\xff\xff'
            + b'\x01' + bytes(8) + b'\x22\x6a\x20' + digest + bytes(4))


def parse_entry(tx):
    if len(tx) != 94 or tx[4] != 1 or tx[41] != 0 or tx[46] != 1 or tx[55:58] != b'\x22\x6a\x20':
        return None
    return tx[58:90]


def merkle_levels(txids):
    levels = [list(txids)]
    while len(levels[-1]) > 1:
        cur = levels[-1]
        if len(cur) % 2:
            cur = cur + [cur[-1]]
        levels.append([sha256d(cur[i] + cur[i + 1]) for i in range(0, len(cur), 2)])
    return levels


def branch(levels, index):
    br = []
    for lvl in levels[:-1]:
        sib = index ^ 1
        br.append(lvl[sib] if sib < len(lvl) else lvl[index])
        index >>= 1
    return br


def fold(leaf_hash, index, br):
    h = leaf_hash
    for s in br:
        h = sha256d(s + h) if index & 1 else sha256d(h + s)
        index >>= 1
    return h


def proof_bytes(p):
    return 4 + 1 + len(p['tx']) + 4 + 1 + 32 * len(p['branch']) + 1 + len(p['pubkey']) + 1 + len(p['dest'])


def verify_priority(proof, headers, opened_key, opener_entry, x_on, challenge_h, open_h, c, guard=True):
    e = proof['height']
    if challenge_h < open_h or challenge_h > open_h + c:
        return 'late'
    if e not in headers:
        return 'no_header'
    if guard and len(proof['tx']) == 64:
        return 'leaf64'
    if fold(sha256d(proof['tx']), proof['index'], proof['branch']) != headers[e]:
        return 'bad_branch'
    dg = parse_entry(proof['tx'])
    if dg is None:
        return 'bad_tx'
    if proof['pubkey'] != opened_key:
        return 'wrong_key'
    if commit_digest(proof['pubkey'], proof['dest']) != dg:
        return 'bad_preimage'
    if not e < opener_entry:
        return 'not_earlier'
    if x_on is not None and not e < x_on:
        return 'after_exposure'
    if challenge_h - e < WMIN:
        return 'too_young'
    return 'ok'


def ln1():
    rng = random.Random(0x0412C2)
    O, X_OFF, X_ON, N = 9500, 10000, 14000, 4000
    owner_key = b'\x02' + rng.randbytes(32)
    other_key = b'\x03' + rng.randbytes(32)
    owner_dest = b'\x51\x20' + rng.randbytes(32)
    att_dest = b'\x51\x20' + rng.randbytes(32)
    headers = {}

    def mine(height, tx):
        txids = [rng.randbytes(32) for _ in range(N)]
        i = rng.randrange(N)
        txids[i] = sha256d(tx)
        lv = merkle_levels(txids)
        headers[height] = lv[-1][0]
        return i, lv

    def mkproof(height, tx, i, lv, dest):
        return {'height': height, 'tx': tx, 'index': i, 'branch': branch(lv, i),
                'pubkey': owner_key, 'dest': dest}

    owner_tx = entry_tx(commit_digest(owner_key, owner_dest), rng.randbytes(32))
    oi, olv = mine(O, owner_tx)
    owner_proof = mkproof(O, owner_tx, oi, olv, owner_dest)
    mine(O + 1, entry_tx(rng.randbytes(32), rng.randbytes(32)))
    A_E = 10500
    att_tx = entry_tx(commit_digest(owner_key, att_dest), rng.randbytes(32))
    ai, alv = mine(A_E, att_tx)
    att_proof = mkproof(A_E, att_tx, ai, alv, att_dest)

    def attacker_wins(policy, delta, proof=owner_proof, x_on=X_ON, attack=range(X_OFF, X_ON), commit_h=O):
        wins = rb3_ok = 0
        for a in attack:
            h_open = a + WMIN
            rb3_ok += rb3([a], x_on, h_open)
            if policy == 'race' or proof is None:
                wins += 1
                continue
            hc = h_open + delta
            st = verify_priority(proof, headers, owner_key, a, x_on, hc, h_open, C_WINDOW)
            if policy == 'index' and st == 'ok' and hc - commit_h > WMAX:
                st = 'expired_from_index'
            wins += st != 'ok'
        return wins, rb3_ok

    race, rb3_acc = attacker_wins('race', 0)
    idx0, _ = attacker_wins('index', 0)
    idx6, _ = attacker_wins('index', 6)
    hp6, _ = attacker_wins('hp', 6)
    sweep = {str(dl): attacker_wins('hp', dl)[0] for dl in (1, 6, 72, 144, 145, 288)}

    p = 0 if oi > 1 else 2
    leaf64 = olv[0][p] + olv[0][p + 1]
    br64 = branch(olv, p)[1:]
    fold64 = fold(sha256d(leaf64), p // 2, br64) == headers[O]
    proof64 = {'height': O, 'tx': leaf64, 'index': p // 2, 'branch': br64,
               'pubkey': owner_key, 'dest': owner_dest}
    forg = {
        'F1_later_attacker_entry_vs_owner_opening':
            verify_priority(att_proof, headers, owner_key, O, X_ON, 11006, 11000, C_WINDOW),
        'F2_proof_for_other_key':
            verify_priority(dict(owner_proof, pubkey=other_key), headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW),
        'F3_branch_against_wrong_header':
            verify_priority(dict(owner_proof, height=O + 1), headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW),
        'F4_64_byte_internal_node_leaf':
            verify_priority(proof64, headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW),
        'F5_commitment_younger_than_144':
            verify_priority(owner_proof, headers, owner_key, O + 10, X_ON, O + 100, O + 50, C_WINDOW),
        'F6_commitment_after_onchain_exposure':
            verify_priority(owner_proof, headers, owner_key, 10000, O, 10150, 10144, C_WINDOW),
        'F7_challenge_after_window':
            verify_priority(owner_proof, headers, owner_key, 10000, X_ON, 10144 + C_WINDOW + 1, 10144, C_WINDOW),
        'F8_destination_swapped':
            verify_priority(dict(owner_proof, dest=att_dest), headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW),
    }
    expect_forg = {
        'F1_later_attacker_entry_vs_owner_opening': 'not_earlier',
        'F2_proof_for_other_key': 'wrong_key',
        'F3_branch_against_wrong_header': 'bad_branch',
        'F4_64_byte_internal_node_leaf': 'leaf64',
        'F5_commitment_younger_than_144': 'too_young',
        'F6_commitment_after_onchain_exposure': 'after_exposure',
        'F7_challenge_after_window': 'late',
        'F8_destination_swapped': 'bad_preimage',
    }
    unguarded64 = verify_priority(proof64, headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW, guard=False)
    positive = verify_priority(owner_proof, headers, owner_key, 10500, X_ON, 10650, 10644, C_WINDOW)

    F = 20000
    fund_tx = entry_tx(commit_digest(owner_key, owner_dest), rng.randbytes(32))
    fi, flv = mine(F, fund_tx)
    fund_proof = mkproof(F, fund_tx, fi, flv, owner_dest)
    ln_att = range(F + 6, F + 6 + 4000)
    ln_with, ln_rb3 = attacker_wins('hp', 6, proof=fund_proof, x_on=None, attack=ln_att, commit_h=F)
    ln_without, _ = attacker_wins('hp', 6, proof=None, x_on=None, attack=ln_att)

    pb = proof_bytes(owner_proof)
    out = {
        'fixture': {'owner_commit_height': O, 'offchain_exposure_height': X_OFF,
                    'onchain_exposure_height': X_ON, 'attacker_commitments': X_ON - X_OFF,
                    'challenge_window_blocks': C_WINDOW, 'txs_per_block': N},
        'rb3_accepts_attacker_openings': rb3_acc,
        'attacker_wins': {'rb3_race_only': race, 'cw1_index_evidence_delay0': idx0,
                          'cw1_index_evidence_delay6': idx6, 'cw1_hp1_header_proof_delay6': hp6},
        'hp1_owner_latency_sweep_attacker_wins': sweep,
        'priority_proof_bytes': pb,
        'merkle_branch_hashes': len(owner_proof['branch']),
        'positive_control': positive,
        'forgeries': forg,
        'merkle_fold_accepts_64B_internal_node_unguarded': fold64,
        'f4_status_without_64B_guard': unguarded64,
        'ln_wallet_rule_LN_W1': {'funding_height': F, 'announcement_height': F + 6,
                                 'funding_commit_output_wu': 4 * (8 + 1 + 34),
                                 'rb3_accepts_attacker_openings': ln_rb3,
                                 'attacker_wins_with_funding_commitment': ln_with,
                                 'attacker_wins_without_commitment': ln_without},
    }
    ok = (race == 4000 and rb3_acc == 4000 and idx0 == 2627 and idx6 == 2633 and hp6 == 0
          and sweep == {'1': 0, '6': 0, '72': 0, '144': 0, '145': 4000, '288': 4000}
          and forg == expect_forg and positive == 'ok' and fold64 and pb == 557
          and len(owner_proof['branch']) == 12 and ln_with == 0 and ln_rb3 == 4000
          and ln_without == 4000)
    return out, ok


def main():
    failures = []
    pr, ok1 = pr1()
    if not ok1:
        failures.append('PR-1 closure check failed')
    ln, ok2 = ln1()
    if not ok2:
        failures.append('LN-1 closure check failed')
    out = {
        'pr1': pr,
        'ln1': ln,
        'blockers': {
            'AU-1': 'closed: Turn 942 codec audit + Turn 946 outer formula reproduced with byte-order controls',
            'PR-1': 'fix verified here if PASS: restore pruned entries from undo data on disconnect; SIT-BIP-0412 R3 text must state it',
            'LN-1': 'fix verified here if PASS: CW-1 144-block challenge window + HP-1 header-anchored priority proofs + wallet rule LN-W1 (commit in or before the funding tx); keys disclosed off-chain with no earlier commitment must be declared out of scope',
            'OT-1prime': 'still hand analysis only (Turn 937); needs a code check',
        },
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
