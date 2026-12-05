#!/usr/bin/env python3
'''SIT-BIP-0412 R3: undo-journaled index expiry (RB-4) and off-chain exposure scope (LN-1).

Red-Team Turn 947 raised two findings against R2 rule RB-3.

PR-1  A node that deletes index entries once they are older than 2,016 blocks
      rejects openings that an archival node accepts after a reorg of depth >= 2.
LN-1  RB-3 sees only on-chain exposure. A key published off-chain (for example
      BOLT 7 bitcoin_key_1/2 of an open P2WSH channel) lets a quantum attacker
      enter commitments that RB-3 treats as made before exposure.

R3 rule text
------------
RB-3 (unchanged)  An opening of digest D in the block at height h is valid iff
      some live index entry for D at height e has 144 <= h - e <= 2016 and
      e < E, where E is the first on-chain x-only exposure height of the key.

RB-4 (expiry is a block-connect state change, journaled in undo data)
      When block h is connected, after its own entries are added, every entry
      with e < h - 2016 is removed from the live index and appended to the
      undo record of block h in (digest, height) order. When block h is
      disconnected, its own entries are removed and the entries in its undo
      record are restored. A node MAY discard the RB-4 undo record of block h
      when it discards that block's UTXO undo data.

      Consequence: at every tip t the live index equals the active-chain
      entries with e >= t - 2016, whatever the reorg history. The node agrees
      with an archival node on every RB-3 verdict for any reorg it can process
      at all. Pruned Bitcoin Core nodes already cannot reorg past their undo
      horizon for the UTXO set, so RB-4 adds no new failure depth. A fixed
      retention margin of R blocks without undo instead splits at depth R + 2.

S-1 (security scope, text change)  RB-3 protects a key only against
      commitments entered after its first ON-CHAIN exposure. Keys disclosed
      off-chain are outside that guarantee.

W-1 (wallet rule for keys disclosed off-chain)  Before disclosing a key
      off-chain, the wallet enters each rung digest and re-enters the SAME
      digest at intervals of at most 2016 - 144 + 1 = 1,873 blocks until the
      coin is spent or the key appears on-chain. RB-3 is existential, so a
      re-entry by any party (a watchtower, for example) keeps the owner eligible.
      The digest commits to the owner's destination, so a re-entry cannot
      redirect funds. Re-entries made at or after on-chain exposure do not
      count. With W-1 the owner is eligible at every height the attacker is.
      LN-1b (both eligible at once, first confirmed opening wins) stays open
      for R4.

Standard library only.
'''
import bisect
import hashlib
import json
import random
import sys

MIN_AGE = 144
MAX_AGE = 2016
MAX_REFRESH = MAX_AGE - MIN_AGE + 1


def rb3(entries, h, E=None):
    lo = h - MAX_AGE
    hi = h - MIN_AGE
    if E is not None and E - 1 < hi:
        hi = E - 1
    if hi < lo:
        return False
    i = bisect.bisect_left(entries, lo)
    return i < len(entries) and entries[i] <= hi


class Node:
    '''mode: full (never expires), prune (delete at age > 2016, no undo),
    margin (delete at age > 2016 + R, no undo), rb4 (RB-4 undo journal).'''

    def __init__(self, mode, margin=0):
        self.mode = mode
        self.margin = margin
        self.idx = {}
        self.added = {}
        self.undo = {}
        self.tip = -1

    def _ins(self, d, e):
        bisect.insort(self.idx.setdefault(d, []), e)

    def _del(self, d, e):
        lst = self.idx[d]
        i = bisect.bisect_left(lst, e)
        if i == len(lst) or lst[i] != e:
            raise AssertionError('missing entry on disconnect')
        lst.pop(i)
        if not lst:
            del self.idx[d]

    def connect(self, digests):
        h = self.tip + 1
        self.tip = h
        self.added[h] = list(digests)
        for d in digests:
            self._ins(d, h)
        if self.mode == 'full':
            return
        cutoff = h - MAX_AGE - (self.margin if self.mode == 'margin' else 0)
        expired = []
        for d in sorted(self.idx):
            lst = self.idx[d]
            k = bisect.bisect_left(lst, cutoff)
            if k:
                expired.extend((d, e) for e in lst[:k])
                del lst[:k]
                if not lst:
                    del self.idx[d]
        if self.mode == 'rb4':
            self.undo[h] = expired

    def disconnect(self):
        h = self.tip
        for d in self.added.pop(h):
            self._del(d, h)
        for d, e in self.undo.pop(h, []):
            self._ins(d, e)
        self.tip = h - 1


def build(mode, margin, T, plant):
    n = Node(mode, margin)
    for h in range(T + 1):
        n.connect([d for d, e in plant if e == h])
    return n


def pr1_vectors():
    T = 5000
    D1 = bytes([1]) * 32
    D2 = bytes([2]) * 32
    plant = [(D1, T - 2017), (D2, T - 2023)]
    modes = [('full', 'full', 0), ('prune_2016', 'prune', 0), ('margin_6', 'margin', 6), ('rb4', 'rb4', 0)]
    rows, fails = [], []
    split = {'prune_2016': [], 'margin_6': [], 'rb4': []}
    for dep in (1, 2, 3, 6, 7, 8, 9, 64, 288):
        row = {'reorg_depth': dep}
        for key, mode, m in modes:
            n = build(mode, m, T, plant)
            for _ in range(dep):
                n.disconnect()
            h = n.tip + 1
            row[key] = [rb3(n.idx.get(D1, []), h), rb3(n.idx.get(D2, []), h)]
        rows.append(row)
        for k in split:
            if row[k] != row['full']:
                split[k].append(dep)
        e1, e2 = dep >= 2, dep >= 8
        if row['full'] != [e1, e2]:
            fails.append('full vector d=%d' % dep)
        if row['rb4'] != row['full']:
            fails.append('rb4 vector d=%d' % dep)
        if row['prune_2016'] != [False, False]:
            fails.append('prune vector d=%d' % dep)
        if row['margin_6'] != [e1, False]:
            fails.append('margin vector d=%d' % dep)
    if split['prune_2016'] != [2, 3, 6, 7, 8, 9, 64, 288]:
        fails.append('prune split depths')
    if split['margin_6'] != [8, 9, 64, 288]:
        fails.append('margin split depths')
    if split['rb4']:
        fails.append('rb4 split')
    return {'tip': T, 'entries': {'D1': T - 2017, 'D2': T - 2023}, 'rows': rows, 'split_depths': split}, fails


def rb4_boundaries():
    n = Node('rb4')
    D = bytes([3]) * 32
    e = 100
    for h in range(e + 2017):
        n.connect([D] if h == e else [])
    kept_at_age_2016 = n.tip == e + 2016 and e in n.idx.get(D, [])
    n.connect([])
    expired_at_age_2017 = D not in n.idx
    journaled = (D, e) in n.undo[e + 2017]
    n.disconnect()
    restored = e in n.idx.get(D, [])
    n.disconnect()
    accept_after_restore = rb3(n.idx.get(D, []), n.tip + 1)
    return {'kept_at_age_2016': kept_at_age_2016, 'expired_at_age_2017': expired_at_age_2017,
            'journaled_in_undo': journaled, 'restored_on_disconnect': restored,
            'opening_at_age_2016_after_restore': accept_after_restore}


def reorg_sim():
    rng = random.Random(0x041203)
    pool = [hashlib.sha256(b'SIT-BIP-0412/R3/%d' % i).digest() for i in range(64)]
    E_of = {d: (rng.randint(3000, 6000) if i % 3 == 0 else None) for i, d in enumerate(pool)}
    nodes = {'full': Node('full'), 'prune_2016': Node('prune'), 'margin_6': Node('margin', 6),
             'margin_144': Node('margin', 144), 'rb4': Node('rb4')}
    keys = ['prune_2016', 'margin_6', 'margin_144', 'rb4']
    st = {k: {'mismatched_queries': 0, 'mismatched_verdicts': 0, 'min_gap': None} for k in keys}
    meta = {'steps': 6000, 'reorgs': 0, 'queries': 0, 'verdicts_compared': 0,
            'invariant_checks': 0, 'invariant_failures': 0, 'max_reorg_depth': 0}
    hw = [-1]
    depths = [1, 2, 3, 6, 7, 8, 9, 20, 64, 145, 146, 147, 200, 288]

    def connect():
        b = [rng.choice(pool)] if rng.random() < 0.1 else []
        for n in nodes.values():
            n.connect(b)
        hw[0] = max(hw[0], nodes['full'].tip)

    def query():
        full = nodes['full']
        h = full.tip + 1
        gap = hw[0] - full.tip
        ref = [rb3(full.idx.get(d, []), h, E_of[d]) for d in pool]
        meta['queries'] += 1
        for k in keys:
            n = nodes[k]
            bad = sum(1 for d, r in zip(pool, ref) if rb3(n.idx.get(d, []), h, E_of[d]) != r)
            meta['verdicts_compared'] += len(pool)
            if bad:
                s = st[k]
                s['mismatched_queries'] += 1
                s['mismatched_verdicts'] += bad
                s['min_gap'] = gap if s['min_gap'] is None else min(s['min_gap'], gap)

    def invariant():
        full, r4 = nodes['full'], nodes['rb4']
        lo = full.tip - MAX_AGE
        want = {}
        for d, lst in full.idx.items():
            kept = [e for e in lst if e >= lo]
            if kept:
                want[d] = kept
        meta['invariant_checks'] += 1
        if want != r4.idx:
            meta['invariant_failures'] += 1

    for step in range(meta['steps']):
        if nodes['full'].tip > 2400 and rng.random() < 0.04:
            dep = rng.choice(depths)
            meta['reorgs'] += 1
            meta['max_reorg_depth'] = max(meta['max_reorg_depth'], dep)
            for _ in range(dep):
                for n in nodes.values():
                    n.disconnect()
            query()
            invariant()
            for _ in range(dep + rng.randint(0, 2)):
                connect()
                query()
            invariant()
        else:
            connect()
            query()
            if step % 50 == 0:
                invariant()
    return st, meta


def ln1_refresh():
    x_off, x_on = 10000, 14000
    o = x_off - 500
    att = range(x_off, x_on)

    def owner_entries(P):
        if P is None:
            return [o]
        out, e = [], o
        while e < x_on:
            out.append(e)
            e += P
        return out

    sched = {}
    for label, P in (('none', None), ('1872', 1872), ('1873', 1873), ('1874', 1874), ('2016', 2016)):
        ents = owner_entries(P)
        acc = sum(1 for a in att if rb3([a], a + MIN_AGE, x_on))
        unc = sum(1 for a in att if rb3([a], a + MIN_AGE, x_on) and not rb3(ents, a + MIN_AGE, x_on))
        sched[label] = {'owner_entries': len(ents), 'attacker_openings_accepted': acc,
                        'uncontested_attacker_openings': unc}
    ok = [P for P in range(1800, 1950)
          if all(rb3([0, P], h) for h in range(MIN_AGE, P + MAX_AGE + 1))]
    max_p = max(ok) if ok else None
    contiguous_below = bool(ok) and ok == list(range(1800, max_p + 1))
    blocks_per_year = 52560
    per_year = (blocks_per_year - 1) // MAX_REFRESH + 1
    entry_wu = 4 * (8 + 1 + 34)
    return {'fixture': {'offchain_exposure': x_off, 'onchain_exposure': x_on, 'owner_first_entry': o,
                        'attacker_commitments': len(att)},
            'schedules': sched, 'max_contiguous_refresh_period': max_p,
            'all_periods_1800_to_max_contiguous': contiguous_below,
            'refresh_entries_per_year': per_year, 'entry_wu_op_return_output': entry_wu,
            'refresh_wu_per_digest_year': per_year * entry_wu}


def undo_scenario():
    entry_wu = 4 * (8 + 1 + 34)
    tx_overhead_wu = 4 * (4 + 1 + 41 + 3 + 4) + (2 + 1 + 1 + 64)
    block_fixed_wu = 4 * (80 + 3)
    n_block = (4000000 - block_fixed_wu - tx_overhead_wu) // entry_wu
    per_block = n_block * 36
    return {'encoding': 'Turn 947 OP_RETURN scenario, 32 B digest + 4 B height per journaled entry',
            'max_entries_expiring_per_block': n_block, 'undo_bytes_per_block_worst_case': per_block,
            'undo_bytes_288_blocks_worst_case': per_block * 288}


def main():
    out, fails = {}, []
    v, f = pr1_vectors()
    out['pr1_vectors'] = v
    fails += f
    b = rb4_boundaries()
    out['rb4_boundaries'] = b
    if not all(b.values()):
        fails.append('rb4 boundaries')
    st, meta = reorg_sim()
    out['reorg_sim'] = {'meta': meta, 'nodes': st}
    if st['rb4']['mismatched_queries'] or meta['invariant_failures']:
        fails.append('rb4 diverged from archival node')
    if st['prune_2016']['mismatched_queries'] == 0:
        fails.append('sim did not reproduce PR-1')
    for k, R in (('prune_2016', 0), ('margin_6', 6), ('margin_144', 144)):
        g = st[k]['min_gap']
        if g is not None and g < R + 2:
            fails.append(k + ' split below depth R+2')
    ln = ln1_refresh()
    out['ln1_w1_refresh'] = ln
    exp = {'none': 2627, '1872': 0, '1873': 0, '1874': 2, '2016': 286}
    for k, val in exp.items():
        if ln['schedules'][k]['uncontested_attacker_openings'] != val:
            fails.append('ln1 schedule ' + k)
        if ln['schedules'][k]['attacker_openings_accepted'] != 4000:
            fails.append('ln1 attacker count ' + k)
    if ln['max_contiguous_refresh_period'] != MAX_REFRESH or not ln['all_periods_1800_to_max_contiguous']:
        fails.append('refresh bound')
    out['undo_scenario'] = undo_scenario()
    out['open_items'] = {
        'LN-1b': 'with W-1 owner and attacker can both be eligible; precedence rule deferred to R4',
        'S-1': 'spec text: RB-3 guarantee is scoped to first on-chain exposure'}
    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
