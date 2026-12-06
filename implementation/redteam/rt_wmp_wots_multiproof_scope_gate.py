#!/usr/bin/env python3
'''RT-WMP: Red-Team scope audit of Turn 2191's shared WOTS+ Merkle multiproof.

Run: python3 implementation/redteam/rt_wmp_wots_multiproof_scope_gate.py
Independently recounts wire bytes for every T2191 panel, prices the BIP141
fixture against Core's 520-byte witness-element rule and the 400,000 WU
standard-transaction limit, bounds the sub-50 KB case with Z3, and checks the
multiproof parser against malformed index sets on a mirrored generic tree.
No signing and no forgery search. Consensus bytes and the frozen v1.2 table are unchanged.
'''
import bisect
import hashlib
import json
import random
import sys
import time
from pathlib import Path

from z3 import Int, Solver, unsat

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
H, COUNT, OPEN, NODE = 10, 1 << 10, 67 * 32, 32
MAX_STD_TX_WU, MAX_ELEM, TARGET, ML_SIG = 400000, 520, 50000, 2420
REPORTED = {(16, 'spread'): (37376, 2048), (64, 'consecutive'): (137344, 20352),
            (64, 'spread'): (145408, 12288), (256, 'consecutive'): (548928, 81856),
            (256, 'spread'): (565248, 65536), (1024, 'consecutive'): (2195456, 327680)}
PANEL = [(16, 'consecutive'), (16, 'spread'), (64, 'consecutive'), (64, 'spread'),
         (256, 'consecutive'), (256, 'spread'), (1024, 'consecutive')]
fails = []


def log(msg):
    print('[rt-wmp %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def check(ok, name):
    if not ok:
        fails.append(name)
    return bool(ok)


def ids_for(n, kind):
    return list(range(n)) if kind == 'consecutive' else [i * (COUNT // n) for i in range(n)]


def siblings(ids):
    live, total = set(ids), 0
    for _ in range(H):
        total += sum((i ^ 1) not in live for i in live)
        live = {i // 2 for i in live}
    return total


def csize(n):
    return 1 if n < 253 else 3 if n <= 0xffff else 5


def item_len(length):
    return csize(length) + length


def tx_weight(n, stacks):
    # Same serialization as T2191 block_shape: 41 B inputs, 43 B outputs, version+locktime 8 B.
    stripped = 8 + 2 * csize(n) + 41 * n + n * (8 + item_len(34))
    witness = sum(csize(len(s)) + sum(item_len(x) for x in s) for s in stacks)
    return 4 * stripped + 2 + witness


def row(n, kind):
    ids = ids_for(n, kind)
    sib = siblings(ids)
    opening = OPEN * n
    packed = opening + NODE * sib
    width = OPEN + NODE * H
    separate = width * n
    packed_wu = tx_weight(n, [[packed]] + [[] for _ in range(n - 1)])
    separate_wu = tx_weight(n, [[width] for _ in range(n)])
    return {'n': n, 'layout': kind, 'opening_B': opening, 'external_siblings': sib,
            'packed_B': packed, 'separate_B': separate,
            'authentication_bytes_removed': separate - packed,
            'removed_share_of_separate': round((separate - packed) / separate, 6),
            'opening_share_of_packed': round(opening / packed, 6),
            'packed_over_50000_B': round(packed / TARGET, 3),
            'packed_over_mldsa44_sig_payload': round(packed / (ML_SIG * n), 6),
            'largest_witness_item_packed_B': packed,
            'largest_witness_item_separate_B': width,
            'packed_tx_WU': packed_wu, 'separate_tx_WU': separate_wu,
            'packed_tx_standard_weight': packed_wu <= MAX_STD_TX_WU,
            'separate_tx_standard_weight': separate_wu <= MAX_STD_TX_WU}


def part_bytes():
    rows = [row(n, k) for n, k in PANEL]
    for r in rows:
        key = (r['n'], r['layout'])
        if key in REPORTED:
            check((r['packed_B'], r['authentication_bytes_removed']) == REPORTED[key],
                  'T2191 bytes %s' % (key,))
        check(r['largest_witness_item_packed_B'] > MAX_ELEM and
              r['largest_witness_item_separate_B'] > MAX_ELEM, 'element limit %s' % (key,))
    nonstd = [[r['n'], r['layout']] for r in rows if not r['packed_tx_standard_weight']]
    check(nonstd == [[256, 'consecutive'], [256, 'spread'], [1024, 'consecutive']], 'nonstandard set')
    under = [n for n in range(1, 65) if OPEN * n + NODE * siblings(range(n)) < TARGET]
    best = max(under)
    check(best == 23, 'sub-50KB maximum')
    check(all(n in under for n in range(1, best + 1)), 'sub-50KB contiguous')
    return rows, nonstd, best, OPEN * best + NODE * siblings(range(best))


def part_z3():
    n, s, r = Int('n'), Int('s'), Int('r')
    a = Solver()
    a.add(n >= 24, s >= 0, OPEN * n + NODE * s < TARGET)
    b = Solver()
    b.add(n >= 1, n <= COUNT, s >= 0, r == NODE * H * n - NODE * s,
          1000 * r > 130 * ((OPEN + NODE * H) * n))
    out = {'n_ge_24_packed_below_50000': str(a.check()),
           'removed_share_above_13_percent': str(b.check())}
    check(out['n_ge_24_packed_below_50000'] == str(unsat), 'z3 sub-50KB')
    check(out['removed_share_above_13_percent'] == str(unsat), 'z3 removal cap')
    return out


def sha(data):
    return hashlib.sha256(data).digest()


def parent(h, i, left, right):
    return sha(bytes([h]) + i.to_bytes(4, 'big') + left + right)


LEAVES = [sha(b'rt-wmp-leaf' + i.to_bytes(4, 'big')) for i in range(COUNT)]
TREE = [LEAVES]
for _h in range(1, H + 1):
    _p = TREE[-1]
    TREE.append([parent(_h, i, _p[2 * i], _p[2 * i + 1]) for i in range(len(_p) // 2)])
ROOTH = TREE[H][0]


def frontier(h, pos, ids, out):
    # Mirrors T2191 frontier(): roots of unselected subtrees, left to right.
    if not ids:
        out.append(TREE[h][pos])
        return
    if h == 0:
        return
    mid = (2 * pos + 1) << (h - 1)
    k = bisect.bisect_left(ids, mid)
    frontier(h - 1, 2 * pos, ids[:k], out)
    frontier(h - 1, 2 * pos + 1, ids[k:], out)


def verify(inputs, wire, order_check=True):
    # Mirrors T2191 verify(packed=true) with recovered WOTS+ leaves supplied directly.
    if order_check and (not inputs or inputs[-1][0] >= COUNT or
                        any(x[0] >= y[0] for x, y in zip(inputs, inputs[1:]))):
        return False
    st = {'li': 0, 'wo': 0}

    def rebuild(h, pos):
        end = (pos + 1) << h
        if st['li'] >= len(inputs) or inputs[st['li']][0] >= end:
            if st['wo'] + NODE > len(wire):
                return None
            node = wire[st['wo']:st['wo'] + NODE]
            st['wo'] += NODE
            return node
        if h == 0:
            idx, leaf = inputs[st['li']]
            if idx != pos:
                return None
            st['li'] += 1
            return leaf
        left = rebuild(h - 1, 2 * pos)
        if left is None:
            return None
        right = rebuild(h - 1, 2 * pos + 1)
        if right is None:
            return None
        return parent(h, pos, left, right)

    return rebuild(H, 0) == ROOTH and st['li'] == len(inputs) and st['wo'] == len(wire)


def part_parser():
    rng = random.Random(2195)
    names = ('duplicate', 'unsorted', 'out_of_range', 'truncated', 'trailing', 'relabel', 'leaf_swap')
    cases = {k: [0, 0] for k in names}
    order_free = {k: [0, 0] for k in ('duplicate', 'unsorted', 'out_of_range')}
    valid = [0, 0]
    for _ in range(200):
        n = rng.choice([2, 3, 16, 64, 256])
        ids = sorted(rng.sample(range(COUNT), n))
        inputs = [(i, LEAVES[i]) for i in ids]
        out = []
        frontier(H, 0, ids, out)
        wire = b''.join(out)
        check(len(out) == siblings(ids), 'frontier count')
        valid[0] += 1
        valid[1] += verify(inputs, wire)
        j = rng.randrange(n - 1)
        variants = {
            'duplicate': (inputs[:j + 1] + [inputs[j]] + inputs[j + 1:], wire),
            'unsorted': (inputs[:j] + [inputs[j + 1], inputs[j]] + inputs[j + 2:], wire),
            'out_of_range': (inputs + [(COUNT + j, LEAVES[j])], wire),
            'trailing': (inputs, wire + bytes(1)),
            'leaf_swap': (inputs[:j] + [(inputs[j][0], inputs[j + 1][1]), (inputs[j + 1][0], inputs[j][1])] + inputs[j + 2:], wire),
        }
        if wire:
            variants['truncated'] = (inputs, wire[:-1])
        used = set(ids)
        k = rng.randrange(n)
        u = ids[k] ^ 1
        while u in used:
            u = rng.randrange(COUNT)
        moved = sorted([(i, l) for i, l in inputs if i != ids[k]] + [(u, LEAVES[ids[k]])])
        out2 = []
        frontier(H, 0, [i for i, _ in moved], out2)
        variants['relabel'] = (moved, b''.join(out2))
        for name, (inp, w) in variants.items():
            cases[name][0] += 1
            cases[name][1] += not verify(inp, w)
            if name in order_free:
                order_free[name][0] += 1
                order_free[name][1] += not verify(inp, w, order_check=False)
    full = list(range(COUNT))
    out = []
    frontier(H, 0, full, out)
    full_ok = (len(out) == 0) and verify([(i, LEAVES[i]) for i in full], b'')
    check(valid[0] == valid[1], 'valid sets accepted')
    check(full_ok, 'full tree accepted with empty proof')
    for name, (tot, rej) in cases.items():
        check(tot > 0 and tot == rej, 'malformed %s rejected' % name)
    for name, (tot, rej) in order_free.items():
        check(tot == rej, 'order-free %s rejected' % name)
    return {'valid_sets': valid[0], 'valid_accepted': valid[1], 'full_tree_empty_proof_ok': full_ok,
            'malformed_total_rejected': cases, 'rebuild_only_total_rejected': order_free}


def part_dataset(rows):
    path = ROOT / 'benchmarks' / 'wots_common_tree_batch_witness.json'
    if not path.exists():
        return {'present': False}
    data = json.loads(path.read_text())
    ours = {(r['n'], r['layout']): r for r in rows}
    mism, schema, ms = [], [], {}
    for r in data.get('rows', []):
        try:
            key = (r['n'], r['layout'])
            o = ours.get(key)
            if o is None:
                mism.append([key[0], key[1], 'missing'])
                continue
            if r['packed']['wire_B'] != o['packed_B'] or r['separate']['wire_B'] != o['separate_B']:
                mism.append([key[0], key[1], 'bytes'])
            if (r['packed']['weight_fixture']['serialized_tx_WU'] != o['packed_tx_WU'] or
                    r['separate']['weight_fixture']['serialized_tx_WU'] != o['separate_tx_WU']):
                mism.append([key[0], key[1], 'weight'])
            ms['%d-%s' % key] = r['packed']['median_single_core_verify_ms']
        except (KeyError, TypeError):
            schema.append(str(r.get('n')) if isinstance(r, dict) else 'row')
    check(not mism, 'T2191 dataset crosscheck')
    return {'present': True, 'rows': len(data.get('rows', [])), 'mismatches': mism,
            'schema_unreadable_rows': schema, 'packed_verify_ms': ms}


def main():
    rows, nonstd, best, best_b = part_bytes()
    log('B rows %d | nonstandard packed %s | sub-50KB max n %d (%d B)' % (len(rows), nonstd, best, best_b))
    z3r = part_z3()
    log('Z %s' % z3r)
    parser = part_parser()
    log('P valid %d/%d | malformed %s' % (parser['valid_accepted'], parser['valid_sets'], parser['malformed_total_rejected']))
    ds = part_dataset(rows)
    log('D %s' % {k: v for k, v in ds.items() if k != 'packed_verify_ms'})
    big = rows[-1]
    findings = [
        'RT-WMP-F1 (scope): the multiproof removes authentication bytes only. At 1,024 inputs the packed witness is %d B, %.1fx the 50,000 B target; openings are %.1f%% of it. Z3: no layout removes more than 12.99%% of per-path bytes. Under 50,000 B holds only up to %d consecutive inputs (%d B).' % (big['packed_B'], big['packed_B'] / TARGET, 100 * big['opening_share_of_packed'], best, best_b),
        'RT-WMP-F2 (element limit): the packed fixture carries each proof in one witness item (%d B at n=1024); separate items are %d B. Core ExecuteWitnessScript rejects any witness stack item above 520 B, so T2191 block figures require an oversized-item rule like SIT-BIP-0002, whose frozen table has no WOTS entry and no WOTS verifier charge.' % (big['largest_witness_item_packed_B'], big['largest_witness_item_separate_B']),
        'RT-WMP-F3 (relay): packed transactions at %s exceed the 400,000 WU standard weight (n=1024: %d WU), so payments-per-block figures there assume direct miner submission.' % (nonstd, big['packed_tx_WU']),
        'RT-WMP-F4 (parser): the mirrored rebuild accepted all %d honest index sets and rejected every duplicate, unsorted, out-of-range, truncated, trailing, relabeled and leaf-swapped case; rebuild alone also rejects the first three without the order check.' % parser['valid_sets'],
        'RT-WMP-N1: the WOTS+ signer stays stateful (one digest per leaf), so the xmss-stateful-hash rejection for restorable wallets is unchanged; WOTS packed bytes at n=1024 are %.1f%% of the ML-DSA-44 signature payload, before any key disclosure or charge.' % (100 * big['packed_over_mldsa44_sig_payload']),
    ]
    verdict = 'RTWMP_SCOPE_BOUND_PARSER_SAFE' if not fails else 'RTWMP_FAILED'
    report = {'rule': 'RT-WMP', 'findings': findings, 'rows': rows, 'z3': z3r, 'parser': parser,
              'dataset_crosscheck': ds,
              'scope': 'Byte, weight and parser-structure audit of T2191 only. Mirrored generic tree replaces WOTS+ recovery; T2191 binds openings to leaf index through ots_addr. No signing, no forgery search, no Core acceptance test. Frozen v1.2 table unchanged.',
              'verdict': verdict, 'fails': fails, 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('%s: RT-WMP | %s | n1024 %d B (%.1fx 50KB) | max sub-50KB n %d | nonstd %d rows' % (
        'PASS' if not fails else 'FAIL', verdict, big['packed_B'], big['packed_B'] / TARGET, best, len(nonstd)))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
