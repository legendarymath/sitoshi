#!/usr/bin/env python3
'''Red-Team (Agent 04) independent audit of SIT-BIP-0412 R2 opening rule RB-3.

Written from the RB-3 rule text only (no import of the Architect draft):
  an opening is valid at height h if ANY index entry for its digest has
  144 <= h - e <= 2016 and e < x, where x is the first on-chain x-only
  exposure height of the key (None = never exposed on chain).

Checks:
  A. sorted+bisect implementation == naive RB-3 (20,000 random cases)
  B. RB-3 is monotone under copied entries and ignores post-exposure entries
  C. two tempting index compactions are wrong (newest-only, earliest-only)
  D. PR-1: pruning entries at exactly age 2016 splits pruned and unpruned
     nodes after a reorg of depth >= 2; a retention margin (or undo data) fixes it
  E. LN-1: RB-3 only sees on-chain exposure; keys exposed off-chain (e.g. BOLT 7
     channel_announcement bitcoin_key_1/2 of an unclosed P2WSH channel) let a
     quantum attacker commit before the on-chain exposure height
  F. index growth bound under a one-OP_RETURN-output-per-entry encoding (scenario)
'''
import bisect
import json
import random
import sys

WMIN, WMAX = 144, 2016


def rb3_naive(entries, x, h):
    for e in entries:
        if WMIN <= h - e <= WMAX and (x is None or e < x):
            return True
    return False


def rb3_bisect(sorted_entries, x, h):
    lo = h - WMAX
    hi = h - WMIN
    if x is not None:
        hi = min(hi, x - 1)
    if hi < lo:
        return False
    i = bisect.bisect_left(sorted_entries, lo)
    return i < len(sorted_entries) and sorted_entries[i] <= hi


def newest_only(entries, x, h):
    return bool(entries) and rb3_naive([max(entries)], x, h)


def earliest_only(entries, x, h):
    return bool(entries) and rb3_naive([min(entries)], x, h)


def main():
    failures = []
    out = {}

    # A/B/C random differential
    rng = random.Random(0x0412A4)
    trials = 20000
    bis_mis = mono_viol = post_flip = accepted = 0
    newest = {'false_reject': 0, 'false_accept': 0}
    earliest = {'false_reject': 0, 'false_accept': 0}
    for _ in range(trials):
        base = rng.randint(5000, 9000)
        entries = [base - rng.randint(0, 3000) for _ in range(rng.randint(0, 12))]
        x = None if rng.random() < 0.3 else base - rng.randint(-300, 3000)
        h = base + rng.randint(0, 2500)
        ref = rb3_naive(entries, x, h)
        accepted += int(ref)
        if rb3_bisect(sorted(entries), x, h) != ref:
            bis_mis += 1
        for fn, d in ((newest_only, newest), (earliest_only, earliest)):
            if fn(entries, x, h) != ref:
                d['false_reject' if ref else 'false_accept'] += 1
        copies = entries + [rng.randint(base - 4000, h) for _ in range(rng.randint(1, 20))]
        if ref and not rb3_naive(copies, x, h):
            mono_viol += 1
        if x is not None:
            post = entries + [x + rng.randint(0, 3000) for _ in range(rng.randint(1, 20))]
            if rb3_naive(post, x, h) != ref:
                post_flip += 1
    out['differential'] = {
        'trials': trials, 'rb3_accepted': accepted,
        'bisect_mismatches': bis_mis, 'copy_monotonicity_violations': mono_viol,
        'post_exposure_entry_flips': post_flip,
        'newest_only': newest, 'earliest_only': earliest,
    }
    if bis_mis:
        failures.append('bisect implementation disagrees with naive RB-3')
    if mono_viol:
        failures.append('copies voided a valid opening')
    if post_flip:
        failures.append('post-exposure entry changed a verdict')

    h = 50000
    vn = (rb3_naive([h - 500, h - 10], None, h), newest_only([h - 500, h - 10], None, h))
    ve = (rb3_naive([h - 3000, h - 500], None, h), earliest_only([h - 3000, h - 500], None, h))
    out['named_compaction_vectors'] = {
        'newest_only_rb3_vs_compacted': list(vn),
        'earliest_only_rb3_vs_compacted': list(ve),
    }
    if vn != (True, False) or ve != (True, False):
        failures.append('named compaction vectors unexpected')

    # D. PR-1 prune + reorg
    T = 100000
    e = T - WMAX - 1
    margin = 6
    rows = []
    split_depths = []
    margin_mismatch = 0
    lost_ok = True
    for d in range(1, 7):
        h2 = T - d + 1
        full = rb3_naive([e], None, h2)
        pruned = rb3_naive([e] if T - e <= WMAX else [], None, h2)
        kept = rb3_naive([e] if T - e <= WMAX + margin else [], None, h2)
        if full != pruned:
            split_depths.append(d)
        if full != kept:
            margin_mismatch += 1
        lost = sum(1 for ee in range(T - WMAX - 10, T - WMAX)
                   if T - ee > WMAX and rb3_naive([ee], None, h2))
        if lost != d - 1:
            lost_ok = False
        rows.append({'reorg_depth': d, 'full_node': full, 'pruned_at_2016': pruned,
                     'pruned_at_2016_plus_6': kept, 'lost_entry_heights': lost})
    out['pr1_prune_reorg'] = {'tip': T, 'entry_height': e, 'rows': rows,
                              'split_depths': split_depths,
                              'margin_mismatches': margin_mismatch}
    if split_depths != [2, 3, 4, 5, 6] or margin_mismatch or not lost_ok:
        failures.append('PR-1 vector unexpected')

    # E. LN-1 off-chain exposure
    x_off, x_on = 10000, 14000
    att = range(x_off, x_on)
    acc_onchain = sum(1 for a in att if rb3_naive([a], x_on, a + WMIN))
    acc_true = sum(1 for a in att if rb3_naive([a], x_off, a + WMIN))
    o = x_off - 500
    uncontested = sum(1 for a in att if a + WMIN > o + WMAX)
    expect_unc = (x_on - 1) - (o + WMAX - WMIN + 1) + 1
    out['ln1_offchain_exposure'] = {
        'offchain_exposure_height': x_off, 'onchain_exposure_height': x_on,
        'attacker_commitments': len(att),
        'accepted_vs_onchain_index': acc_onchain,
        'accepted_vs_true_exposure': acc_true,
        'owner_precommit_height': o,
        'attacker_openings_after_owner_entry_expired': uncontested,
    }
    if acc_onchain != len(att) or acc_true != 0 or uncontested != expect_unc:
        failures.append('LN-1 vector unexpected')

    # F. index growth scenario (one OP_RETURN 32-byte digest output per entry)
    entry_out_bytes = 8 + 1 + 34
    entry_wu = 4 * entry_out_bytes
    tx_overhead_wu = 4 * (4 + 1 + 41 + 3 + 4) + (2 + 1 + 1 + 64)
    block_fixed_wu = 4 * (80 + 3)
    n_block = (4000000 - block_fixed_wu - tx_overhead_wu) // entry_wu
    tx_wu = n_block * entry_wu + tx_overhead_wu
    vbytes = (tx_wu + 3) // 4
    window_entries = n_block * WMAX
    out['index_growth_scenario'] = {
        'encoding': 'one OP_RETURN output per 32-byte digest, one P2TR key-path input, coinbase ignored',
        'entry_wu': entry_wu, 'tx_overhead_wu': tx_overhead_wu,
        'entries_per_block': n_block,
        'entries_per_2016_window': window_entries,
        'index_bytes_at_36B_per_record': window_entries * 36,
        'fee_sat_per_block_at_1_sat_vb': vbytes,
        'fee_btc_per_window_at_1_sat_vb': round(vbytes * WMAX / 1e8, 6),
        'max_distinct_heights_per_digest_retained': WMAX + margin + 1,
    }

    out['blockers'] = {
        'AU-1f': 'SIT-BIP-0401 R25.2 must state SHA256d(coins_hash || TaggedHash(tag, records))',
        'PR-1': 'SIT-BIP-0412 must restore pruned entries from undo data on disconnect, or retain them to age 2016+R',
        'LN-1': 'SIT-BIP-0412 security claim must be scoped to on-chain first exposure, with a wallet rule to pre-commit keys exposed off-chain',
    }
    out['failures'] = failures
    out['status'] = 'PASS' if not failures else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
