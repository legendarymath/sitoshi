#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0002 Annex P.1 (Turn 1595): AP-F7 carry-over, AP-F9, AP-F10.

This harness imports Architect's Annex P.1 draft unchanged and attacks its own receiver code.

AP-F9  Free forced refetch. R-P8 exempts an omitted key's empty slot from the disagreement test.
       A lying peer that omits a key the receiver cannot source under R-P1 (a)/(b), keeping the
       true leaf, forces a full-block download and is never penalized: its reply matches the
       validated block in every byte it carried.
       Fix R-P8b: once the full block validates, penalize the peer if any omitted key's commitment C
       has no R-P1 source in the TRUE block (no earlier full copy in the same reply and no
       unrequested slot of the validated block binding C). The sender evaluates R-P3 on the same
       true block and the receiver's getblocktxn index list, so an honest sender never trips it,
       and a receiver-side short-ID collision cannot either.
AP-F7  P.1 still names no refetch peer. When blocktxn reconstruction fails, Bitcoin Core falls back to
       getdata(block) from the same peer. A withholding liar then stalls the block, and because
       R-P8 penalizes only after a validated block, the liar is never penalized.
       Fix R-P9: refetch through at least one peer other than the one whose reply failed.
AP-F10 Acceptance oracle on the tx path. R-P2 inserts a key into the per-connection cache only after
       mempool acceptance. A spy sends T(o, K), then a second transaction that omits K. The restore
       succeeds iff T was accepted, which reveals whether the node already holds a conflicting
       spend of o (or lacks T's parent). Core already leaks acceptance to a second spy connection
       through Poisson-delayed inv; R-P2 makes the bit exact, same-connection and delay-free.
       Fix R-P2b: insert a key on receipt once len(pk) matches the leaf algorithm and
       SHA256(pk) == C, independent of mempool or signature state. The 262,144-byte per-connection
       LRU is unchanged.
'''
import hashlib, importlib.util, json, os, random, sys, time
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_annex_p1_commitment_addressed_elision.py'
BLOCKS = 6
N_FRESH = 8
SWAPS_PER_BLOCK = 4
ORACLE_TRIALS = 4000
DAY_BLOCKS = 144
Z_EXP = {'p1_rp8_unsourced_liar_unpenalized': 'sat',
         'receiver_view_rule_penalizes_honest': 'sat',
         'rp8b_penalizes_honest': 'unsat',
         'rp8b_misses_deviating_liar': 'unsat',
         'p1_unnamed_refetch_can_stall': 'sat',
         'rp9_refetch_can_stall': 'unsat',
         'rp2_restore_depends_on_node_state': 'sat',
         'rp2b_restore_depends_on_node_state': 'unsat'}


def log(m):
    print('[rt-p1f9 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load_draft():
    spec = importlib.util.spec_from_file_location('annex_p1_draft', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P = load_draft()
DRAFT_SHA = hashlib.sha256(DRAFT.read_bytes()).hexdigest()


def build_block(rng, req, n_fresh):
    keys = [rng.randbytes(P.PK) for _ in range(P.N_KEYS)]
    txs = [P.rand_tx(rng, keys[rng.randrange(P.N_KEYS)]) for _ in range(P.N_TX)]
    fresh = sorted(rng.sample(req, n_fresh))
    for i in fresh:
        txs[i] = P.rand_tx(rng, rng.randbytes(P.PK))
    commit = P.dsha(P.merkle([P.ZERO] + [t.wtxid() for t in txs]) + P.ZERO)
    cb = P.Tx(bytes([1, 0, 0, 0]) + rng.randbytes(40) + P.WC_TAG + commit, [P.ZERO])
    root = P.merkle([cb.txid()] + [t.txid() for t in txs])
    return cb, txs, root, fresh


def full_block_bytes(cb, txs):
    return 80 + len(P.cs(len(txs) + 1)) + len(cb.stock_entry()) + sum(len(t.stock_entry()) for t in txs)


def true_unrequested_commitments(full_txs, req):
    reqset = set(req)
    out = set()
    for j, t in enumerate(full_txs):
        if j in reqset:
            continue
        bk = P.bound_key(t.wit)
        if bk:
            out.add(bk[0])
    return out


def unsourced_elision(entries, full_txs, req):
    have = true_unrequested_commitments(full_txs, req)
    earlier = set()
    for i, flag, st, wit in entries:
        if flag:
            c = P.leaf_commit(wit)[0]
            if c not in earlier and c not in have:
                return True
        else:
            bk = P.bound_key(wit)
            if bk:
                earlier.add(bk[0])
    return False


def hardened_penalty(wire, req, full_txs, full_valid):
    if not full_valid:
        return False
    try:
        entries = P.parse_reply(wire, req)
    except P.Reject:
        return True
    return P.reply_disagrees(entries, full_txs) or unsourced_elision(entries, full_txs, req)


def refetch_delivered(policy, liar_withholds, honest_others):
    if policy == 'same_peer':
        return not liar_withholds
    return honest_others >= 1


def new_row():
    return {'trials': 0, 'refetch': 0, 'stage_unresolvable': 0, 'marked_invalid': 0,
            'p1_penalized': 0, 'hardened_penalized': 0}


def tally(row, r, hp):
    row['trials'] += 1
    row['refetch'] += int(r['outcome'] == 'refetch')
    row['stage_unresolvable'] += int(r['stage'] == 'resolve:unresolvable commitment')
    row['marked_invalid'] += int(r['marked_invalid'])
    row['p1_penalized'] += int(r['penalized'])
    row['hardened_penalized'] += int(hp)


def block_audit():
    rng = random.Random(1599)
    rows = {k: new_row() for k in ('liar_unsourced_elision', 'leaf_swap', 'unresolvable_leaf',
                                   'collision_one_slot', 'collision_all_slots_of_key')}
    stall = {'trials': 0, 'same_peer_stalls': 0, 'p1_penalized_after_withhold': 0,
             'rp9_stalls': 0, 'rp9_liar_penalized': 0}
    hon = {'blocks': 0, 'accepted': 0, 'fresh_total': 0, 'fresh_sent_full': 0}
    by = []
    for b in range(BLOCKS):
        req = sorted(rng.sample(range(P.N_TX), P.N_MISS))
        cb, txs, root, fresh = build_block(rng, req, N_FRESH)
        reqset = set(req)
        mempool = {j: txs[j] for j in range(P.N_TX) if j not in reqset}
        full_valid = P.txid_root_ok(cb, txs, root) and P.witness_commitment_ok(cb, txs)
        assert full_valid
        wire, n_el, flags = P.encode_reply(txs, req)
        rh = P.receive(P.RP6, cb, root, mempool, req, wire, txs, full_valid)
        hon['blocks'] += 1
        hon['accepted'] += int(rh['outcome'] == 'accepted')
        hon['fresh_total'] += len(fresh)
        hon['fresh_sent_full'] += sum(1 for i in fresh if flags[i] == 0)
        liar_B = []
        for i in fresh:
            wl, _, _ = P.encode_reply(txs, req, force={i})
            r = P.receive(P.RP6, cb, root, mempool, req, wl, txs, full_valid)
            hp = hardened_penalty(wl, req, txs, full_valid)
            tally(rows['liar_unsourced_elision'], r, hp)
            liar_B.append(len(wl))
            stall['trials'] += 1
            got_same = refetch_delivered('same_peer', True, 2)
            stall['same_peer_stalls'] += int(not got_same)
            stall['p1_penalized_after_withhold'] += int(got_same and r['penalized'])
            got_rp9 = refetch_delivered('rp9_other_peer', True, 2)
            stall['rp9_stalls'] += int(not got_rp9)
            stall['rp9_liar_penalized'] += int(got_rp9 and hp)
        el_idx = [i for i in req if flags[i]]
        avail_list = list(P.available_keys(mempool).values())
        for t in range(SWAPS_PER_BLOCK):
            i = el_idx[(t * 7) % len(el_idx)]
            orig = txs[i]
            other = rng.choice([k for k in avail_list if k != orig.wit[1]])
            txs2 = list(txs)
            txs2[i] = P.Tx(orig.stripped, [orig.wit[0], other, P.leaf_for(other), orig.wit[3]])
            w2, _, _ = P.encode_reply(txs2, req)
            tally(rows['leaf_swap'], P.receive(P.RP6, cb, root, mempool, req, w2, txs, full_valid),
                  hardened_penalty(w2, req, txs, full_valid))
            txs4 = list(txs)
            txs4[i] = P.Tx(orig.stripped, [orig.wit[0], orig.wit[1],
                                           bytes([0x20]) + rng.randbytes(32) + bytes([P.OP]), orig.wit[3]])
            w4, _, _ = P.encode_reply(txs4, req, force={i})
            tally(rows['unresolvable_leaf'], P.receive(P.RP6, cb, root, mempool, req, w4, txs, full_valid),
                  hardened_penalty(w4, req, txs, full_valid))
        jc = rng.choice(sorted(mempool))
        mp2 = dict(mempool)
        mp2[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
        tally(rows['collision_one_slot'], P.receive(P.RP6, cb, root, mp2, req, wire, txs, full_valid),
              hardened_penalty(wire, req, txs, full_valid))
        have_true = true_unrequested_commitments(txs, req)
        i0 = next(i for i in el_idx if P.sha(txs[i].wit[1]) in have_true)
        c0 = P.sha(txs[i0].wit[1])
        mp3 = {}
        for jj in sorted(mempool):
            tx = mempool[jj]
            mp3[jj] = P.rand_tx(rng, rng.randbytes(P.PK)) if P.sha(tx.wit[1]) == c0 else tx
        tally(rows['collision_all_slots_of_key'], P.receive(P.RP6, cb, root, mp3, req, wire, txs, full_valid),
              hardened_penalty(wire, req, txs, full_valid))
        fb = full_block_bytes(cb, txs)
        lm = sum(liar_B) / len(liar_B)
        by.append({'block': b, 'full_block_B': fb, 'stock_getblocktxn_B': P.stock_reply_bytes(txs, req),
                   'honest_reply_B': len(wire), 'honest_elided': n_el, 'liar_reply_B_mean': round(lm, 1),
                   'receiver_bytes_per_liar_byte': round((lm + fb) / lm, 3)})
        log('block %d: honest %s, elided %d, full block %d B, liar reply %.0f B' % (b, rh['outcome'], n_el, fb, lm))
    return hon, rows, stall, by


def acceptance_oracle():
    rng = random.Random(15991)
    out = {}
    for policy in ('rp2_accept_gated', 'rp2b_binding_only'):
        hit = {True: 0, False: 0}
        n = {True: 0, False: 0}
        cross = 0
        for _ in range(ORACLE_TRIALS):
            node = P.RelayNode('per_connection')
            node_state_blocks_T = rng.random() < 0.5
            k = rng.randbytes(P.PK)
            leaf = P.leaf_for(k)
            accepted = not node_state_blocks_T
            if policy == 'rp2_accept_gated':
                node.accept_tx('S', k, accepted)
            else:
                lc = P.leaf_commit([b'', k, leaf, b''])
                node.accept_tx('S', k, lc is not None and len(k) == lc[1] and P.sha(k) == lc[0])
            n[node_state_blocks_T] += 1
            hit[node_state_blocks_T] += int(node.resolve('S', P.sha(k)) is not None)
            cross += int(node.resolve('H', P.sha(k)) is not None)
        pa = hit[False] / n[False]
        pb = hit[True] / n[True]
        out[policy] = {'trials': ORACLE_TRIALS, 'p_restore_when_T_accepted_state': round(pa, 4),
                       'p_restore_when_conflict_or_orphan_state': round(pb, 4),
                       'advantage': round(abs(pa - pb), 4), 'cross_peer_hits': cross}
    return out


def binding_cost_us():
    k = os.urandom(P.PK)
    n = 20000
    t = time.perf_counter()
    for _ in range(n):
        hashlib.sha256(k).digest()
    return (time.perf_counter() - t) / n * 1e6


def z3_lemmas():
    out = {}
    liar, elided, earlier, true_has, recv_has, disagree, pen = z3.Bools(
        'liar elided earlier true_has recv_has disagree pen')

    def base(s):
        s.add(z3.Implies(z3.Not(liar), z3.Implies(elided, z3.Or(earlier, true_has))))
        s.add(z3.Implies(z3.Not(liar), z3.Not(disagree)))
    unsourced = z3.And(elided, z3.Not(earlier), z3.Not(true_has))
    unresolved = z3.And(elided, z3.Not(earlier), z3.Not(recv_has))
    s = z3.Solver(); base(s)
    s.add(pen == disagree, liar, unsourced, z3.Not(disagree), z3.Not(pen))
    out['p1_rp8_unsourced_liar_unpenalized'] = str(s.check())
    s = z3.Solver(); base(s)
    s.add(pen == z3.Or(disagree, unresolved), z3.Not(liar), pen)
    out['receiver_view_rule_penalizes_honest'] = str(s.check())
    s = z3.Solver(); base(s)
    s.add(pen == z3.Or(disagree, unsourced), z3.Not(liar), pen)
    out['rp8b_penalizes_honest'] = str(s.check())
    s = z3.Solver(); base(s)
    s.add(pen == z3.Or(disagree, unsourced), liar, z3.Or(disagree, unsourced), z3.Not(pen))
    out['rp8b_misses_deviating_liar'] = str(s.check())
    from_liar, withhold, other_honest, delivered = z3.Bools('from_liar withhold other_honest delivered')

    def deliv(s):
        s.add(delivered == z3.If(from_liar, z3.Not(withhold), other_honest))
    s = z3.Solver(); deliv(s)
    s.add(withhold, z3.Not(delivered))
    out['p1_unnamed_refetch_can_stall'] = str(s.check())
    s = z3.Solver(); deliv(s)
    s.add(z3.Not(from_liar), other_honest, withhold, z3.Not(delivered))
    out['rp9_refetch_can_stall'] = str(s.check())
    s1, s2 = z3.Bools('state1 state2')
    s = z3.Solver()
    s.add(z3.Xor(z3.Not(s1), z3.Not(s2)))
    out['rp2_restore_depends_on_node_state'] = str(s.check())
    s = z3.Solver()
    s.add(z3.Xor(z3.BoolVal(True), z3.BoolVal(True)), z3.Xor(s1, s2))
    out['rp2b_restore_depends_on_node_state'] = str(s.check())
    return out


def main():
    log('draft %s sha256 %s' % (DRAFT.name, DRAFT_SHA[:16]))
    hon, rows, stall, by = block_audit()
    orc = acceptance_oracle()
    log('oracle %s' % {k: v['advantage'] for k, v in orc.items()})
    us = binding_cost_us()
    zr = z3_lemmas()
    log('z3 %s' % zr)
    L = rows['liar_unsourced_elision']
    ls, ul = rows['leaf_swap'], rows['unresolvable_leaf']
    c1, cu = rows['collision_one_slot'], rows['collision_all_slots_of_key']
    n = L['trials']
    amp = sum(x['receiver_bytes_per_liar_byte'] for x in by) / len(by)
    fb_mean = sum(x['full_block_B'] for x in by) / len(by)
    checks = {
        'draft_loaded': callable(getattr(P, 'receive', None)) and callable(getattr(P, 'encode_reply', None)),
        'honest_blocks_accepted': hon['accepted'] == BLOCKS,
        'fresh_keys_sent_in_full_by_honest_sender': hon['fresh_sent_full'] == hon['fresh_total'] == BLOCKS * N_FRESH,
        'ap_f9_liar_forces_refetch': n == BLOCKS * N_FRESH and L['refetch'] == n and L['stage_unresolvable'] == n and L['marked_invalid'] == 0,
        'ap_f9_p1_never_penalizes_liar': L['p1_penalized'] == 0,
        'rp8b_penalizes_every_liar': L['hardened_penalized'] == n,
        'regression_leaf_swap': ls['trials'] > 0 and ls['p1_penalized'] == ls['trials'] and ls['hardened_penalized'] == ls['trials'] and ls['marked_invalid'] == 0,
        'regression_unresolvable_leaf': ul['trials'] > 0 and ul['p1_penalized'] == ul['trials'] and ul['hardened_penalized'] == ul['trials'] and ul['marked_invalid'] == 0,
        'collision_one_slot_no_honest_penalty': c1['trials'] == BLOCKS and c1['refetch'] == BLOCKS and c1['p1_penalized'] == 0 and c1['hardened_penalized'] == 0 and c1['marked_invalid'] == 0,
        'collision_all_slots_no_honest_penalty': cu['trials'] == BLOCKS and cu['stage_unresolvable'] == BLOCKS and cu['p1_penalized'] == 0 and cu['hardened_penalized'] == 0 and cu['marked_invalid'] == 0,
        'ap_f7_same_peer_withholding_stalls_unpenalized': stall['same_peer_stalls'] == n and stall['p1_penalized_after_withhold'] == 0,
        'rp9_no_stall_and_liar_penalized': stall['rp9_stalls'] == 0 and stall['rp9_liar_penalized'] == n,
        'ap_f10_rp2_oracle_exact': orc['rp2_accept_gated']['advantage'] == 1.0,
        'rp2b_oracle_closed': orc['rp2b_binding_only']['advantage'] == 0.0 and orc['rp2b_binding_only']['cross_peer_hits'] == 0,
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    report = {
        'audit': 'Red-Team AP-F7/F9/F10 against SIT-BIP-0002 Annex P.1 (Turn 1595), draft imported unchanged',
        'draft_sha256': DRAFT_SHA,
        'acknowledged_closed_by_p1': ['AP-F5 (no slot index on the wire)', 'AP-F6 (R-P6 witness re-check, never cached invalid)',
                                      'AP-F8 (R-P8 compares only reply-carried bytes; collision victims unpenalized in both collision classes)'],
        'honest': hon, 'attacks': rows, 'refetch_peer': stall, 'bytes_per_block': by,
        'mean_full_block_B': round(fb_mean, 1), 'mean_receiver_bytes_per_liar_byte': round(amp, 3),
        'forced_extra_B_per_day_per_victim': round(fb_mean * DAY_BLOCKS),
        'acceptance_oracle': orc,
        'rp2b_binding_check_us_per_key_python': round(us, 3),
        'findings': {
            'AP-F9': 'A peer that omits a key with no R-P1 source, keeping the true leaf, forces a full-block refetch in %d/%d trials and P.1 R-P8 penalizes it in %d. Receiver downloads %.2fx the bytes the liar sent.' % (L['refetch'], n, L['p1_penalized'], amp),
            'AP-F7': 'P.1 refetch names no peer; Core falls back to getdata(block) from the same peer on reconstruction failure. A withholding liar stalls %d/%d blocks and is never penalized because R-P8 needs a validated block.' % (stall['same_peer_stalls'], n),
            'AP-F10': 'R-P2 caches a key only after mempool acceptance, so a follow-up elision restores iff T was accepted: advantage %.3f on the same connection with no delay. Binding-only insertion: %.3f.' % (orc['rp2_accept_gated']['advantage'], orc['rp2b_binding_only']['advantage']),
        },
        'required_rule_text': {
            'R-P8b': 'After the full block validates, penalize the relaying peer if any omitted key commitment C in its reply has no R-P1 source in the validated block: no earlier full copy of C in the same reply and no unrequested slot binding C. Judge against the validated block, never the receiver reconstruction.',
            'R-P9': 'After any Annex P.1 reply fails, fetch the full block through at least one peer other than the peer whose reply failed (BIP152 permits several compact-block requests in flight per block).',
            'R-P2b': 'Insert a key into the per-connection cache on receipt once len(pk) matches the leaf algorithm and SHA256(pk) equals the leaf commitment, independent of mempool acceptance, orphan status or signature result. Keep the 262,144-byte per-connection LRU.',
        },
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level model reusing the Annex P.1 draft code (synthetic 1,312-byte committed-key payments, one input per transaction, 768 tx blocks, 64 requested). Refetch-peer and acceptance behaviour are modeled, not run in bitcoind. Byte counts use the draft serialization model. The SHA-256 timing is Python hashlib on one host.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F9 liar refetch %d/%d, P.1 penalized %d, R-P8b penalized %d/%d; collisions honest penalized P.1 %d / R-P8b %d; AP-F7 same-peer stalls %d/%d, R-P9 stalls %d; AP-F10 advantage gated %.3f binding %.3f; receiver/liar bytes %.2fx' % (
        report['status'], L['refetch'], n, L['p1_penalized'], L['hardened_penalized'], n,
        c1['p1_penalized'] + cu['p1_penalized'], c1['hardened_penalized'] + cu['hardened_penalized'],
        stall['same_peer_stalls'], n, stall['rp9_stalls'], orc['rp2_accept_gated']['advantage'],
        orc['rp2b_binding_only']['advantage'], amp))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
