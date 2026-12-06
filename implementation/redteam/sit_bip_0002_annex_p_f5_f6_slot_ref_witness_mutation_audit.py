#!/usr/bin/env python3
# Red-Team AP-F5/AP-F6 audit of block-slot PQ key references (Turn 1574) under Annex P.
# A blocktxn reply may omit a PQ key and point at another slot of the same block whose
# transaction the receiver already rebuilt from its mempool. The reply comes from a relay
# peer and carries no proof of work. Keys live only in the witness, so a swapped reference
# leaves every txid and the header Merkle root intact. This model asks whether a lying peer
# can make a receiver reject a valid block, and whether reference resolution can loop.
# Self-contained: double-SHA256 Merkle trees and a BIP141-style coinbase witness commitment
# over 768 synthetic payments with 1,312-byte keys drawn from 128 owners. No liboqs needed:
# signature validity is not the question; byte-level commitment binding is.
import hashlib, json, random, struct, sys, time
import z3

T0 = time.time()


def log(m):
    print('[rt-slotref %5.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def merkle(hs):
    lvl = list(hs)
    while len(lvl) > 1:
        if len(lvl) % 2:
            lvl.append(lvl[-1])
        lvl = [dsha(lvl[i] + lvl[i + 1]) for i in range(0, len(lvl), 2)]
    return lvl[0]


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def ser_wit(items):
    return cs(len(items)) + b''.join(cs(len(x)) + x for x in items)


PK, SIG, CTRL = 1312, 2420, 33
N_TX, N_KEYS, N_MISS = 768, 128, 64
BLOCKS, SWAPS_PER_BLOCK = 4, 25
REF_B = 3  # 1 tag byte + 2-byte slot index, replacing cs(1312) + key
CAP = 1000000
ZERO = bytes(32)
WC_TAG = bytes.fromhex('aa21a9ed')
POL_B = 'B_validate_then_cache_invalid'
POL_C = 'C_recheck_witness_then_refetch'


class Tx:
    def __init__(self, stripped, wit):
        self.stripped = stripped
        self.wit = wit

    def txid(self):
        return dsha(self.stripped)

    def wtxid(self):
        return dsha(self.stripped + ser_wit(self.wit))

    def size(self):
        return len(self.stripped) + len(ser_wit(self.wit))


class Reject(Exception):
    pass


def build_block(rng):
    keys = [rng.randbytes(PK) for _ in range(N_KEYS)]
    txs = []
    for _ in range(N_TX):
        k = keys[rng.randrange(N_KEYS)]
        txs.append(Tx(bytes([2, 0, 0, 0]) + rng.randbytes(146), [rng.randbytes(SIG), k, rng.randbytes(CTRL)]))
    reserved = ZERO
    commit = dsha(merkle([ZERO] + [t.wtxid() for t in txs]) + reserved)
    cb = Tx(bytes([1, 0, 0, 0]) + rng.randbytes(40) + WC_TAG + commit, [reserved])
    root = merkle([cb.txid()] + [t.txid() for t in txs])
    return cb, txs, root


def txid_root_ok(cb, txs, root):
    return merkle([cb.txid()] + [t.txid() for t in txs]) == root


def witness_commitment_ok(cb, txs):
    w = merkle([ZERO] + [t.wtxid() for t in txs])
    return cb.stripped.endswith(WC_TAG + dsha(w + cb.wit[0]))


def make_reply(txs, missing):
    first_slot = {}
    for j in range(N_TX):
        if j not in missing:
            first_slot.setdefault(txs[j].wit[1], j)
    reply = {}
    for i in sorted(missing):
        j = first_slot.get(txs[i].wit[1])
        reply[i] = ('ref', j) if j is not None else ('full', txs[i].wit[1])
    return reply


def reply_bytes(txs, reply):
    total = 0
    for i, e in reply.items():
        total += txs[i].size()
        if e[0] == 'ref':
            total -= len(cs(PK)) + PK - REF_B
    return total


def restore_r1(skeleton, reply, mempool, missing):
    # R-P7: a reference may target only a slot the receiver did NOT request (already rebuilt).
    out = []
    for i in range(N_TX):
        if i not in missing:
            out.append(mempool[i])
            continue
        kind, val = reply[i]
        if kind == 'full':
            key = val
        else:
            if not (0 <= val < N_TX) or val in missing:
                raise Reject('reference to requested or out-of-range slot')
            key = mempool[val].wit[1]
            if len(key) != PK:
                raise Reject('key length mismatch')
        st, sig, ctrl = skeleton[i]
        out.append(Tx(st, [sig, key, ctrl]))
    return out


def resolve_r0(i, reply, mempool, cap):
    # Naive rule R0: a reference may target any slot, including other requested slots.
    steps, cur = 0, i
    while steps < cap:
        steps += 1
        e = reply.get(cur)
        if e is None:
            return (mempool[cur].wit[1] if cur in mempool else None), steps
        if e[0] == 'full':
            return e[1], steps
        cur = e[1]
    return None, steps


def receive(policy, cb, root, skeleton, reply, mempool, missing, full_valid):
    msgs = [('getblocktxn', tuple(sorted(missing)))]
    r = {'msgs': msgs, 'txid_ok': None, 'wc_ok': None, 'blk': None, 'marked_invalid': False, 'full_valid': None}
    try:
        blk = restore_r1(skeleton, reply, mempool, missing)
    except Reject:
        msgs.append(('getdata_block',))
        r.update(outcome='refetch', full_valid=full_valid)
        return r
    r['blk'] = blk
    r['txid_ok'] = txid_root_ok(cb, blk, root)
    if not r['txid_ok']:
        msgs.append(('getdata_block',))
        r.update(outcome='refetch', full_valid=full_valid)
        return r
    r['wc_ok'] = witness_commitment_ok(cb, blk)
    if r['wc_ok']:
        r['outcome'] = 'accepted'
        return r
    if policy == POL_B:
        r.update(outcome='marked_invalid', marked_invalid=True)
        return r
    msgs.append(('getdata_block',))
    r.update(outcome='refetch', full_valid=full_valid)
    return r


def z3_lemma(policy):
    valid, tamper, wc_ok, full_ok, marked = z3.Bools('valid tamper wc_ok full_ok marked')
    s = z3.Solver()
    s.add(z3.Implies(tamper, z3.Not(wc_ok)))
    s.add(z3.Implies(z3.And(valid, z3.Not(tamper)), wc_ok))
    s.add(full_ok == valid)  # full block fetched without elision
    if policy == POL_B:
        s.add(marked == z3.Not(wc_ok))
    else:
        s.add(marked == z3.And(z3.Not(wc_ok), z3.Not(full_ok)))
    s.add(valid, marked)  # can a valid block end up marked invalid?
    return str(s.check())


def main():
    rng = random.Random(1576)
    honest = {'blocks': 0, 'accepted_B': 0, 'accepted_C': 0, 'restored_equal': 0, 'refs': [], 'saved_B': [], 'full_reply_B': []}
    f6 = {'trials': 0, 'txid_root_still_ok': 0, 'witness_commitment_fails': 0,
          'B_marks_valid_block_invalid': 0, 'C_marks_invalid': 0, 'C_full_block_valid_after_refetch': 0}
    msgs_equal = True
    f5 = None
    for b in range(BLOCKS):
        cb, txs, root = build_block(rng)
        missing = set(rng.sample(range(N_TX), N_MISS))
        mempool = {j: txs[j] for j in range(N_TX) if j not in missing}
        skeleton = {i: (txs[i].stripped, txs[i].wit[0], txs[i].wit[2]) for i in missing}
        full_valid = txid_root_ok(cb, txs, root) and witness_commitment_ok(cb, txs)
        reply = make_reply(txs, missing)
        refs = [i for i, e in reply.items() if e[0] == 'ref']
        full_b = sum(txs[i].size() for i in missing)
        honest['blocks'] += 1
        honest['refs'].append(len(refs))
        honest['full_reply_B'].append(full_b)
        honest['saved_B'].append(full_b - reply_bytes(txs, reply))
        rb = receive(POL_B, cb, root, skeleton, reply, mempool, missing, full_valid)
        rc = receive(POL_C, cb, root, skeleton, reply, mempool, missing, full_valid)
        honest['accepted_B'] += rb['outcome'] == 'accepted'
        honest['accepted_C'] += rc['outcome'] == 'accepted'
        if rc['blk'] is not None and all(rc['blk'][i].wit[1] == txs[i].wit[1] for i in range(N_TX)):
            honest['restored_equal'] += 1
        baseline_msgs = [('getblocktxn', tuple(sorted(missing)))]
        msgs_equal &= rc['msgs'] == baseline_msgs
        log('block %d: %d refs, saved %d of %d reply bytes' % (b, len(refs), honest['saved_B'][-1], full_b))
        for t in range(SWAPS_PER_BLOCK):
            i = refs[t % len(refs)]
            good = txs[i].wit[1]
            jbad = rng.choice([j for j in mempool if mempool[j].wit[1] != good])
            bad = dict(reply)
            bad[i] = ('ref', jbad)
            ab = receive(POL_B, cb, root, skeleton, bad, mempool, missing, full_valid)
            ac = receive(POL_C, cb, root, skeleton, bad, mempool, missing, full_valid)
            f6['trials'] += 1
            f6['txid_root_still_ok'] += bool(ac['txid_ok'])
            f6['witness_commitment_fails'] += ac['wc_ok'] is False
            f6['B_marks_valid_block_invalid'] += bool(ab['marked_invalid'] and full_valid)
            f6['C_marks_invalid'] += bool(ac['marked_invalid'])
            f6['C_full_block_valid_after_refetch'] += bool(ac['outcome'] == 'refetch' and ac['full_valid'])
            msgs_equal &= ac['msgs'][0] == baseline_msgs[0] and ac['msgs'][1:] == [('getdata_block',)]
        if f5 is None:
            m = sorted(missing)
            cyc = dict(reply)
            cyc[m[0]] = ('ref', m[1])
            cyc[m[1]] = ('ref', m[0])
            k, steps = resolve_r0(m[0], cyc, mempool, CAP)
            try:
                restore_r1(skeleton, cyc, mempool, missing)
                r1_cyc = 'accepted'
            except Reject:
                r1_cyc = 'rejected'
            chain = dict(reply)
            for t in range(len(m) - 1):
                chain[m[t]] = ('ref', m[t + 1])
            chain[m[-1]] = ('full', txs[m[-1]].wit[1])
            lookups = sum(resolve_r0(i, chain, mempool, CAP)[1] for i in m)
            try:
                restore_r1(skeleton, chain, mempool, missing)
                r1_chain = 'accepted'
            except Reject:
                r1_chain = 'rejected'
            f5 = {'cycle_r0_resolved': k is not None, 'cycle_r0_steps': steps, 'cycle_r1': r1_cyc,
                  'chain_r0_lookups_64_missing': lookups, 'chain_r1': r1_chain,
                  'chain_r0_lookups_formula': 'n(n+1)/2', 'chain_r0_lookups_at_768': 768 * 769 // 2}
            log('F5: cycle steps %d (cap %d), chain lookups %d' % (steps, CAP, lookups))
    z3r = {'policy_B_valid_marked_invalid': z3_lemma(POL_B), 'policy_C_valid_marked_invalid': z3_lemma(POL_C)}
    log('Z3 lemmas done')
    n = f6['trials']
    checks = {
        'honest_accepted_all': honest['accepted_B'] == BLOCKS and honest['accepted_C'] == BLOCKS,
        'honest_keys_restored_exactly': honest['restored_equal'] == BLOCKS,
        'f6_txid_root_unchanged': f6['txid_root_still_ok'] == n,
        'f6_witness_commitment_catches': f6['witness_commitment_fails'] == n,
        'f6_policy_B_rejects_valid': f6['B_marks_valid_block_invalid'] == n,
        'f6_policy_C_never_rejects': f6['C_marks_invalid'] == 0,
        'f6_policy_C_refetch_valid': f6['C_full_block_valid_after_refetch'] == n,
        'ap_f2_no_extra_receiver_messages': bool(msgs_equal),
        'f5_cycle_hits_cap': f5['cycle_r0_resolved'] is False and f5['cycle_r0_steps'] == CAP,
        'f5_r1_rejects_cycle_and_chain': f5['cycle_r1'] == 'rejected' and f5['chain_r1'] == 'rejected',
        'f5_chain_quadratic': f5['chain_r0_lookups_64_missing'] == 64 * 65 // 2,
        'z3_as_expected': z3r == {'policy_B_valid_marked_invalid': 'sat', 'policy_C_valid_marked_invalid': 'unsat'},
    }
    ok = all(checks.values())
    out = {
        'question': 'Can a lying blocktxn peer use block-slot key references to get a valid block rejected or hang key resolution?',
        'setup': {'payments_per_block': N_TX, 'owner_keys': N_KEYS, 'missing_per_block': N_MISS, 'key_B': PK,
                  'sig_B': SIG, 'blocks': BLOCKS, 'swaps': n, 'ref_B': REF_B, 'seed': 1576},
        'honest': honest,
        'AP_F6_witness_only_swap': f6,
        'AP_F5_reference_graph': f5,
        'AP_F2_block_path': 'receiver sends only the BIP-152 getblocktxn index list; a forced refetch adds getdata(block), which reveals nothing about its mempool beyond that list',
        'z3': z3r,
        'z3_version': z3.get_version_string(),
        'checks': checks,
        'required_fixes': {
            'R-P6': 'after restoring elided keys, recompute the BIP141 witness commitment; on mismatch treat the reply as a failed reconstruction: discard it, fetch the full block without elision, and never cache the block hash as invalid on the restored copy',
            'R-P7': 'a slot reference may target only a slot the receiver did not request (already rebuilt) and must yield a key of the committed algorithm length; any reference to a requested slot, an out-of-range slot or a wrong length rejects the whole reply and triggers full-block refetch (depth 1, no cycles)',
            'R-P8': 'penalize the relaying peer only after the refetched full block validates, which proves the reply was false'
        },
        'severity': 'AP-F6 blocks Annex P block-path elision until R-P6 is rule text; AP-F5 blocks until R-P7 is stated; AP-F2 does not apply on the block path; SIT-BIP-0002 consensus rows unaffected',
        'scope': 'byte-level relay model; synthetic payments; wtxid = dsha(stripped||witness) abstracts BIP144 serialization; Turn 1574 file not imported; Turn 1574 checked rebuilt bytes against sender-side originals, which a real receiver does not have',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: swaps %d, txid-intact %d, B rejects valid %d, C rejects %d, C refetch valid %d; cycle steps %d; saved/block %s' % (
        out['status'], n, f6['txid_root_still_ok'], f6['B_marks_valid_block_invalid'], f6['C_marks_invalid'],
        f6['C_full_block_valid_after_refetch'], f5['cycle_r0_steps'], honest['saved_B']))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
