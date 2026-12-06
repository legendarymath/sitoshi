#!/usr/bin/env python3
# Red-Team AP-F7/AP-F8 + AP-F1 audit of SIT-BIP-0002 Annex P (relay-only PQ key elision).
# Turn 1579 named three fixes for block-slot key references: R-P6 (re-check the BIP141 witness
# commitment after restoring keys), R-P7 (references only to unrequested slots, committed key
# length, depth 1) and R-P8 (penalize the relaying peer after a refetched full block validates).
# None is rule text yet. This file builds three receivers and attacks them:
#   P0  Annex P as drafted: a witness-commitment mismatch marks the block invalid.
#   P1  R-P6/R-P7/R-P8 applied literally, refetch from the announcing peer.
#   P2  hardened: syntactic reply violations penalized at once, R-P8a attribution (penalize only
#       when the validated block contradicts a byte the reply asserted; for a reference i->j that
#       means key(i) != key(j) in the full block), R-P9 (refetch through a peer other than the one
#       whose reply failed).
# AP-F7: under P1 a lying peer that also withholds the refetch stalls the block and is never proven.
# AP-F8: under P1 a BIP152 short-ID collision in the receiver's own mempool fails reconstruction,
#        the refetched block validates, and the honest relay is penalized.
# AP-F1 (Turn 1570): a dictionary of relayed-but-unconfirmed keys answers a spy's probe according
# to what this node saw. A dictionary of keys confirmed at depth 6..W depends only on the public chain.
# Self-contained: double-SHA256 Merkle trees, BIP141-style commitment, synthetic payments.
import bisect, hashlib, json, os, random, struct, sys, time
import z3

T0 = time.time()


def log(m):
    print('[rt-apf78 %5.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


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


ML, FN = 0xa4, 0xc4
KEY_LEN = {ML: 1312, FN: 897}
SIG_LEN = {ML: 2420, FN: 666}
N_TX, N_KEYS, N_MISS, BLOCKS, TRIALS = 384, 96, 48, 3, 16
ZERO = bytes(32)
WC_TAG = bytes.fromhex('aa21a9ed')
POLICIES = ['P0', 'P1', 'P2']
LIAR_KINDS = ['swap_same_alg', 'swap_other_alg', 'full_wrong', 'stripped', 'ref_requested', 'ref_oob']
PRIOR_AUDIT = 'implementation/redteam/sit_bip_0002_annex_p_f5_f6_slot_ref_witness_mutation_audit.py'


class Tx:
    __slots__ = ('stripped', 'wit', '_txid', '_wtxid')

    def __init__(self, stripped, wit):
        self.stripped = stripped
        self.wit = wit
        self._txid = None
        self._wtxid = None

    def txid(self):
        if self._txid is None:
            self._txid = dsha(self.stripped)
        return self._txid

    def wtxid(self):
        if self._wtxid is None:
            self._wtxid = dsha(self.stripped + ser_wit(self.wit))
        return self._wtxid

    def alg(self):
        return self.wit[2][0]


class Reject(Exception):
    pass


def build_block(rng, mutate=False):
    keys = []
    for k in range(N_KEYS):
        a = FN if k % 4 == 0 else ML
        keys.append((a, rng.randbytes(KEY_LEN[a])))
    txs = []
    for _ in range(N_TX):
        a, key = keys[rng.randrange(N_KEYS)]
        txs.append(Tx(bytes([2, 0, 0, 0]) + rng.randbytes(146),
                      [rng.randbytes(SIG_LEN[a]), key, bytes([a]) + rng.randbytes(32)]))
    commit = dsha(merkle([ZERO] + [t.wtxid() for t in txs]) + ZERO)
    cb = Tx(bytes([1, 0, 0, 0]) + rng.randbytes(40) + WC_TAG + commit, [ZERO])
    root = merkle([cb.txid()] + [t.txid() for t in txs])
    if mutate:
        idx = rng.randrange(N_TX)
        t = txs[idx]
        txs[idx] = Tx(t.stripped, [t.wit[0], rng.randbytes(len(t.wit[1])), t.wit[2]])
    return cb, txs, root


def txid_root_ok(cb, txs, root):
    return merkle([cb.txid()] + [t.txid() for t in txs]) == root


def witness_commitment_ok(cb, txs):
    w = merkle([ZERO] + [t.wtxid() for t in txs])
    return cb.stripped.endswith(WC_TAG + dsha(w + cb.wit[0]))


def honest_reply(txs, missing):
    first = {}
    for j in range(N_TX):
        if j not in missing:
            first.setdefault(txs[j].wit[1], j)
    rep = {}
    for i in sorted(missing):
        t = txs[i]
        j = first.get(t.wit[1])
        rep[i] = (t.stripped, t.wit[0], t.wit[2], ('ref', j) if j is not None else ('full', t.wit[1]))
    return rep


def reply_saved_bytes(rep):
    s = 0
    for i, (st, sig, ctrl, (kind, val)) in rep.items():
        if kind == 'ref':
            n = KEY_LEN[ctrl[0]]
            s += len(cs(n)) + n - 3
    return s


def syntactic_violation(rep, missing):
    # provable from the reply bytes alone, independent of the receiver's mempool
    for i, (st, sig, ctrl, (kind, val)) in rep.items():
        if ctrl[0] not in KEY_LEN or len(sig) != SIG_LEN[ctrl[0]]:
            return 'bad_alg_or_sig_len'
        if kind == 'ref':
            if not (0 <= val < N_TX):
                return 'ref_out_of_range'
            if val in missing:
                return 'ref_to_requested_slot'
        elif len(val) != KEY_LEN[ctrl[0]]:
            return 'full_key_wrong_len'
    return None


def restore(rep, mempool, missing):
    out = []
    for i in range(N_TX):
        if i not in missing:
            out.append(mempool[i])
            continue
        st, sig, ctrl, (kind, val) = rep[i]
        if kind == 'ref':
            if not (0 <= val < N_TX) or val in missing:
                raise Reject('R-P7 slot')
            key = mempool[val].wit[1]
        else:
            key = val
        if len(key) != KEY_LEN.get(ctrl[0], -1):
            raise Reject('R-P7 length')
        out.append(Tx(st, [sig, key, ctrl]))
    return out


def reply_contradicted(rep, full):
    # R-P8a: the reply is proven false only if the validated block contradicts one of its assertions
    for i, (st, sig, ctrl, (kind, val)) in rep.items():
        f = full[i]
        if st != f.stripped or sig != f.wit[0] or ctrl != f.wit[2]:
            return True
        if kind == 'ref':
            if not (0 <= val < N_TX) or full[val].wit[1] != f.wit[1]:
                return True
        elif val != f.wit[1]:
            return True
    return False


def receive(policy, ctx, rep, serves, mempool):
    cb, root, missing = ctx['cb'], ctx['root'], ctx['missing']
    r = dict(block=False, marked_invalid=False, penalize=False, stall=False, mutated=False, refetch=False, reason=None)
    if policy == 'P2':
        v = syntactic_violation(rep, missing)
        if v:
            r['penalize'], r['reason'] = True, v
    try:
        blk = restore(rep, mempool, missing)
    except Reject:
        blk = None
    if blk is not None and txid_root_ok(cb, blk, root):
        if witness_commitment_ok(cb, blk):
            r['block'] = True
            return r
        if policy == 'P0':
            r['marked_invalid'] = True
            return r
    r['refetch'] = True
    got = serves or policy == 'P2'  # R-P9: P2 also asks a peer other than the announcer
    if not got:
        r['stall'] = True
        return r
    if not ctx['full_ok']:
        r['mutated'] = True  # header kept; no invalid cache entry, no Annex P penalty
        return r
    r['block'] = True
    if policy == 'P1':
        r['penalize'], r['reason'] = True, 'R-P8 literal'
    elif policy == 'P2' and not r['penalize'] and reply_contradicted(rep, ctx['txs']):
        r['penalize'], r['reason'] = True, 'R-P8a'
    return r


def liar_reply(kind, rep, txs, missing, mempool, rng):
    bad = dict(rep)
    refs = [i for i, e in rep.items() if e[3][0] == 'ref']
    miss = sorted(missing)
    if kind in ('swap_same_alg', 'swap_other_alg'):
        i = rng.choice(refs)
        st, sig, ctrl, _ = rep[i]
        same = kind == 'swap_same_alg'
        cands = [j for j in mempool if mempool[j].wit[1] != txs[i].wit[1] and ((mempool[j].alg() == ctrl[0]) == same)]
        bad[i] = (st, sig, ctrl, ('ref', rng.choice(cands)))
    elif kind == 'full_wrong':
        i = rng.choice(miss)
        st, sig, ctrl, _ = rep[i]
        bad[i] = (st, sig, ctrl, ('full', rng.randbytes(KEY_LEN[ctrl[0]])))
    elif kind == 'stripped':
        i = rng.choice(miss)
        st, sig, ctrl, k = rep[i]
        st2 = bytearray(st)
        st2[10] ^= 1
        bad[i] = (bytes(st2), sig, ctrl, k)
    elif kind == 'ref_requested':
        i = rng.choice(miss)
        m = rng.choice([x for x in miss if x != i])
        st, sig, ctrl, _ = rep[i]
        bad[i] = (st, sig, ctrl, ('ref', m))
    elif kind == 'ref_oob':
        i = rng.choice(miss)
        st, sig, ctrl, _ = rep[i]
        bad[i] = (st, sig, ctrl, ('ref', N_TX + 7))
    return bad


def collision_mempool(rep, mempool, rng):
    # receiver's short-ID matched the wrong mempool tx at a slot an honest reference points to
    refs = [i for i, e in rep.items() if e[3][0] == 'ref']
    j = rep[rng.choice(refs)][3][1]
    t = mempool[j]
    m2 = dict(mempool)
    m2[j] = Tx(bytes([2, 0, 0, 0]) + rng.randbytes(146),
               [rng.randbytes(len(t.wit[0])), rng.randbytes(len(t.wit[1])), bytes([t.alg()]) + rng.randbytes(32)])
    return m2


stats = {p: {} for p in POLICIES}


def tally(p, scen, r):
    c = stats[p].setdefault(scen, {'n': 0, 'block': 0, 'marked_invalid': 0, 'penalize': 0, 'stall': 0, 'mutated': 0, 'refetch': 0})
    c['n'] += 1
    for k in ('block', 'marked_invalid', 'penalize', 'stall', 'mutated', 'refetch'):
        c[k] += int(bool(r[k]))


def z3_lemmas():
    Ki, Kj, Rj = z3.Ints('Ki Kj Rj')
    full_valid = z3.Bool('full_valid')
    honest = Ki == Kj
    recon_fail = Rj != Ki
    literal = z3.And(recon_fail, full_valid)
    attrib = z3.And(full_valid, Ki != Kj)
    sa, sb = z3.Bools('serve_announcer serve_alt')

    def chk(*c):
        s = z3.Solver()
        s.add(*c)
        return str(s.check())
    return {
        'literal_RP8_penalizes_honest_peer': chk(honest, literal),
        'RP8a_penalizes_honest_peer': chk(honest, attrib),
        'RP8a_misses_liar_with_correct_receiver_slot': chk(Rj == Kj, full_valid, recon_fail, z3.Not(attrib)),
        'RP8a_penalizes_without_valid_block': chk(attrib, z3.Not(full_valid)),
        'P1_same_peer_refetch_can_stall': chk(z3.Not(sa)),
        'P2_RP9_refetch_can_stall': chk(sb, z3.Not(z3.Or(sa, sb))),
    }


Z3_EXPECTED = {
    'literal_RP8_penalizes_honest_peer': 'sat',
    'RP8a_penalizes_honest_peer': 'unsat',
    'RP8a_misses_liar_with_correct_receiver_slot': 'unsat',
    'RP8a_penalizes_without_valid_block': 'unsat',
    'P1_same_peer_refetch_can_stall': 'sat',
    'P2_RP9_refetch_can_stall': 'unsat',
}


def apf1_probe(rng, trials=4000, p_confirmed=0.3):
    # paired worlds: same chain history, node either relayed the spy's target payment or not
    diff = {'mempool_key_cache': 0, 'chain_window': 0}
    for _ in range(trials):
        confirmed = rng.random() < p_confirmed
        for pol in diff:
            res = []
            for seen in (True, False):
                res.append((seen or confirmed) if pol == 'mempool_key_cache' else confirmed)
            diff[pol] += int(res[0]) - int(res[1])
    return {pol: round(abs(v) / trials, 4) for pol, v in diff.items()}


def relay_savings(rng):
    OWN, SPB, H, WARM = 4096, 900, 432, 144
    cum, acc = [], 0.0
    for k in range(OWN):
        acc += 1.0 / (k + 1) ** 1.1
        cum.append(acc)
    hist = {}
    tot = 0
    hits = {'mempool_cache_144': 0, 'chain_depth6_W144': 0, 'chain_depth6_W36': 0}
    for h in range(H):
        spenders = rng.choices(range(OWN), cum_weights=cum, k=SPB)
        cur = set()
        for k in spenders:
            hs = hist.get(k, [])
            if h >= WARM:
                tot += 1
                if k in cur or (hs and hs[-1] >= h - 144):
                    hits['mempool_cache_144'] += 1
                idx = bisect.bisect_right(hs, h - 6) - 1
                if idx >= 0 and hs[idx] >= h - 144:
                    hits['chain_depth6_W144'] += 1
                if idx >= 0 and hs[idx] >= h - 36:
                    hits['chain_depth6_W36'] += 1
            cur.add(k)
        for k in cur:
            hist.setdefault(k, []).append(h)
    last = H - 1
    win144 = sum(1 for hs in hist.values() if any(last - 144 <= x <= last - 6 for x in hs))
    win36 = sum(1 for hs in hist.values() if any(last - 36 <= x <= last - 6 for x in hs))
    frac = {k: round(v * 1280.0 / (tot * 1312.0), 4) for k, v in hits.items()}
    worst = {W: (W - 5) * 1006 * (1312 + 32) for W in (144, 36)}
    return {
        'model': 'Zipf(1.1) over 4,096 ML-DSA-44 owners, 900 PQ spends/block, 432 blocks, first 144 warm-up; 32-byte key-hash reference',
        'spends_scored': tot,
        'key_byte_saving_fraction': frac,
        'observed_dictionary_B': {'W144': win144 * 1344, 'W36': win36 * 1344},
        'worst_case_dictionary_B': {'W144': worst[144], 'W36': worst[36]},
        'worst_case_basis': '(W-5) blocks x 1,006 first-use disclosures x (1,312 key + 32 hash) B',
    }


def main():
    rng = random.Random(1593)
    honest_saved = []
    for b in range(BLOCKS):
        cb, txs, root = build_block(rng)
        missing = set(rng.sample(range(N_TX), N_MISS))
        mempool = {j: txs[j] for j in range(N_TX) if j not in missing}
        ctx = {'cb': cb, 'txs': txs, 'root': root, 'missing': missing,
               'full_ok': txid_root_ok(cb, txs, root) and witness_commitment_ok(cb, txs)}
        rep = honest_reply(txs, missing)
        honest_saved.append(reply_saved_bytes(rep))
        for t in range(TRIALS):
            cases = [('honest', rep, True, mempool), ('honest_collision', rep, True, collision_mempool(rep, mempool, rng))]
            for kind in LIAR_KINDS:
                bad = liar_reply(kind, rep, txs, missing, mempool, rng)
                cases.append((kind + '_serve', bad, True, mempool))
                cases.append((kind + '_withhold', bad, False, mempool))
            for scen, rp, serves, mp in cases:
                for p in POLICIES:
                    tally(p, scen, receive(p, ctx, rp, serves, mp))
        cbm, txm, rootm = build_block(rng, mutate=True)
        mm = {j: txm[j] for j in range(N_TX) if j not in missing}
        ctxm = {'cb': cbm, 'txs': txm, 'root': rootm, 'missing': missing,
                'full_ok': txid_root_ok(cbm, txm, rootm) and witness_commitment_ok(cbm, txm)}
        repm = honest_reply(txm, missing)
        for p in POLICIES:
            tally(p, 'honest_mutated_block', receive(p, ctxm, repm, True, mm))
        log('block %d done: honest reply saves %d B' % (b, honest_saved[-1]))
    z3r = z3_lemmas()
    log('z3 %s' % z3r)
    adv = apf1_probe(rng)
    sav = relay_savings(rng)
    log('AP-F1 advantage %s; savings %s' % (adv, sav['key_byte_saving_fraction']))
    p_block = 4000 * 300000 / float(2 ** 48)
    collision = {'block_tx': 4000, 'mempool_tx': 300000, 'shortid_bits': 48,
                 'false_penalty_per_block_per_node': p_block, 'per_node_year': p_block * 52560,
                 'basis': 'undetected BIP152 short-ID collision rate n_block*n_mempool/2^48; literal R-P8 turns each into a penalty on the honest relay'}

    def S(p, s, k):
        return stats[p][s][k]

    def N(p, s):
        return stats[p][s]['n']
    liar_scen = [k + sfx for k in LIAR_KINDS for sfx in ('_serve', '_withhold')]
    fr = sav['key_byte_saving_fraction']
    checks = {
        'honest_all_policies_reconstruct': all(S(p, 'honest', 'block') == N(p, 'honest') and S(p, 'honest', 'penalize') == 0 for p in POLICIES),
        'AP_F6_P0_swap_marks_valid_block_invalid': S('P0', 'swap_same_alg_serve', 'marked_invalid') == N('P0', 'swap_same_alg_serve'),
        'AP_F7_P1_withholding_liar_stalls_unproven': all(S('P1', k + '_withhold', 'stall') == N('P1', k + '_withhold') and S('P1', k + '_withhold', 'penalize') == 0 for k in LIAR_KINDS),
        'AP_F8_P1_penalizes_honest_on_collision': S('P1', 'honest_collision', 'penalize') == N('P1', 'honest_collision'),
        'P2_honest_never_penalized': all(S('P2', s, 'penalize') == 0 for s in ('honest', 'honest_collision', 'honest_mutated_block')),
        'P2_collision_still_gets_block': S('P2', 'honest_collision', 'block') == N('P2', 'honest_collision'),
        'P2_every_liar_penalized_no_stall': all(S('P2', s, 'penalize') == N('P2', s) and S('P2', s, 'block') == N('P2', s) and S('P2', s, 'stall') == 0 for s in liar_scen),
        'P1_P2_never_mark_invalid': all(S(p, s, 'marked_invalid') == 0 for p in ('P1', 'P2') for s in stats[p]),
        'mutated_block_no_annex_p_penalty': all(S(p, 'honest_mutated_block', 'penalize') == 0 and S(p, 'honest_mutated_block', 'mutated') == N(p, 'honest_mutated_block') for p in ('P1', 'P2')),
        'z3_as_expected': z3r == Z3_EXPECTED,
        'apf1_chain_window_zero_advantage': adv['chain_window'] == 0.0 and adv['mempool_key_cache'] > 0.5,
        'chain_window_savings_subset_of_mempool': fr['chain_depth6_W36'] <= fr['chain_depth6_W144'] <= fr['mempool_cache_144'],
    }
    ok = all(checks.values())
    prior = None
    if os.path.exists(PRIOR_AUDIT):
        prior = hashlib.sha256(open(PRIOR_AUDIT, 'rb').read()).hexdigest()
    out = {
        'question': 'Do Turn 1579 R-P6/R-P7/R-P8, applied literally, protect honest relays and catch every lying blocktxn reply, and does a chain-anchored key dictionary close AP-F1?',
        'setup': {'payments_per_block': N_TX, 'owner_keys': N_KEYS, 'falcon_key_share': 0.25, 'missing_per_block': N_MISS,
                  'blocks': BLOCKS, 'trials_per_block': TRIALS, 'seed': 1593, 'prior_audit_sha256': prior},
        'honest_reply_saved_B': honest_saved,
        'stats': stats,
        'AP_F8_collision_model': collision,
        'AP_F1_probe_advantage': adv,
        'AP_F1_relay_savings': sav,
        'z3': z3r,
        'z3_version': z3.get_version_string(),
        'checks': checks,
        'findings': {
            'AP-F7': 'Annex P does not say which peer serves the refetch. If the announcing peer serves it and withholds, a literal receiver stalls and never proves the lie (P1 stall in every withhold case, 0 penalties).',
            'AP-F8': 'A refetched block that validates does not prove the reply false. A receiver-side short-ID collision fails reconstruction; literal R-P8 then penalizes the honest relay (P1 penalized every collision trial).',
        },
        'required_rule_text': {
            'R-P6': 'after restoring elided keys recompute the BIP141 witness commitment; on mismatch discard the reply, refetch the full block, never cache the header as invalid from a restored copy',
            'R-P7': 'a slot reference may target only an unrequested slot in range and must yield a key of the committed algorithm length; references to requested or out-of-range slots and wrong-length full keys are reply-only violations',
            'R-P8a': 'penalize a peer only for a reply-only violation, or when the validated full block contradicts a byte the reply asserted: stripped tx, signature, control block, full key bytes, or key(i) == key(j) for a reference i->j',
            'R-P9': 'refetch through at least one peer other than the peer whose reply failed (BIP152 already allows several compact blocks in flight per block)',
            'AP-F1': 'tx-relay key references resolve only against keys confirmed at depth 6..W in the active chain, with W announced at connection; never against mempool or recently relayed keys',
        },
        'scope': 'byte-level relay model with synthetic payments; wtxid = dsha(stripped||witness) abstracts BIP144; collision rate uses stated mempool and block sizes, not measured traffic; savings come from a Zipf workload model, not mainnet data; dictionary lookup timing not modeled',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: P1 collision penalties %d/%d, P1 withhold stalls %d, P2 liars penalized %d/%d, P2 honest penalized %d; AP-F1 adv mempool %.3f chain %.3f; savings mempool %.3f chain144 %.3f chain36 %.3f' % (
        out['status'], S('P1', 'honest_collision', 'penalize'), N('P1', 'honest_collision'),
        sum(S('P1', k + '_withhold', 'stall') for k in LIAR_KINDS),
        sum(S('P2', s, 'penalize') for s in liar_scen), sum(N('P2', s) for s in liar_scen),
        sum(S('P2', s, 'penalize') for s in ('honest', 'honest_collision', 'honest_mutated_block')),
        adv['mempool_key_cache'], adv['chain_window'], fr['mempool_cache_144'], fr['chain_depth6_W144'], fr['chain_depth6_W36']))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
