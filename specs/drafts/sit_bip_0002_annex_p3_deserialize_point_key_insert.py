#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.3: fixed pipeline position for the relay key-cache insert (0 consensus bytes, 0 wire bytes).

Annex P.2 (Turn 1608) replaced R-P2 with R-P2b: a relayed PQ key enters the per-connection cache once
len(pk) matches the leaf algorithm and SHA256(pk) equals the tapleaf commitment C. Red-Team Turn 1606
(AP-F11) showed that "on receipt" is not one place in Bitcoin Core. The TX handler drops a transaction
when AlreadyHaveTx() hits (mempool, orphanage, recent rejects, recently confirmed) before any further
work. An insert placed after that filter turns the restore into a same-connection mempool-membership test.

P.3 adds one rule and changes nothing else:

 R-P2c Insert position. The R-P2b binding check and cache insert run immediately after a tx message has
       been deserialized, and before AlreadyHaveTx, orphanage, recent-reject, recently-confirmed,
       mempool, input lookup, policy and signature checks. They also run when the node already knows the
       wtxid, and that run refreshes the entry's LRU recency exactly as a first insert would. Whether a
       given key is in a connection's cache is therefore a function of that connection's own message
       stream alone. Messages that fail deserialization insert nothing. Whether Core deserializes tx
       messages from a peer at all depends only on connection configuration, such as blocks-only mode.

The binding check reads only witness bytes (pk and the 32-byte commitment in the leaf script). It needs no
UTXO or mempool lookup, so it can run at deserialization. Its cost is one SHA-256 over the key, which is
less than the double-SHA-256 wtxid Core already computes over the full transaction during deserialization.
'''
import contextlib, hashlib, importlib.util, io, json, math, random, sys, time, warnings
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P1_PATH = HERE / 'sit_bip_0002_annex_p1_commitment_addressed_elision.py'
P2_PATH = HERE / 'sit_bip_0002_annex_p2_refetch_attribution_closure.py'
RT_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p1_f11_rp2b_hook_order_dedup_oracle_audit.py'
TRIALS_PER_STATE = 40
CAMPAIGN = 4000
LRU_ROUNDS = 600
XCHECK_TRIALS = 25


def log(m):
    print('[annex-p3 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P = load(P1_PATH, 'annex_p1_for_p3')
P1_SHA = hashlib.sha256(P1_PATH.read_bytes()).hexdigest()
P2_SHA = hashlib.sha256(P2_PATH.read_bytes()).hexdigest()

# Core TX handler stages in order (same naming as Red-Team Turn 1606).
STAGES = ['deserialize', 'already_have_filter', 'input_lookup', 'policy_and_conflicts', 'accepted']
# Stage at which each node state drops the target transaction (None = passes every stage).
DROP_AT = {
    'unknown_valid': None,
    'in_mempool': 'already_have_filter',
    'in_orphanage': 'already_have_filter',
    'recent_reject': 'already_have_filter',
    'recent_confirmed': 'already_have_filter',
    'missing_parent': 'input_lookup',
    'mempool_conflict': 'policy_and_conflicts',
    'below_min_fee': 'accepted',
}
ALREADY_HAVE = {s for s, d in DROP_AT.items() if d == 'already_have_filter'}
STATE_WEIGHT = {'unknown_valid': 0.45, 'in_mempool': 0.25, 'in_orphanage': 0.02, 'recent_reject': 0.05,
                'recent_confirmed': 0.05, 'missing_parent': 0.08, 'mempool_conflict': 0.05, 'below_min_fee': 0.05}
# Insert runs immediately after the named stage passes. R-P2c is the normative placement.
PLACEMENTS = {'RP2c_after_deserialize': 'deserialize', 'after_already_have': 'already_have_filter',
              'after_input_lookup': 'input_lookup', 'after_accept_RP2': 'accepted'}
RT_HOOK_OF = {'RP2c_after_deserialize': 'H0_rp2c_at_deserialize', 'after_already_have': 'H1_after_already_have',
              'after_input_lookup': 'H2_after_input_lookup', 'after_accept_RP2': 'H3_rp2_after_accept'}


def binding_ok(wit):
    lc = P.leaf_commit(wit)
    return lc is not None and len(wit[1]) == lc[1] and P.sha(wit[1]) == lc[0]


def mk_wit(rng, k=None, leaf=None):
    if k is None:
        k = rng.randbytes(P.PK)
    if leaf is None:
        leaf = P.leaf_for(k)
    return [rng.randbytes(16), k, leaf, rng.randbytes(P.CTRL)]


def process(node, peer, wit, state, placement):
    '''Walk the Core pipeline stage by stage; the Annex P insert fires right after its stage passes.'''
    after = PLACEMENTS[placement]
    drop = DROP_AT[state]
    for st in STAGES:
        if st == drop:
            return 'dropped@' + st
        if st == after:
            node.accept_tx(peer, wit[1], binding_ok(wit))
    return 'accepted'


def partition():
    rng = random.Random(1609)
    out = {}
    for pl in PLACEMENTS:
        rows, cross = {}, 0
        for st in DROP_AT:
            hits = 0
            for _ in range(TRIALS_PER_STATE):
                node = P.RelayNode('per_connection')
                w = mk_wit(rng)
                process(node, 'S', w, st, pl)
                hits += int(node.resolve('S', P.sha(w[1])) is not None)
                cross += int(node.resolve('H', P.sha(w[1])) is not None)
            rows[st] = hits / TRIALS_PER_STATE
        v = list(rows.values())
        out[pl] = {'p_restore_by_state': rows, 'max_pair_advantage': round(max(v) - min(v), 4),
                   'restore_fails_for': sorted(s for s, x in rows.items() if x < 1.0), 'cross_peer_hits': cross}
    return out


def campaign():
    rng = random.Random(16091)
    states = list(STATE_WEIGHT)
    plan = [rng.choices(states, [STATE_WEIGHT[s] for s in states])[0] for _ in range(CAMPAIGN)]
    out = {}
    for pl in PLACEMENTS:
        node = P.RelayNode('per_connection')
        r = random.Random(160911)
        tp = fp = pos = neg = 0
        for st in plan:
            w = mk_wit(r)
            process(node, 'S', w, st, pl)
            guess_known = node.resolve('S', P.sha(w[1])) is None
            if st in ALREADY_HAVE:
                pos += 1; tp += int(guess_known)
            else:
                neg += 1; fp += int(guess_known)
        out[pl] = {'probes': CAMPAIGN, 'tpr': round(tp / pos, 4), 'fpr': round(fp / neg, 4),
                   'membership_advantage': round(tp / pos - fp / neg, 4)}
    return out


def lru_independence():
    '''Same message stream, two different node-state histories, with LRU eviction and duplicate re-sends.'''
    states = list(STATE_WEIGHT)
    wts = [STATE_WEIGHT[s] for s in states]
    kr = random.Random(16092)
    keys = [kr.randbytes(P.PK) for _ in range(LRU_ROUNDS)]
    resend = [kr.random() < 0.15 for _ in range(LRU_ROUNDS)]
    resend_idx = [kr.randrange(0, t + 1) for t in range(LRU_ROUNDS)]
    probes = [kr.randrange(0, t + 1) for t in range(LRU_ROUNDS)]
    wits = [mk_wit(random.Random(t), k=keys[t]) for t in range(LRU_ROUNDS)]
    out = {}
    for pl in PLACEMENTS:
        traces = []
        for seed in (1, 2):
            sr = random.Random(seed)
            known = set()
            node = P.RelayNode('per_connection')
            bits = []
            for t in range(LRU_ROUNDS):
                st = sr.choices(states, wts)[0]
                process(node, 'S', wits[t], st, pl)
                if st in ('unknown_valid',):
                    known.add(t)
                if resend[t]:
                    j = resend_idx[t]
                    process(node, 'S', wits[j], 'in_mempool' if j in known else sr.choice(states), pl)
                bits.append(int(node.resolve('S', P.sha(keys[probes[t]])) is not None))
            traces.append(bits)
        diff = sum(int(a != b) for a, b in zip(*traces))
        out[pl] = {'rounds': LRU_ROUNDS, 'resends': sum(resend), 'probe_bits_differing': diff,
                   'hits_A': sum(traces[0]), 'hits_B': sum(traces[1])}
    return out


def redteam_crosscheck():
    '''Rule-text pipeline vs Red-Team Turn 1606 reach model: identical restore outcome per placement and state.'''
    if not RT_PATH.exists():
        return {'present': False, 'mismatches': None, 'compared': 0}
    RT = load(RT_PATH, 'rt_apf11_for_p3')
    rng = random.Random(16093)
    mism = comp = 0
    for pl, hook in RT_HOOK_OF.items():
        for st in DROP_AT:
            for _ in range(XCHECK_TRIALS):
                w = mk_wit(rng)
                if rng.random() < 0.2:
                    w = mk_wit(rng, k=w[1], leaf=P.leaf_for(rng.randbytes(P.PK)))
                a = P.RelayNode('per_connection'); b = P.RelayNode('per_connection')
                process(a, 'S', w, st, pl)
                RT.deliver(b, 'S', w, st, RT.HOOKS[hook])
                ra = a.resolve('S', P.sha(w[1])) is not None
                rb = b.resolve('S', P.sha(w[1])) is not None
                comp += 1; mism += int(ra != rb)
    return {'present': True, 'mismatches': mism, 'compared': comp,
            'rt_sha256': hashlib.sha256(RT_PATH.read_bytes()).hexdigest()}


def binding_regression():
    rng = random.Random(16094)
    node = P.RelayNode('per_connection')
    k, other = rng.randbytes(P.PK), rng.randbytes(P.PK)
    process(node, 'S', mk_wit(rng, k=k, leaf=P.leaf_for(other)), 'unknown_valid', 'RP2c_after_deserialize')
    short = rng.randbytes(P.PK - 1)
    process(node, 'S', mk_wit(rng, k=short, leaf=P.leaf_for(short)), 'unknown_valid', 'RP2c_after_deserialize')
    return {'wrong_leaf_cached': node.resolve('S', P.sha(k)) is not None or node.resolve('S', P.sha(other)) is not None,
            'wrong_length_cached': node.resolve('S', P.sha(short)) is not None}


def sha_blocks(n):
    return (n + 9 + 63) // 64


def cost():
    rng = random.Random(16095)
    pk = rng.randbytes(P.PK)
    tx = rng.randbytes(110) + rng.randbytes(2420) + pk + rng.randbytes(35) + rng.randbytes(P.CTRL) + rng.randbytes(8)
    n = 20000
    t = time.perf_counter()
    for _ in range(n):
        hashlib.sha256(pk).digest()
    sha_us = (time.perf_counter() - t) / n * 1e6
    t = time.perf_counter()
    for _ in range(n):
        hashlib.sha256(hashlib.sha256(tx).digest()).digest()
    wtxid_us = (time.perf_counter() - t) / n * 1e6
    blk_key = sha_blocks(len(pk))
    blk_wtxid = sha_blocks(len(tx)) + sha_blocks(32)
    ver_us = None
    try:
        warnings.filterwarnings('ignore')
        import oqs
        with oqs.Signature('ML-DSA-44') as s:
            vpk = s.generate_keypair(); m = bytes(32); sig = s.sign(m)
            for _ in range(20):
                s.verify(m, sig, vpk)
            t = time.perf_counter()
            for _ in range(300):
                s.verify(m, sig, vpk)
            ver_us = (time.perf_counter() - t) / 300 * 1e6
    except Exception as e:
        log('oqs timing skipped: %s' % type(e).__name__)
    return {'tx_bytes_model': len(tx), 'key_sha_blocks': blk_key, 'wtxid_dsha_blocks': blk_wtxid,
            'block_ratio': round(blk_key / blk_wtxid, 4), 'sha_key_us': round(sha_us, 3),
            'wtxid_us': round(wtxid_us, 3), 'measured_ratio': round(sha_us / wtxid_us, 4),
            'mldsa44_verify_us': None if ver_us is None else round(ver_us, 2)}


def z3_lemmas():
    names = list(DROP_AT)
    reach_of = {s: (len(STAGES) - 1 if DROP_AT[s] is None else STAGES.index(DROP_AT[s]) - 1) for s in names}
    s1, s2 = z3.Ints('s1 s2')

    def reach(s):
        e = z3.IntVal(reach_of[names[-1]])
        for i in range(len(names) - 2, -1, -1):
            e = z3.If(s == i, z3.IntVal(reach_of[names[i]]), e)
        return e
    res = {}
    for pl, after in PLACEMENTS.items():
        k = STAGES.index(after)
        sv = z3.Solver()
        sv.add(s1 >= 0, s1 < len(names), s2 >= 0, s2 < len(names), z3.Xor(reach(s1) >= k, reach(s2) >= k))
        res[pl + '_restore_depends_on_node_state'] = str(sv.check())
    # Stream-only cache: two node-state histories over a 4-message stream yield identical cache bits at R-P2c.
    T = 4
    bnd = [z3.Bool('b%d' % i) for i in range(T)]
    sa = [z3.Int('sa%d' % i) for i in range(T)]
    sb = [z3.Int('sb%d' % i) for i in range(T)]
    sv = z3.Solver()
    for i in range(T):
        sv.add(sa[i] >= 0, sa[i] < len(names), sb[i] >= 0, sb[i] < len(names))
    ca = [z3.And(bnd[i], reach(sa[i]) >= 0) for i in range(T)]
    cb = [z3.And(bnd[i], reach(sb[i]) >= 0) for i in range(T)]
    sv.add(z3.Or([ca[i] != cb[i] for i in range(T)]))
    res['RP2c_stream_cache_differs_across_histories'] = str(sv.check())
    b, cached = z3.Bools('binding cached')
    sv = z3.Solver()
    sv.add(s1 >= 0, s1 < len(names), cached == z3.And(b, reach(s1) >= 0), cached, z3.Not(b))
    res['RP2c_caches_unbound_key'] = str(sv.check())
    return res


Z_EXP = {'RP2c_after_deserialize_restore_depends_on_node_state': 'unsat',
         'after_already_have_restore_depends_on_node_state': 'sat',
         'after_input_lookup_restore_depends_on_node_state': 'sat',
         'after_accept_RP2_restore_depends_on_node_state': 'sat',
         'RP2c_stream_cache_differs_across_histories': 'unsat',
         'RP2c_caches_unbound_key': 'unsat'}


def p2_regression():
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        P2 = load(P2_PATH, 'annex_p2_for_p3')
        rc = P2.main()
    tail = buf.getvalue().strip().splitlines()[-1] if buf.getvalue().strip() else ''
    return {'rc': rc, 'summary_line': tail[:300]}


def main():
    log('P.1 %s P.2 %s' % (P1_SHA[:16], P2_SHA[:16]))
    part = partition()
    log('partition advantage %s' % {k: v['max_pair_advantage'] for k, v in part.items()})
    camp = campaign()
    log('campaign advantage %s' % {k: v['membership_advantage'] for k, v in camp.items()})
    lru = lru_independence()
    log('lru differing bits %s' % {k: v['probe_bits_differing'] for k, v in lru.items()})
    xc = redteam_crosscheck()
    log('red-team cross-check %s' % {k: xc[k] for k in ('present', 'compared', 'mismatches')})
    breg = binding_regression()
    cst = cost()
    log('cost %s' % cst)
    zr = z3_lemmas()
    log('z3 %s' % zr)
    p2 = p2_regression()
    log('P.2 regression rc=%s' % p2['rc'])
    A, H1, H2, H3 = (part[k] for k in PLACEMENTS)
    checks = {
        'p1_module_loaded': callable(getattr(P, 'RelayNode', None)) and callable(getattr(P, 'leaf_commit', None)),
        'rp2c_is_first_hook_after_deserialize': PLACEMENTS['RP2c_after_deserialize'] == STAGES[0],
        'rp2c_zero_partition_advantage': A['max_pair_advantage'] == 0.0 and A['restore_fails_for'] == [],
        'control_after_already_have_leaks_membership': H1['restore_fails_for'] == sorted(ALREADY_HAVE),
        'control_after_input_lookup_leaks_orphan': H2['restore_fails_for'] == sorted(ALREADY_HAVE | {'missing_parent'}),
        'control_after_accept_reproduces_ap_f10': H3['restore_fails_for'] == sorted(s for s in DROP_AT if s != 'unknown_valid'),
        'no_cross_peer_hits': all(v['cross_peer_hits'] == 0 for v in part.values()),
        'campaign_rp2c_zero': camp['RP2c_after_deserialize']['membership_advantage'] == 0.0,
        'campaign_after_dup_filter_exact': camp['after_already_have']['tpr'] == 1.0 and camp['after_already_have']['fpr'] == 0.0,
        'lru_rp2c_state_independent_with_eviction': lru['RP2c_after_deserialize']['probe_bits_differing'] == 0 and lru['RP2c_after_deserialize']['hits_A'] < LRU_ROUNDS,
        'lru_control_state_dependent': lru['after_already_have']['probe_bits_differing'] > 0,
        'redteam_model_zero_mismatches': xc['present'] and xc['mismatches'] == 0 and xc['compared'] == len(PLACEMENTS) * len(DROP_AT) * XCHECK_TRIALS,
        'binding_regression': not any(breg.values()),
        'extra_hash_below_wtxid_blocks': cst['block_ratio'] < 1.0,
        'extra_hash_below_wtxid_measured': cst['measured_ratio'] < 1.0,
        'p2_harness_still_passes': p2['rc'] == 0,
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0002 Annex P.3: R-P2c insert position over unchanged P.1 wire format and P.2 rules; 0 consensus bytes, 0 WU, 0 wire bytes',
        'p1_sha256': P1_SHA, 'p2_sha256': P2_SHA,
        'rule_text': {'R-P2c': __doc__.split('R-P2c Insert position.')[1].split('The binding check')[0].strip()},
        'closes_if_pass': ['AP-F11 membership probe via insert after AlreadyHaveTx', 'AP-F11b orphan probe via insert after input lookup',
                           'AP-F10 remains closed (R-P2b binding-only, now at a fixed position)'],
        'pipeline_stages': STAGES, 'drop_at': DROP_AT,
        'partition': part, 'membership_campaign': camp, 'lru_eviction_independence': lru,
        'redteam_crosscheck': xc, 'binding_regression': breg, 'cost': cst,
        'p2_regression': p2, 'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'still_open': ['T-018 community fuzz labelled FUZZ_CLEAN with safety_holds=false: not addressed here',
                       'In-bitcoind placement test of the hook (model only)', 'Sybil reconnection after R-P10 discouragement'],
        'scope': 'Abstract Core TX pipeline driving the unchanged Annex P.1 RelayNode (per-connection 262,144 B LRU). Not run inside bitcoind. State mix is a workload assumption. Hash timings are Python hashlib on one host; block counts are exact SHA-256 compression counts for the modelled 3,951-byte ML-DSA-44 spend.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: membership adv R-P2c %.3f vs after-dup-filter %.3f; LRU diff bits R-P2c %d vs %d; Red-Team cross-check %s/%s mismatches; key SHA %d vs wtxid %d blocks (measured %.3f); P.2 rc %s' % (
        report['status'], camp['RP2c_after_deserialize']['membership_advantage'], camp['after_already_have']['membership_advantage'],
        lru['RP2c_after_deserialize']['probe_bits_differing'], lru['after_already_have']['probe_bits_differing'],
        xc['mismatches'], xc['compared'], cst['key_sha_blocks'], cst['wtxid_dsha_blocks'], cst['measured_ratio'], p2['rc']))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
