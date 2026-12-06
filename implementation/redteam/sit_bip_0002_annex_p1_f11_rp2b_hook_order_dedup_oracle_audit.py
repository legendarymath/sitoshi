#!/usr/bin/env python3
'''Red-Team AP-F11 against SIT-BIP-0002 Annex P.1 R-P2b (Turn 1602): where the key-cache insert sits.

Turn 1602 closed AP-F10 by moving the per-connection key insert from after mempool acceptance (R-P2)
to on receipt, once SHA256(pk) matches the leaf commitment (R-P2b). On receipt is not a single place
in Bitcoin Core. The TX handler in net_processing drops a transaction before validation when
AlreadyHaveTx() hits (mempool, orphanage, recent rejects, recently confirmed). If an implementer puts
the R-P2b insert after that dedup filter, next to the other per-transaction work, a probe oracle
returns: the spy sends T, then a transaction that omits T's key, and the restore succeeds only if the
node did NOT already know T. That is a same-connection, delay-free mempool-membership probe. Core
refuses getdata for transactions it has not announced to the asking peer, or that are younger than
UNCONDITIONAL_RELAY_DELAY, precisely to stop this kind of probing.

This harness imports the Annex P.1 draft unchanged (RelayNode, leaf_commit, leaf_for) and drives it
from an abstract Core TX pipeline with four hook positions. The checks require that only an insert at
deserialization, before every dedup, orphan and policy check, gives zero advantage, including under
LRU eviction. Fix R-P2c (rule text in the report).
'''
import hashlib, importlib.util, json, random, sys, time, warnings
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_annex_p1_commitment_addressed_elision.py'
PRIOR = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p1_f9_f10_forced_refetch_oracle_audit.py'
TRIALS_PER_STATE = 40
CAMPAIGN = 4000
LRU_ROUNDS = 600


def log(m):
    print('[rt-apf11 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P = load(DRAFT, 'annex_p1_draft')
DRAFT_SHA = hashlib.sha256(DRAFT.read_bytes()).hexdigest()

# Core TX message path, in order. STATE_REACH gives the last stage index a target T passes.
STAGES = ['deserialize', 'already_have_filter', 'input_lookup', 'policy_and_conflicts', 'accepted']
STATE_REACH = {
    'unknown_valid': 4,
    'in_mempool': 0,
    'in_orphanage': 0,
    'recent_reject': 0,
    'recent_confirmed': 0,
    'missing_parent': 1,
    'mempool_conflict': 2,
    'below_min_fee': 3,
}
ALREADY_HAVE = {'in_mempool', 'in_orphanage', 'recent_reject', 'recent_confirmed'}
STATE_WEIGHT = {'unknown_valid': 0.45, 'in_mempool': 0.25, 'in_orphanage': 0.02, 'recent_reject': 0.05,
                'recent_confirmed': 0.05, 'missing_parent': 0.08, 'mempool_conflict': 0.05, 'below_min_fee': 0.05}
HOOKS = {'H0_rp2c_at_deserialize': 0, 'H1_after_already_have': 1, 'H2_after_input_lookup': 2,
         'H3_rp2_after_accept': 4}
Z_EXP = {'H0_rp2c_at_deserialize_restore_depends_on_node_state': 'unsat',
         'H1_after_already_have_restore_depends_on_node_state': 'sat',
         'H2_after_input_lookup_restore_depends_on_node_state': 'sat',
         'H3_rp2_after_accept_restore_depends_on_node_state': 'sat',
         'H0_caches_unbound_key': 'unsat'}


def binding_ok(wit):
    lc = P.leaf_commit(wit)
    return lc is not None and len(wit[1]) == lc[1] and P.sha(wit[1]) == lc[0]


def mk_wit(rng, k=None, leaf=None):
    if k is None:
        k = rng.randbytes(P.PK)
    if leaf is None:
        leaf = P.leaf_for(k)
    return [rng.randbytes(16), k, leaf, rng.randbytes(P.CTRL)]


def deliver(node, peer, wit, state, hook_idx):
    node.accept_tx(peer, wit[1], binding_ok(wit) and STATE_REACH[state] >= hook_idx)


def partition():
    rng = random.Random(1603)
    out = {}
    for hook, h in HOOKS.items():
        rows = {}
        cross = 0
        for st in STATE_REACH:
            hits = 0
            for _ in range(TRIALS_PER_STATE):
                node = P.RelayNode('per_connection')
                w = mk_wit(rng)
                deliver(node, 'S', w, st, h)
                hits += int(node.resolve('S', P.sha(w[1])) is not None)
                cross += int(node.resolve('H', P.sha(w[1])) is not None)
            rows[st] = hits / TRIALS_PER_STATE
        vals = list(rows.values())
        out[hook] = {'p_restore_by_state': rows, 'max_pair_advantage': round(max(vals) - min(vals), 4),
                     'restore_fails_for': sorted(s for s, v in rows.items() if v < 1.0), 'cross_peer_hits': cross}
    return out


def campaign():
    rng = random.Random(16031)
    states = list(STATE_WEIGHT)
    weights = [STATE_WEIGHT[s] for s in states]
    plan = [rng.choices(states, weights)[0] for _ in range(CAMPAIGN)]
    out = {}
    for hook, h in HOOKS.items():
        node = P.RelayNode('per_connection')
        r = random.Random(160311)
        tp = fp = pos = neg = 0
        for st in plan:
            w = mk_wit(r)
            deliver(node, 'S', w, st, h)
            guess_known = node.resolve('S', P.sha(w[1])) is None
            if st in ALREADY_HAVE:
                pos += 1
                tp += int(guess_known)
            else:
                neg += 1
                fp += int(guess_known)
        tpr, fpr = tp / pos, fp / neg
        out[hook] = {'probes': CAMPAIGN, 'known_targets': pos, 'tpr': round(tpr, 4), 'fpr': round(fpr, 4),
                     'membership_advantage': round(tpr - fpr, 4)}
    return out


def lru_independence():
    states = list(STATE_WEIGHT)
    weights = [STATE_WEIGHT[s] for s in states]
    kr = random.Random(16032)
    keys = [kr.randbytes(P.PK) for _ in range(LRU_ROUNDS)]
    probes = [kr.randrange(0, t + 1) for t in range(LRU_ROUNDS)]
    out = {}
    for hook, h in HOOKS.items():
        traces = []
        for seed in (1, 2):
            sr = random.Random(seed)
            node = P.RelayNode('per_connection')
            bits = []
            for t in range(LRU_ROUNDS):
                st = sr.choices(states, weights)[0]
                deliver(node, 'S', mk_wit(sr, k=keys[t]), st, h)
                bits.append(int(node.resolve('S', P.sha(keys[probes[t]])) is not None))
            traces.append(bits)
        diff = sum(int(a != b) for a, b in zip(traces[0], traces[1]))
        out[hook] = {'rounds': LRU_ROUNDS, 'probe_bits_differing_between_node_states': diff,
                     'hits_state_A': sum(traces[0]), 'hits_state_B': sum(traces[1])}
    return out


def binding_regression():
    rng = random.Random(16033)
    node = P.RelayNode('per_connection')
    k = rng.randbytes(P.PK)
    other = rng.randbytes(P.PK)
    deliver(node, 'S', mk_wit(rng, k=k, leaf=P.leaf_for(other)), 'unknown_valid', 0)
    wrong_leaf = node.resolve('S', P.sha(k)) is not None or node.resolve('S', P.sha(other)) is not None
    short = rng.randbytes(P.PK - 1)
    deliver(node, 'S', mk_wit(rng, k=short, leaf=P.leaf_for(short)), 'unknown_valid', 0)
    wrong_len = node.resolve('S', P.sha(short)) is not None
    return {'wrong_leaf_cached': wrong_leaf, 'wrong_length_cached': wrong_len}


def cost():
    k = bytes(P.PK)
    n = 20000
    t = time.perf_counter()
    for _ in range(n):
        hashlib.sha256(k).digest()
    sha_us = (time.perf_counter() - t) / n * 1e6
    ver_us = None
    try:
        warnings.filterwarnings('ignore')
        import oqs
        with oqs.Signature('ML-DSA-44') as s:
            pk = s.generate_keypair()
            m = bytes(32)
            sig = s.sign(m)
            for _ in range(20):
                s.verify(m, sig, pk)
            n2 = 300
            t = time.perf_counter()
            for _ in range(n2):
                if not s.verify(m, sig, pk):
                    raise ValueError('verify failed')
            ver_us = (time.perf_counter() - t) / n2 * 1e6
    except Exception as e:
        log('oqs timing skipped: %s' % type(e).__name__)
    return sha_us, ver_us


def z3_lemmas():
    names = list(STATE_REACH)
    s1, s2 = z3.Ints('s1 s2')

    def reach(s):
        e = z3.IntVal(STATE_REACH[names[-1]])
        for i in range(len(names) - 2, -1, -1):
            e = z3.If(s == i, z3.IntVal(STATE_REACH[names[i]]), e)
        return e
    res, wit = {}, {}
    for hook, h in HOOKS.items():
        sv = z3.Solver()
        sv.add(s1 >= 0, s1 < len(names), s2 >= 0, s2 < len(names))
        sv.add(z3.Xor(reach(s1) >= h, reach(s2) >= h))
        r = sv.check()
        res[hook + '_restore_depends_on_node_state'] = str(r)
        if r == z3.sat:
            m = sv.model()
            wit[hook] = [names[m[s1].as_long()], names[m[s2].as_long()]]
    b, cached = z3.Bools('binding cached')
    sv = z3.Solver()
    sv.add(s1 >= 0, s1 < len(names))
    sv.add(cached == z3.And(b, reach(s1) >= HOOKS['H0_rp2c_at_deserialize']), cached, z3.Not(b))
    res['H0_caches_unbound_key'] = str(sv.check())
    return res, wit


def main():
    log('draft %s sha256 %s' % (DRAFT.name, DRAFT_SHA[:16]))
    part = partition()
    log('partition advantage %s' % {k: v['max_pair_advantage'] for k, v in part.items()})
    camp = campaign()
    log('campaign advantage %s' % {k: v['membership_advantage'] for k, v in camp.items()})
    lru = lru_independence()
    log('lru differing bits %s' % {k: v['probe_bits_differing_between_node_states'] for k, v in lru.items()})
    breg = binding_regression()
    sha_us, ver_us = cost()
    zr, zw = z3_lemmas()
    log('z3 %s' % zr)
    H0, H1, H2, H3 = (part[h] for h in HOOKS)
    allstates = sorted(STATE_REACH)
    checks = {
        'draft_loaded': callable(getattr(P, 'RelayNode', None)) and callable(getattr(P, 'leaf_commit', None)),
        'prior_audit_present': PRIOR.exists(),
        'h0_zero_advantage': H0['max_pair_advantage'] == 0.0 and H0['restore_fails_for'] == [],
        'h1_leaks_exactly_already_have': H1['max_pair_advantage'] == 1.0 and H1['restore_fails_for'] == sorted(ALREADY_HAVE),
        'h2_leaks_already_have_and_missing_parent': H2['restore_fails_for'] == sorted(ALREADY_HAVE | {'missing_parent'}),
        'h3_reproduces_ap_f10': H3['restore_fails_for'] == sorted(s for s in allstates if s != 'unknown_valid'),
        'no_cross_peer_hits': all(v['cross_peer_hits'] == 0 for v in part.values()),
        'campaign_h0_zero': camp['H0_rp2c_at_deserialize']['membership_advantage'] == 0.0,
        'campaign_h1_exact_membership': camp['H1_after_already_have']['tpr'] == 1.0 and camp['H1_after_already_have']['fpr'] == 0.0,
        'lru_h0_state_independent_with_eviction': lru['H0_rp2c_at_deserialize']['probe_bits_differing_between_node_states'] == 0 and lru['H0_rp2c_at_deserialize']['hits_state_A'] < LRU_ROUNDS,
        'lru_h1_state_dependent': lru['H1_after_already_have']['probe_bits_differing_between_node_states'] > 0,
        'binding_regression': not breg['wrong_leaf_cached'] and not breg['wrong_length_cached'],
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    report = {
        'audit': 'Red-Team AP-F11 against SIT-BIP-0002 Annex P.1 R-P2b insert position (draft imported unchanged)',
        'draft_sha256': DRAFT_SHA,
        'pipeline_stages': STAGES, 'state_reach': STATE_REACH,
        'partition': part, 'membership_campaign': camp, 'lru_eviction_independence': lru,
        'binding_regression': breg,
        'cost_python_us': {'sha256_1312B_key': round(sha_us, 3),
                           'mldsa44_verify_liboqs_python': None if ver_us is None else round(ver_us, 2),
                           'sha_over_verify': None if not ver_us else round(sha_us / ver_us, 4)},
        'findings': {
            'AP-F11': 'R-P2b says on receipt without naming a pipeline position. Inserted after AlreadyHaveTx, the restore fails for %s, so a spy learns mempool/orphanage/recent-reject membership with TPR %.3f, FPR %.3f on one connection with no delay. This bypasses the getdata-announcement and UNCONDITIONAL_RELAY_DELAY protections Core uses against mempool probing.' % (H1['restore_fails_for'], camp['H1_after_already_have']['tpr'], camp['H1_after_already_have']['fpr']),
            'AP-F11b': 'Inserted after input lookup, the restore additionally reveals a missing parent (orphan state): fails for %s.' % H2['restore_fails_for'],
        },
        'required_rule_text': {
            'R-P2c': 'Perform the R-P2b insert immediately after deserializing a tx message, before AlreadyHaveTx, orphanage, recent-reject, recently-confirmed, mempool, input, policy or signature checks, and also for transactions whose wtxid the node already knows. Restoring an omitted key consults only the cache of the connection that sent the message. Whether a restore succeeds must be a function of that connection message stream alone.'
        },
        'still_open_on_annex_p': ['AP-F7 / R-P9 refetch through another peer: not rule text',
                                  'AP-F9 / R-P8b unsourced-elision penalty: not rule text',
                                  'AP-F10 / AP-F11 / R-P2c insert position: not rule text',
                                  'T-018: FUZZ_CLEAN label with safety_holds=false'],
        'z3': zr, 'z3_witness_state_pairs': zw, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Abstract model of the Core TX handler (dedup filter, input lookup, policy) driving the unchanged Annex P.1 RelayNode with per-connection 262,144 B LRU. Not run inside bitcoind. State mix is a stated workload assumption, not mainnet data. Timings are Python wrapper calls on one host.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: partition adv H0 %.3f H1 %.3f H2 %.3f H3 %.3f; membership adv H0 %.3f H1 %.3f H3 %.3f; LRU diff bits H0 %d H1 %d; sha/verify %s' % (
        report['status'], H0['max_pair_advantage'], H1['max_pair_advantage'], H2['max_pair_advantage'], H3['max_pair_advantage'],
        camp['H0_rp2c_at_deserialize']['membership_advantage'], camp['H1_after_already_have']['membership_advantage'],
        camp['H3_rp2_after_accept']['membership_advantage'],
        lru['H0_rp2c_at_deserialize']['probe_bits_differing_between_node_states'],
        lru['H1_after_already_have']['probe_bits_differing_between_node_states'],
        report['cost_python_us']['sha_over_verify']))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
