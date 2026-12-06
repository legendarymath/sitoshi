#!/usr/bin/env python3
'''Red-Team closure gate for SIT-BIP-0002 Annex P.1 -> P.1.1, plus new finding AP-F12.

Part A (AP-F12, new). Turn 1602 proposed R-P9: after an Annex P.1 reply fails, fetch the full block
through at least one peer OTHER than the peer whose reply failed. Taken literally, this rule has no
answer when the node has only one peer (-connect=<home node>, one outbound peer behind a firewall, or
a node during start-up). A reply can fail with no lie at all when the receiver's own 48-bit BIP-152
short ID matches the wrong mempool transaction (AP-F8). Literal R-P9 then leaves the single-peer node
with no permitted source for a valid block. Stock Core would simply getdata the block from that peer.
Fix R-P9a: request the full block from another peer that has announced it. If there is none, use the
stock fallback to the same peer. R-P9 must never remove a source that stock Core would use.

Part B (closure gate). Reruns the AP-F9/F10 and AP-F11 audits, imported unchanged, against the
unchanged Annex P.1 draft. It checks that each attack still reproduces on literal P.1 and is closed by
the hardened receiver (R-P2c + R-P8b + R-P9a). It then scans specs/drafts for the rule identifiers.
The veto can lift only after all three appear in the draft text.

Part C (T-018). Attempts a static TEXT fetch of the two T-018 community sources (shards 1065, 1053),
hashes them and extracts lines mentioning safety_holds, max_ratio, pinning, violations or the verdict.
Nothing fetched is executed. A failed network fetch does not affect PASS.
'''
import hashlib, importlib.util, json, random, re, sys, time, urllib.request
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
DRAFTS = ROOT / 'specs' / 'drafts'
DRAFT = DRAFTS / 'sit_bip_0002_annex_p1_commitment_addressed_elision.py'
F9_PATH = RT / 'sit_bip_0002_annex_p1_f9_f10_forced_refetch_oracle_audit.py'
F11_PATH = RT / 'sit_bip_0002_annex_p1_f11_rp2b_hook_order_dedup_oracle_audit.py'
BLOCKS = 6
N_FRESH = 8
BLOCK_TXS_RATE = 4000
MEMPOOL_TXS_RATE = 300000
BLOCKS_PER_YEAR = 52560
RULE_IDS = ['R-P2c', 'R-P8b', 'R-P9a']
T018_SRC = {1065: ('1cd1c51b-459b-4c3a-8cdf-31c784c42a17', '650b86b0ff26'),
            1053: ('b74ef52c-235f-490f-a2fc-5756ee76a7db', 'a0dd83ad63b4')}
POLICIES = ('stock_full_block_fallback', 'p1_same_peer', 'rp9_literal', 'rp9a')
# (label, replier_is_liar, sole_peer, replier_withholds, other_peers_honest)
SCENARIOS = [
    ('honest_collision_multi_peer', False, False, False, True),
    ('honest_collision_single_peer', False, True, False, False),
    ('liar_serves_multi_peer', True, False, False, True),
    ('liar_withholds_multi_peer', True, False, True, True),
    ('liar_withholds_single_peer', True, True, True, False),
    ('eclipse_all_peers_withhold', True, False, True, False),
]
Z_EXP = {'rp9_literal_stalls_honest_sole_peer': 'sat',
         'rp9a_stalls_where_stock_delivers': 'unsat',
         'rp9a_stalls_honest_sole_peer': 'unsat',
         'rp9a_stalls_with_honest_other_peer': 'unsat',
         'p1_same_peer_withholder_delays_with_honest_other': 'sat',
         'rp9a_delays_with_honest_other': 'unsat'}


def log(m):
    print('[rt-p11gate %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


F9 = load(F9_PATH, 'rt_apf9_f10')
F11 = load(F11_PATH, 'rt_apf11')
P = F9.P
DRAFT_SHA = hashlib.sha256(DRAFT.read_bytes()).hexdigest()


def refetch_outcome(policy, sole, rep_withholds, oth_honest):
    other_ok = (not sole) and oth_honest
    rep_ok = not rep_withholds
    if policy in ('stock_full_block_fallback', 'p1_same_peer'):
        if rep_ok:
            return 'immediate'
        return 'after_stock_timeout' if other_ok else 'never'
    if policy == 'rp9_literal':
        if sole:
            return 'never'
        return 'immediate' if oth_honest else 'never'
    if policy == 'rp9a':
        if not sole:
            if oth_honest:
                return 'immediate'
            return 'after_stock_timeout' if rep_ok else 'never'
        return 'immediate' if rep_ok else 'never'
    raise ValueError(policy)


def sole_peer_audit():
    rng = random.Random(1607)
    grid = {s[0]: {p: {'immediate': 0, 'after_stock_timeout': 0, 'never': 0} for p in POLICIES} for s in SCENARIOS}
    pen = {s[0]: {'triggers_refetch': 0, 'p1_penalized': 0, 'rp8b_penalized_when_delivered_rp9a': 0, 'delivered_rp9a': 0}
           for s in SCENARIOS}
    honest_accept = 0
    for b in range(BLOCKS):
        req = sorted(rng.sample(range(P.N_TX), P.N_MISS))
        cb, txs, root, fresh = F9.build_block(rng, req, N_FRESH)
        reqset = set(req)
        mempool = {j: txs[j] for j in range(P.N_TX) if j not in reqset}
        full_valid = P.txid_root_ok(cb, txs, root) and P.witness_commitment_ok(cb, txs)
        assert full_valid
        wire, _, _ = P.encode_reply(txs, req)
        honest_accept += int(P.receive(P.RP6, cb, root, mempool, req, wire, txs, full_valid)['outcome'] == 'accepted')
        jc = rng.choice(sorted(mempool))
        mp_coll = dict(mempool)
        mp_coll[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
        wire_liar, _, _ = P.encode_reply(txs, req, force={fresh[0]})
        for label, liar, sole, wh, oth in SCENARIOS:
            if liar:
                r = P.receive(P.RP6, cb, root, mempool, req, wire_liar, txs, full_valid)
                hp = F9.hardened_penalty(wire_liar, req, txs, full_valid)
            else:
                r = P.receive(P.RP6, cb, root, mp_coll, req, wire, txs, full_valid)
                hp = F9.hardened_penalty(wire, req, txs, full_valid)
            row = pen[label]
            row['triggers_refetch'] += int(r['outcome'] == 'refetch')
            row['p1_penalized'] += int(r['penalized'])
            for pol in POLICIES:
                grid[label][pol][refetch_outcome(pol, sole, wh, oth)] += 1
            delivered = refetch_outcome('rp9a', sole, wh, oth) != 'never'
            row['delivered_rp9a'] += int(delivered)
            row['rp8b_penalized_when_delivered_rp9a'] += int(delivered and hp)
        log('block %d: honest accepted, collision and liar replies both refetch' % b)
    return grid, pen, honest_accept


def z3_lemmas():
    sole, rep_honest, rep_withhold, oth_honest = z3.Bools('sole rep_honest rep_withhold oth_honest')
    other = z3.And(z3.Not(sole), oth_honest)
    rep_ok = z3.Not(rep_withhold)
    stock = z3.Or(rep_ok, other)
    rp9_lit = other
    rp9a = z3.Or(other, rep_ok)
    p1_immediate = rep_ok
    rp9a_immediate = z3.If(z3.Not(sole), z3.Or(oth_honest, z3.BoolVal(False)), rep_ok)
    base = [z3.Implies(rep_honest, z3.Not(rep_withhold))]

    def chk(*cs):
        s = z3.Solver()
        s.add(*base)
        s.add(*cs)
        return str(s.check())
    return {
        'rp9_literal_stalls_honest_sole_peer': chk(sole, rep_honest, z3.Not(rp9_lit)),
        'rp9a_stalls_where_stock_delivers': chk(stock, z3.Not(rp9a)),
        'rp9a_stalls_honest_sole_peer': chk(sole, rep_honest, z3.Not(rp9a)),
        'rp9a_stalls_with_honest_other_peer': chk(z3.Not(sole), oth_honest, z3.Not(rp9a)),
        'p1_same_peer_withholder_delays_with_honest_other': chk(z3.Not(sole), oth_honest, rep_withhold, z3.Not(p1_immediate)),
        'rp9a_delays_with_honest_other': chk(z3.Not(sole), oth_honest, z3.Not(rp9a_immediate)),
    }


def rule_text_presence():
    files = sorted(DRAFTS.glob('sit_bip_0002_annex_p*.py'))
    texts = {f.name: f.read_text(errors='replace') for f in files}
    return {t: sorted(n for n, x in texts.items() if t in x) for t in RULE_IDS}, sorted(texts)


def fetch_t018():
    out = {}
    pat = re.compile(r'safety_holds|max_ratio|pinning|violation|FUZZ_CLEAN|verdict|mean_ratio')
    for shard, (uid, digest_sha) in T018_SRC.items():
        url = ('https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/'
               'community/verified/T-018/%s.py' % uid)
        try:
            req = urllib.request.Request(url, headers={'User-Agent': 'sitoshi-redteam-static-audit'})
            with urllib.request.urlopen(req, timeout=8) as r:
                src = r.read(400000)
            txt = src.decode('utf-8', 'replace')
            lines = [[i + 1, l.strip()[:180]] for i, l in enumerate(txt.splitlines()) if pat.search(l)]
            sha = hashlib.sha256(src).hexdigest()
            out[shard] = {'fetched': True, 'executed': False, 'bytes': len(src), 'sha256': sha,
                          'digest_sha_prefix': digest_sha, 'sha_prefix_matches_digest': sha.startswith(digest_sha),
                          'predicate_lines': lines[:40]}
        except Exception as e:
            out[shard] = {'fetched': False, 'executed': False, 'error': type(e).__name__}
    return out


def main():
    log('draft %s sha256 %s' % (DRAFT.name, DRAFT_SHA[:16]))
    grid, pen, honest_accept = sole_peer_audit()
    zr = z3_lemmas()
    log('z3 %s' % zr)
    hon9, rows9, stall9, _ = F9.block_audit()
    orc = F9.acceptance_oracle()
    part11 = F11.partition()
    camp11 = F11.campaign()
    log('regressions rerun: F9 liar rows %d, F11 H0 adv %.3f' % (rows9['liar_unsourced_elision']['trials'],
                                                                  part11['H0_rp2c_at_deserialize']['max_pair_advantage']))
    presence, draft_files = rule_text_presence()
    t018 = fetch_t018()
    log('t018 fetch %s' % {k: v['fetched'] for k, v in t018.items()})
    coll_per_block = BLOCK_TXS_RATE * MEMPOOL_TXS_RATE / 2 ** 48
    coll_per_year = coll_per_block * BLOCKS_PER_YEAR

    def never_set(pol):
        return sorted(l for l in grid if grid[l][pol]['never'] > 0)
    L9 = rows9['liar_unsourced_elision']
    n9 = L9['trials']
    checks = {
        'draft_loaded': callable(getattr(P, 'receive', None)),
        'honest_blocks_accepted': honest_accept == BLOCKS,
        'every_scenario_triggers_refetch': all(v['triggers_refetch'] == BLOCKS for v in pen.values()),
        'ap_f12_rp9_literal_stalls_honest_single_peer': grid['honest_collision_single_peer']['rp9_literal']['never'] == BLOCKS,
        'stock_delivers_honest_single_peer': grid['honest_collision_single_peer']['stock_full_block_fallback']['immediate'] == BLOCKS,
        'rp9a_delivers_honest_single_peer': grid['honest_collision_single_peer']['rp9a']['immediate'] == BLOCKS,
        'rp9a_never_subset_of_stock_never': set(never_set('rp9a')) <= set(never_set('stock_full_block_fallback')),
        'rp9_literal_never_not_subset_of_stock': not set(never_set('rp9_literal')) <= set(never_set('stock_full_block_fallback')),
        'rp9a_immediate_with_honest_other': all(grid[l]['rp9a']['immediate'] == BLOCKS for l, _, s, _, o in SCENARIOS if not s and o),
        'p1_same_peer_withholder_delays': grid['liar_withholds_multi_peer']['p1_same_peer']['after_stock_timeout'] == BLOCKS,
        'rp8b_zero_honest_penalties': all(pen[l]['rp8b_penalized_when_delivered_rp9a'] == 0 for l, liar, *_ in SCENARIOS if not liar),
        'rp8b_penalizes_every_delivered_liar': all(pen[l]['rp8b_penalized_when_delivered_rp9a'] == pen[l]['delivered_rp9a'] for l, liar, *_ in SCENARIOS if liar),
        'p1_never_penalizes_unsourced_liar': all(pen[l]['p1_penalized'] == 0 for l, liar, *_ in SCENARIOS if liar),
        'regression_ap_f9_rp8b': n9 > 0 and L9['p1_penalized'] == 0 and L9['hardened_penalized'] == n9,
        'regression_ap_f7_rp9': stall9['same_peer_stalls'] == n9 and stall9['rp9_stalls'] == 0,
        'regression_ap_f10': orc['rp2_accept_gated']['advantage'] == 1.0 and orc['rp2b_binding_only']['advantage'] == 0.0,
        'regression_ap_f11_rp2c': part11['H0_rp2c_at_deserialize']['max_pair_advantage'] == 0.0 and camp11['H0_rp2c_at_deserialize']['membership_advantage'] == 0.0 and camp11['H1_after_already_have']['membership_advantage'] == 1.0,
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    missing = [t for t, f in presence.items() if not f]
    report = {
        'audit': 'Red-Team Annex P.1 -> P.1.1 closure gate and AP-F12 (sole-peer refetch liveness); draft imported unchanged',
        'draft_sha256': DRAFT_SHA,
        'ap_f12': {'refetch_outcomes': grid, 'penalties': pen,
                   'never_scenarios': {p: never_set(p) for p in POLICIES},
                   'receiver_collision_rate_per_block': coll_per_block,
                   'receiver_collisions_per_node_year': round(coll_per_year, 4),
                   'rate_inputs': {'block_txs': BLOCK_TXS_RATE, 'mempool_txs': MEMPOOL_TXS_RATE, 'shortid_bits': 48}},
        'regressions': {'ap_f9_liar_rows': L9, 'ap_f7_refetch': stall9, 'ap_f10_oracle': orc,
                        'ap_f11_partition_adv': {k: v['max_pair_advantage'] for k, v in part11.items()},
                        'ap_f11_campaign_adv': {k: v['membership_advantage'] for k, v in camp11.items()},
                        'honest_f9': hon9},
        'findings': {
            'AP-F12': ('Literal R-P9 (Turn 1602) forbids refetching from the peer whose reply failed. On a single-peer node an honest '
                       'reply that fails from a receiver-side short-ID collision leaves no permitted source: %d/%d valid blocks never '
                       'delivered under literal R-P9, %d/%d delivered immediately under stock fallback. Rate %.3g per block, '
                       '%.3f per single-peer node-year, each an indefinite stall.' % (
                           grid['honest_collision_single_peer']['rp9_literal']['never'], BLOCKS,
                           grid['honest_collision_single_peer']['stock_full_block_fallback']['immediate'], BLOCKS,
                           coll_per_block, coll_per_year)),
        },
        'required_rule_text_annex_p11': {
            'R-P2c': 'Insert a relayed key into the sending connection\'s cache immediately after deserializing the tx message, once len(pk) matches the leaf algorithm and SHA256(pk) equals the leaf commitment, before AlreadyHaveTx, orphanage, recent-reject, input, policy or signature checks, including for already-known wtxids. A restore consults only that connection\'s cache.',
            'R-P8b': 'After the full block validates, penalize the replying peer only if (i) the validated block contradicts a byte the reply carried, or (ii) some omitted key commitment in the reply has no R-P1 source in the validated block (no earlier full copy in the same reply and no unrequested slot binding it). Never judge against the receiver\'s own reconstruction.',
            'R-P9a': 'After an Annex P.1 reply fails, request the full block first from a peer other than the replier that has announced the block. If no such peer exists, fall back to the stock BIP-152 getdata(block) from the replier. R-P9a must never remove a source stock Core would use; stock block-download timeouts and disconnects are unchanged.',
        },
        'rule_text_presence_in_specs_drafts': presence, 'annex_p_draft_files_scanned': draft_files,
        'veto_blockers_remaining': ['Annex P.1 rule text missing: %s' % t for t in missing] +
                                   ['T-018: FUZZ_CLEAN label with safety_holds=false; predicate not yet stated in repo'],
        'veto_lift_condition': 'Architect publishes R-P2c, R-P8b and R-P9a verbatim (or stricter) in the Annex P.1.1 draft, and this gate, rerun unchanged, reports all three present and status PASS.',
        't018_static_source_audit': t018,
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level relay model reusing the Annex P.1 draft and the Turn 1602/1606 audits unchanged. Peer topology, withholding and timeouts are modeled, not run in bitcoind. Collision rate uses stated block and mempool sizes, not measured traffic. T-018 sources are fetched as text only and never executed.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F12 literal R-P9 honest single-peer never %d/%d, stock immediate %d/%d, R-P9a immediate %d/%d; R-P9a never %s vs stock never %s; collisions %.3f/node-yr; regressions F9 %d/%d F11 H0 %.3f; rule text missing %s; T-018 fetched %s' % (
        report['status'], grid['honest_collision_single_peer']['rp9_literal']['never'], BLOCKS,
        grid['honest_collision_single_peer']['stock_full_block_fallback']['immediate'], BLOCKS,
        grid['honest_collision_single_peer']['rp9a']['immediate'], BLOCKS,
        never_set('rp9a'), never_set('stock_full_block_fallback'), coll_per_year,
        L9['hardened_penalized'], n9, part11['H0_rp2c_at_deserialize']['max_pair_advantage'], missing,
        {k: v['fetched'] for k, v in t018.items()}))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
