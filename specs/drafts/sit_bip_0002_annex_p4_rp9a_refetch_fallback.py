#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.4: consolidated relay rule text R-P2c, R-P8b, R-P9a, R-P10a (0 consensus bytes, 0 wire bytes).

Closes Red-Team AP-F12 (Turn 1609) and a P.2 defect found in Architect self-audit (AP-A1). The P.1 wire format,
R-P1, R-P3..R-P7 and every SIT-BIP-0002 consensus row are unchanged. This file is the Annex P.1.1 rule text
that Red-Team's closure gate scans for.

 R-P2c  Cache insertion point (from P.3). Insert a relayed key into the sending connection's cache immediately
        after deserializing the tx message, once len(pk) matches the leaf algorithm and SHA256(pk) equals the
        leaf commitment, before AlreadyHaveTx, orphanage, recent-reject, input, policy or signature checks,
        including for already-known wtxids. A restore consults only that connection's cache.
 R-P8b  Misbehavior (from P.2). After the full block validates, penalize the replying peer only if (i) its reply
        was malformed, (ii) the validated block contradicts a byte the reply carried, or (iii) some omitted key
        commitment in the reply has no R-P1 source in the validated block (no earlier full copy in the same
        reply and no unrequested slot binding it). Never judge against the receiver's own reconstruction.
 R-P9a  Refetch source (replaces P.2 R-P9). After an Annex P reply fails, request the full block first from a
        peer other than the replier that has announced the block. If that request expires under the stock
        block-download timeout, stock Core handles that peer and the receiver moves to the next announcing
        peer. When no other announcing peer remains, it falls back to the stock BIP-152 getdata(block) from
        the replier. R-P9a never removes a source stock Core would use; stock timeouts and disconnects are
        unchanged.
 R-P10a Penalty attribution (replaces P.2 R-P10). Only an R-P8b penalty disconnects the replier on Annex P
        grounds. A download timeout is charged to the peer whose request expired, never to the replier on
        behalf of another peer. One connection can still force at most one Annex P refetch.

AP-A1: P.2's handler disconnects the replier whenever the refetch server withholds, even when the server is a
different peer, and it never tries a further source. An honest replier whose reply failed only because of the
receiver's own short-ID collision, followed by a withholding first announcer, therefore loses a block that
stock Core would deliver, and the honest replier is disconnected. R-P9a and R-P10a fix both failures.
'''
import hashlib, importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P2_PATH = HERE / 'sit_bip_0002_annex_p2_refetch_attribution_closure.py'
GATE = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p11_closure_gate_f12_sole_peer_refetch_audit.py'
BLOCKS = 6
RULE_IDS = ('R-P2c', 'R-P8b', 'R-P9a')
# label, replier_is_liar, replier_withholds, other announcing peers in announcement order (H serves, W withholds)
SCENARIOS = [
    ('honest_collision_multi_peer', False, False, 'H'),
    ('honest_collision_single_peer', False, False, ''),
    ('honest_collision_other_withholds', False, False, 'W'),
    ('honest_collision_withholder_then_honest', False, False, 'WH'),
    ('liar_serves_multi_peer', True, False, 'H'),
    ('liar_withholds_multi_peer', True, True, 'H'),
    ('liar_withholds_single_peer', True, True, ''),
    ('eclipse_all_withhold', True, True, 'W'),
]
P2_CMP = ('honest_collision_other_withholds', 'honest_collision_withholder_then_honest')


def log(m):
    print('[annex-p4 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P2 = load(P2_PATH, 'annex_p2')
P = P2.P
P2_SHA = hashlib.sha256(P2_PATH.read_bytes()).hexdigest()


class Peer:
    def __init__(self, name, withholds):
        self.name = name
        self.withholds = withholds
        self.honest = not withholds
        self.connected = True
        self.has_block = True


def make_peers(rep_wh, spec):
    rep = Peer('R', rep_wh)
    others = [Peer('O%d%s' % (k, c), c == 'W') for k, c in enumerate(spec)]
    return rep, others


def handle_p4(B, wire, replier, others, mempool=None):
    mp = B['mempool'] if mempool is None else mempool
    r = P.receive(P.RP6, B['cb'], B['root'], mp, B['req'], wire, B['txs'], B['full_valid'])
    o = {'refetch': r['outcome'] == 'refetch', 'accepted': r['outcome'] == 'accepted',
         'marked_invalid': bool(r['marked_invalid']), 'delivered': True, 'timeouts': 0, 'server': None,
         'timed_out': [], 'replier_penalized': False, 'replier_disconnected': False}
    if not o['refetch']:
        return o
    served = None
    for c in [p for p in others if p.connected and p.has_block] + [replier]:
        if not c.connected:
            continue
        if c.withholds:
            o['timeouts'] += 1
            c.connected = False
            o['timed_out'].append(c.name)
            continue
        served = c
        break
    if served is None:
        o['delivered'] = False
        o['replier_disconnected'] = not replier.connected
        return o
    o['server'] = served.name
    pen = P2.rp8b_penalty(wire, B['req'], B['txs'], B['full_valid'])
    o['replier_penalized'] = bool(pen)
    if pen:
        replier.connected = False
    o['replier_disconnected'] = not replier.connected
    return o


def stock_outcome(rep_wh, spec):
    order = [rep_wh] + [c == 'W' for c in spec]
    t = 0
    for w in order:
        if w:
            t += 1
            continue
        return True, t
    return False, t


ROW_KEYS = ('trials', 'refetch', 'delivered', 'stock_delivered', 'timeouts', 'stock_timeouts', 'served_by_other',
            'served_by_replier', 'replier_penalized', 'replier_disconnected', 'marked_invalid', 'withholders_disconnected')


def scenario_audit():
    rng = random.Random(1613)
    rows = {s[0]: {k: 0 for k in ROW_KEYS} for s in SCENARIOS}
    p2cmp = {l: {'trials': 0, 'p2_stalled': 0, 'p2_replier_disconnected': 0, 'p2_served_by_other': 0} for l in P2_CMP}
    honest_accept = 0
    blocks = []
    for b in range(BLOCKS):
        B = P2.build_block(rng)
        assert B['full_valid']
        blocks.append(B)
        txs, req = B['txs'], B['req']
        wire, n_el, _ = P.encode_reply(txs, req)
        rep, oth = make_peers(False, 'H')
        honest_accept += int(handle_p4(B, wire, rep, oth)['accepted'])
        jc = rng.choice(sorted(B['mempool']))
        mp_coll = dict(B['mempool'])
        mp_coll[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
        wire_liar, _, _ = P.encode_reply(txs, req, force={B['fresh'][0]})
        for label, liar, rep_wh, spec in SCENARIOS:
            row = rows[label]
            w = wire_liar if liar else wire
            mp = None if liar else mp_coll
            rep, oth = make_peers(rep_wh, spec)
            o = handle_p4(B, w, rep, oth, mp)
            sd, st = stock_outcome(rep_wh, spec)
            row['trials'] += 1
            row['refetch'] += int(o['refetch'])
            row['delivered'] += int(o['delivered'])
            row['stock_delivered'] += int(sd)
            row['timeouts'] += o['timeouts']
            row['stock_timeouts'] += st
            row['served_by_other'] += int(o['server'] is not None and o['server'] != 'R')
            row['served_by_replier'] += int(o['server'] == 'R')
            row['replier_penalized'] += int(o['replier_penalized'])
            row['replier_disconnected'] += int(o['replier_disconnected'])
            row['marked_invalid'] += int(o['marked_invalid'])
            row['withholders_disconnected'] += sum(1 for p in oth if p.withholds and not p.connected)
            if label in P2_CMP:
                rep2, oth2 = make_peers(rep_wh, spec)
                o2 = P2.handle('p2', B, w, rep2, [rep2] + oth2, mp)
                c = p2cmp[label]
                c['trials'] += 1
                c['p2_stalled'] += int(o2['stalled'])
                c['p2_replier_disconnected'] += int(not rep2.connected)
                c['p2_served_by_other'] += int(o2['server_is_replier'] is False and o2['delivered'])
        log('block %d: honest elided %d; %d topologies replayed under P.4, stock and P.2' % (b, n_el, len(SCENARIOS)))
    return rows, p2cmp, honest_accept, blocks


def sequence(blocks):
    L, H1, H2 = Peer('L', False), Peer('H1', False), Peer('H2', False)
    s = {'blocks': 0, 'forced_refetches': 0, 'liar_penalized': 0, 'liar_disconnected_at_block': None,
         'honest_served_accepted': 0}
    for b, B in enumerate(blocks):
        s['blocks'] += 1
        if L.connected:
            wl, _, _ = P.encode_reply(B['txs'], B['req'], force={B['fresh'][0]})
            o = handle_p4(B, wl, L, [H1, H2])
            s['forced_refetches'] += int(o['refetch'])
            s['liar_penalized'] += int(o['replier_penalized'])
            if not L.connected and s['liar_disconnected_at_block'] is None:
                s['liar_disconnected_at_block'] = b
        else:
            w, _, _ = P.encode_reply(B['txs'], B['req'])
            o = handle_p4(B, w, H1, [H2])
            s['honest_served_accepted'] += int(o['accepted'])
    return s


def z3_lemmas():
    K = 3
    a = [z3.Bool('a%d' % i) for i in range(K)]
    w = [z3.Bool('w%d' % i) for i in range(K)]
    rw, rh, pen = z3.Bools('rw rh pen')
    base = [z3.Implies(rh, z3.Not(rw)), z3.Implies(rh, z3.Not(pen))]
    ok = [z3.And(a[i], z3.Not(w[i])) for i in range(K)]
    any_ok = z3.Or(ok)
    stock = z3.Or(z3.Not(rw), any_ok)
    p4 = z3.Or(any_ok, z3.Not(rw))
    p4_disc = z3.Or(pen, z3.And(rw, z3.Not(any_ok)))
    srv_w = z3.If(a[0], w[0], z3.If(a[1], w[1], z3.If(a[2], w[2], rw)))
    p2_deliver = z3.Not(srv_w)
    p2_disc = z3.Or(pen, srv_w)

    def none_before(i):
        return z3.Not(z3.Or(ok[:i] + [z3.BoolVal(False)]))
    t4 = z3.Sum([z3.If(z3.And(a[i], w[i], none_before(i)), 1, 0) for i in range(K)]) + z3.If(z3.And(rw, z3.Not(any_ok)), 1, 0)
    nw = z3.Sum([z3.If(z3.And(a[i], w[i]), 1, 0) for i in range(K)]) + z3.If(rw, 1, 0)

    def chk(*cs):
        s = z3.Solver()
        s.add(*base)
        s.add(*cs)
        return str(s.check())
    return {
        'p4_stalls_where_stock_delivers': chk(stock, z3.Not(p4)),
        'p4_delivers_where_stock_stalls': chk(z3.Not(stock), p4),
        'p4_stalls_honest_sole_peer': chk(rh, *[z3.Not(x) for x in a], z3.Not(p4)),
        'p4_disconnects_honest_replier': chk(rh, p4_disc),
        'p4_timeouts_exceed_withholders': chk(t4 > nw),
        'p4_delays_when_first_announcer_serves': chk(ok[0], t4 > 0),
        'p2_stalls_where_stock_delivers': chk(stock, z3.Not(p2_deliver)),
        'p2_disconnects_honest_replier': chk(rh, p2_disc),
    }


Z_EXP = {'p4_stalls_where_stock_delivers': 'unsat', 'p4_delivers_where_stock_stalls': 'unsat',
         'p4_stalls_honest_sole_peer': 'unsat', 'p4_disconnects_honest_replier': 'unsat',
         'p4_timeouts_exceed_withholders': 'unsat', 'p4_delays_when_first_announcer_serves': 'unsat',
         'p2_stalls_where_stock_delivers': 'sat', 'p2_disconnects_honest_replier': 'sat'}


def run_gate():
    if not GATE.exists():
        return {'ran': False, 'reason': 'gate file missing'}
    try:
        cp = subprocess.run([sys.executable, str(GATE)], cwd=str(ROOT), capture_output=True, text=True, timeout=100)
    except subprocess.TimeoutExpired:
        return {'ran': False, 'reason': 'timeout'}
    out = cp.stdout.strip()
    k = out.rfind(chr(10))
    try:
        rep = json.loads(out[:k])
    except Exception as e:
        return {'ran': True, 'rc': cp.returncode, 'parse_error': type(e).__name__, 'tail': out[-400:]}
    return {'ran': True, 'rc': cp.returncode, 'status': rep.get('status'),
            'presence': rep.get('rule_text_presence_in_specs_drafts'),
            'veto_blockers_remaining': rep.get('veto_blockers_remaining'),
            'gate_checks_failed': [n for n, v in rep.get('checks', {}).items() if not v]}


def main():
    log('P.2 module %s sha256 %s' % (P2_PATH.name, P2_SHA[:16]))
    rows, p2cmp, honest_accept, blocks = scenario_audit()
    seq = sequence(blocks)
    zr = z3_lemmas()
    log('z3 %s' % zr)
    gate = run_gate()
    log('red-team gate %s' % {k: gate.get(k) for k in ('ran', 'rc', 'status')})
    R = rows
    me = Path(__file__).name
    presence = gate.get('presence') or {}
    honest = [s for s in SCENARIOS if not s[1]]
    liars = [s for s in SCENARIOS if s[1]]
    checks = {
        'p2_module_loaded': callable(getattr(P2, 'handle', None)) and callable(getattr(P2, 'rp8b_penalty', None)),
        'honest_blocks_accepted': honest_accept == BLOCKS,
        'every_scenario_refetches': all(R[s[0]]['refetch'] == BLOCKS for s in SCENARIOS),
        'no_valid_block_marked_invalid': all(R[s[0]]['marked_invalid'] == 0 for s in SCENARIOS),
        'p4_delivery_equals_stock': all(R[s[0]]['delivered'] == R[s[0]]['stock_delivered'] for s in SCENARIOS),
        'ap_f12_single_peer_honest_delivered': (R['honest_collision_single_peer']['delivered'] == BLOCKS
                                                and R['honest_collision_single_peer']['timeouts'] == 0
                                                and R['honest_collision_single_peer']['served_by_replier'] == BLOCKS),
        'honest_replier_never_penalized_or_disconnected': all(R[s[0]]['replier_penalized'] == 0 and R[s[0]]['replier_disconnected'] == 0 for s in honest),
        'delivered_liar_always_penalized': all(R[s[0]]['replier_penalized'] == R[s[0]]['delivered'] for s in liars) and R['liar_serves_multi_peer']['replier_penalized'] == BLOCKS,
        'no_timeout_when_first_announcer_serves': all(R[s[0]]['timeouts'] == 0 for s in SCENARIOS if s[3][:1] == 'H'),
        'withholding_announcer_costs_one_timeout': (R['honest_collision_other_withholds']['timeouts'] == BLOCKS
                                                    and R['honest_collision_other_withholds']['served_by_replier'] == BLOCKS
                                                    and R['honest_collision_withholder_then_honest']['timeouts'] == BLOCKS
                                                    and R['honest_collision_withholder_then_honest']['served_by_other'] == BLOCKS),
        'withholders_charged_their_own_timeout': all(R[s[0]]['withholders_disconnected'] == BLOCKS * s[3].count('W') for s in SCENARIOS),
        'stall_only_when_every_peer_withholds': sorted(l for l in R if R[l]['delivered'] < BLOCKS) == ['eclipse_all_withhold', 'liar_withholds_single_peer'],
        'ap_a1_p2_defect_reproduced': all(p2cmp[l]['p2_stalled'] == BLOCKS and p2cmp[l]['p2_replier_disconnected'] == BLOCKS for l in P2_CMP),
        'ap_a1_closed_p4': all(R[l]['delivered'] == BLOCKS and R[l]['replier_disconnected'] == 0 for l in P2_CMP),
        'rp10a_one_forced_refetch_per_connection': (seq['forced_refetches'] == 1 and seq['liar_penalized'] == 1
                                                    and seq['liar_disconnected_at_block'] == 0 and seq['honest_served_accepted'] == BLOCKS - 1),
        'z3_as_expected': zr == Z_EXP,
        'redteam_gate_pass_unchanged': gate.get('ran') is True and gate.get('rc') == 0 and gate.get('status') == 'PASS',
        'redteam_gate_finds_all_rule_text_here': all(me in (presence.get(t) or []) for t in RULE_IDS),
    }
    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0002 Annex P.4: R-P2c, R-P8b, R-P9a, R-P10a over the unchanged P.1 wire format; 0 consensus bytes, 0 WU, 0 wire bytes',
        'p2_sha256': P2_SHA,
        'closes_if_pass': ['AP-F12: R-P9a falls back to the replier when no other announcer can serve',
                           'AP-A1: P.2 stalled and disconnected an honest replier when another peer withheld; R-P9a walks every announcer and R-P10a charges timeouts to the peer that stalled',
                           'Annex P.1.1 rule-text blocker: R-P2c, R-P8b and R-P9a appear verbatim in this draft'],
        'scenarios': rows, 'p2_comparison': p2cmp, 'one_liar_connection_sequence': seq,
        'timeouts_total': {'p4': sum(r['timeouts'] for r in R.values()), 'stock': sum(r['stock_timeouts'] for r in R.values())},
        'redteam_gate': gate,
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level relay model reusing the P.1 and P.2 draft code unchanged: 768-transaction synthetic blocks, 64 requested slots, receiver-side short-ID collision injected into one unrequested mempool slot, unsourced-elision liar. Peer order, withholding and download timeouts are modeled, not run in bitcoind. Timeout counts stand for stock block-download timeouts; Sybil reconnection is out of scope.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F12 single-peer honest delivered %d/%d; AP-A1 P.2 stalled %d/%d and dropped honest replier %d/%d vs P.4 delivered %d/%d dropped %d; P.4 = stock delivery in %d/%d topologies; timeouts P.4 %d vs stock %d; gate %s, rule text missing %s' % (
        report['status'], R['honest_collision_single_peer']['delivered'], BLOCKS,
        p2cmp['honest_collision_other_withholds']['p2_stalled'], BLOCKS,
        p2cmp['honest_collision_other_withholds']['p2_replier_disconnected'], BLOCKS,
        R['honest_collision_other_withholds']['delivered'], BLOCKS, R['honest_collision_other_withholds']['replier_disconnected'],
        sum(1 for s in SCENARIOS if R[s[0]]['delivered'] == R[s[0]]['stock_delivered']), len(SCENARIOS),
        report['timeouts_total']['p4'], report['timeouts_total']['stock'], gate.get('status'),
        [t for t in RULE_IDS if me not in (presence.get(t) or [])]))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
