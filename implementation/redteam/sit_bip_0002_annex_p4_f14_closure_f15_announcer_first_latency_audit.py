#!/usr/bin/env python3
'''Red-Team closure gate for SIT-BIP-0002 Annex P.4 (Turn 1616), imported unchanged.

1. AP-F14 (Turn 1617) replayed on P.4 handle_p4: an honest replier must not be disconnected and a block must
   not stall when the first other announcer withholds but a third peer, or the replier, can serve.
2. AP-F15 (new, non-blocking): stock Bitcoin Core answers a failed compact-block reconstruction
   (READ_STATUS_FAILED) with getdata(block) to the SAME peer. R-P9a reverses that order and asks every other
   announcer first. Delivery equals stock, latency does not: behind an honest replier whose reply failed on the
   receiver's own short-ID collision, each withholding announcer queued ahead costs one stock block-download
   timeout that stock Core never pays. P.4 beats stock only when the replier itself withholds, so neither order
   dominates. R-P9c: send getdata(block) to the replier and the first other announcer at once, accept the first
   valid block, then walk the remaining announcers in order. Never slower than stock or P.4, same delivery as
   stock, at most one duplicate full block per failed reply.
3. AP-F13 (Turn 1617, blocking): scans specs/drafts for R-P2d / R-P11 / getpqkey rule text.

Timeout unit: Core BLOCK_DOWNLOAD_TIMEOUT_BASE = 1.0 x 600 s target spacing; the +0.5 per extra downloading
peer term is ignored, so seconds are lower bounds. Byte-level relay model, not run inside bitcoind.
'''
import hashlib, importlib.util, itertools, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
P4_PATH = DRAFTS / 'sit_bip_0002_annex_p4_rp9a_refetch_fallback.py'
F1314_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p2_f13_f14_tx_cache_desync_refetch_timeout_audit.py'
BLOCKS = 6
MAX_OTHERS = 3
TIMEOUT_S = 600
FULL_BLOCK_B = 3040710
COLLISION_PER_BLOCK = 4000 * 300000 / 2 ** 48
KINDS = ('honest', 'liar_serves', 'liar_withholds')
TOPOS = [(k, ''.join(s)) for k in KINDS for n in range(MAX_OTHERS + 1) for s in itertools.product('HW', repeat=n)]
SCAN_TOKENS = ('R-P2d', 'R-P11', 'getpqkey', 'R-P9b', 'R-P9c')


def log(m):
    print('[rt-p4f15 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P4 = load(P4_PATH, 'annex_p4_under_audit')
P2 = P4.P2
P = P4.P
P4_SRC = P4_PATH.read_bytes()
P4_SHA = hashlib.sha256(P4_SRC).hexdigest()


# ------------------------------------------------------------ order models (timeouts = sequential timeout periods)

def seq_timeouts(ws):
    t = 0
    for w in ws:
        if w:
            t += 1
            continue
        return True, t
    return False, t


def model_stock(rep_wh, spec):
    return seq_timeouts([rep_wh] + [c == 'W' for c in spec])


def model_p4(rep_wh, spec):
    return seq_timeouts([c == 'W' for c in spec] + [rep_wh])


def model_rp9c(rep_wh, spec):
    oth = [c == 'W' for c in spec]
    if not oth:
        return seq_timeouts([rep_wh])
    if not rep_wh or not oth[0]:
        return True, 0
    d, t = seq_timeouts(oth[1:])
    return d, 1 + t


# ------------------------------------------------------------ R-P9c reference handler (same receive/penalty as P.4)

def handle_rp9c(B, wire, replier, others, mempool=None):
    mp = B['mempool'] if mempool is None else mempool
    r = P.receive(P.RP6, B['cb'], B['root'], mp, B['req'], wire, B['txs'], B['full_valid'])
    o = {'refetch': r['outcome'] == 'refetch', 'accepted': r['outcome'] == 'accepted',
         'marked_invalid': bool(r['marked_invalid']), 'delivered': True, 'timeouts': 0, 'server': None,
         'full_downloads': 0, 'replier_penalized': False, 'replier_disconnected': False}
    if not o['refetch']:
        return o
    avail = [p for p in others if p.connected and p.has_block]
    rnd1 = [replier] + avail[:1]
    served = None
    live = [p for p in rnd1 if p.connected and not p.withholds]
    if live:
        served = live[0]
        o['full_downloads'] = len(live)
    else:
        o['timeouts'] += 1
        for p in rnd1:
            p.connected = False
        for c in avail[1:]:
            if not c.connected:
                continue
            if c.withholds:
                o['timeouts'] += 1
                c.connected = False
                continue
            served = c
            o['full_downloads'] = 1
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


# ------------------------------------------------------------ fixtures

def collision_mempool(rng, B, wire):
    for _ in range(16):
        jc = rng.choice(sorted(B['mempool']))
        mp = dict(B['mempool'])
        mp[jc] = P.rand_tx(rng, rng.randbytes(P.PK))
        r = P.receive(P.RP6, B['cb'], B['root'], mp, B['req'], wire, B['txs'], B['full_valid'])
        if r['outcome'] == 'refetch' and not r['marked_invalid']:
            return mp
    raise RuntimeError('no refetching receiver collision found')


def liar_wire(B):
    for i in B['fresh']:
        wl, _, _ = P.encode_reply(B['txs'], B['req'], force={i})
        r = P.receive(P.RP6, B['cb'], B['root'], B['mempool'], B['req'], wl, B['txs'], B['full_valid'])
        if r['outcome'] == 'refetch':
            return wl
    raise RuntimeError('no refetching liar reply found')


def build_blocks():
    rng = random.Random(1618)
    out = []
    honest_accept = 0
    for b in range(BLOCKS):
        B = P2.build_block(rng)
        assert B['full_valid']
        wire, n_el, _ = P.encode_reply(B['txs'], B['req'])
        rep, oth = P4.make_peers(False, 'H')
        honest_accept += int(P4.handle_p4(B, wire, rep, oth)['accepted'])
        mp_coll = collision_mempool(rng, B, wire)
        wl = liar_wire(B)
        out.append((B, wire, mp_coll, wl))
        log('block %d: honest elided %d; collision and liar replies both refetch' % (b, n_el))
    return out, honest_accept


# ------------------------------------------------------------ AP-F14 replay on P.4

def ap_f14_on_p4(blocks):
    S = {}

    def tally(n, o, oth, honest):
        x = S.setdefault(n, {'trials': 0, 'delivered': 0, 'stalled': 0, 'honest_disconnected': 0, 'liar_penalized': 0,
                             'withholders_disconnected': 0, 'served_by_other': 0, 'served_by_replier': 0, 'timeouts': 0})
        x['trials'] += 1
        x['delivered'] += int(o['delivered'])
        x['stalled'] += int(not o['delivered'])
        x['honest_disconnected'] += int(honest and o['replier_disconnected'])
        x['liar_penalized'] += int((not honest) and o['replier_penalized'])
        x['withholders_disconnected'] += sum(1 for p in oth if p.withholds and not p.connected)
        x['served_by_other'] += int(o['server'] is not None and o['server'] != 'R')
        x['served_by_replier'] += int(o['server'] == 'R')
        x['timeouts'] += o['timeouts']
    for B, wire, mp_coll, _ in blocks:
        for n, spec in (('S1_honest_collision_withholder_first', 'WH'),
                        ('S2_honest_collision_only_withholder_other', 'W'),
                        ('S5_ap_f12_solo_honest_collision', '')):
            rep, oth = P4.make_peers(False, spec)
            tally(n, P4.handle_p4(B, wire, rep, oth, mp_coll), oth, True)
        for i in B['fresh']:
            wl, _, _ = P.encode_reply(B['txs'], B['req'], force={i})
            rep, oth = P4.make_peers(False, 'WH')
            tally('S3_liar_withholder_first_honest_third', P4.handle_p4(B, wl, rep, oth), oth, False)
            rep, oth = P4.make_peers(False, 'HH')
            tally('S4_trio_regression', P4.handle_p4(B, wl, rep, oth), oth, False)
    return S


# ------------------------------------------------------------ 45-topology latency replay

ROW_KEYS = ('trials', 'refetch', 'marked_invalid', 'stock_delivered', 'stock_timeouts', 'stock_model_mismatch',
            'p4_delivered', 'p4_timeouts', 'p4_model_mismatch', 'p4_honest_disconnected', 'p4_liar_penalized',
            'rp9c_delivered', 'rp9c_timeouts', 'rp9c_model_mismatch', 'rp9c_honest_disconnected', 'rp9c_liar_penalized',
            'rp9c_full_downloads', 'rp9c_max_downloads')


def topology_replay(blocks):
    rows = {'%s/%s' % (k, s or '-'): {x: 0 for x in ROW_KEYS} for k, s in TOPOS}
    for B, wire, mp_coll, wl in blocks:
        for kind, spec in TOPOS:
            row = rows['%s/%s' % (kind, spec or '-')]
            honest = kind == 'honest'
            rep_wh = kind == 'liar_withholds'
            w = wire if honest else wl
            mp = mp_coll if honest else None
            ms, m4, mc = model_stock(rep_wh, spec), model_p4(rep_wh, spec), model_rp9c(rep_wh, spec)
            rep, oth = P4.make_peers(rep_wh, spec)
            o4 = P4.handle_p4(B, w, rep, oth, mp)
            rep2, oth2 = P4.make_peers(rep_wh, spec)
            oc = handle_rp9c(B, w, rep2, oth2, mp)
            row['trials'] += 1
            row['refetch'] += int(o4['refetch'] and oc['refetch'])
            row['marked_invalid'] += int(o4['marked_invalid'] or oc['marked_invalid'])
            row['stock_delivered'] += int(ms[0])
            row['stock_timeouts'] += ms[1]
            row['stock_model_mismatch'] += int(tuple(P4.stock_outcome(rep_wh, spec)) != ms)
            row['p4_delivered'] += int(o4['delivered'])
            row['p4_timeouts'] += o4['timeouts']
            row['p4_model_mismatch'] += int((o4['delivered'], o4['timeouts']) != m4)
            row['p4_honest_disconnected'] += int(honest and o4['replier_disconnected'])
            row['p4_liar_penalized'] += int((not honest) and o4['replier_penalized'])
            row['rp9c_delivered'] += int(oc['delivered'])
            row['rp9c_timeouts'] += oc['timeouts']
            row['rp9c_model_mismatch'] += int((oc['delivered'], oc['timeouts']) != mc)
            row['rp9c_honest_disconnected'] += int(honest and oc['replier_disconnected'])
            row['rp9c_liar_penalized'] += int((not honest) and oc['replier_penalized'])
            row['rp9c_full_downloads'] += oc['full_downloads']
            row['rp9c_max_downloads'] = max(row['rp9c_max_downloads'], oc['full_downloads'])
    return rows


def model_compare():
    res = {'p4_slower_than_stock': [], 'stock_slower_than_p4': [], 'rp9c_slower_than_stock': [],
           'rp9c_slower_than_p4': [], 'rp9c_delivery_differs_stock': [], 'p4_delivery_differs_stock': [],
           'rp9c_faster_than_p4': [], 'rp9c_faster_than_stock': []}
    worst_p4_extra = 0
    worst_stock_extra = 0
    honest_rp9c_max = 0
    worst_lab = None
    for kind, spec in TOPOS:
        rw = kind == 'liar_withholds'
        (ds, ts), (d4, t4), (dc, tc) = model_stock(rw, spec), model_p4(rw, spec), model_rp9c(rw, spec)
        lab = '%s/%s' % (kind, spec or '-')
        if t4 > ts:
            res['p4_slower_than_stock'].append(lab)
        if ts > t4:
            res['stock_slower_than_p4'].append(lab)
        if tc > ts:
            res['rp9c_slower_than_stock'].append(lab)
        if tc > t4:
            res['rp9c_slower_than_p4'].append(lab)
        if tc < t4:
            res['rp9c_faster_than_p4'].append(lab)
        if tc < ts:
            res['rp9c_faster_than_stock'].append(lab)
        if dc != ds:
            res['rp9c_delivery_differs_stock'].append(lab)
        if d4 != ds:
            res['p4_delivery_differs_stock'].append(lab)
        if t4 - ts > worst_p4_extra:
            worst_p4_extra = t4 - ts
            worst_lab = lab
        worst_stock_extra = max(worst_stock_extra, ts - t4)
        if kind == 'honest':
            honest_rp9c_max = max(honest_rp9c_max, tc)
    return res, {k: len(v) for k, v in res.items()}, worst_p4_extra, worst_lab, worst_stock_extra, honest_rp9c_max


# ------------------------------------------------------------ Z3

def z3_lemmas():
    K = MAX_OTHERS
    a = [z3.Bool('a%d' % i) for i in range(K)]
    w = [z3.Bool('w%d' % i) for i in range(K)]
    rw, pen, rh = z3.Bools('rw pen rh')
    base = [z3.Implies(a[i + 1], a[i]) for i in range(K - 1)] + [z3.Implies(rh, z3.And(z3.Not(rw), z3.Not(pen)))]
    TRUE = z3.BoolVal(True)

    def seq(items):
        t = z3.IntVal(0)
        d = z3.BoolVal(False)
        for p, x in reversed(items):
            t = z3.If(p, z3.If(x, t + 1, z3.IntVal(0)), t)
            d = z3.If(p, z3.If(x, d, TRUE), d)
        return d, t
    ann = list(zip(a, w))
    ds, ts = seq([(TRUE, rw)] + ann)
    d4, t4 = seq(ann + [(TRUE, rw)])
    dr, tr = seq(ann[1:])
    tc = z3.If(z3.Not(a[0]), z3.If(rw, 1, 0), z3.If(z3.Or(z3.Not(rw), z3.Not(w[0])), 0, tr + 1))
    dc = z3.If(z3.Not(a[0]), z3.Not(rw), z3.Or(z3.Not(rw), z3.Not(w[0]), dr))
    c_disc = z3.Or(pen, z3.And(rw, z3.Or(z3.Not(a[0]), w[0])))

    def chk(*cs):
        s = z3.Solver()
        s.add(*base)
        s.add(*cs)
        return str(s.check())
    return {
        'p4_more_timeouts_than_stock': chk(t4 > ts),
        'stock_more_timeouts_than_p4': chk(ts > t4),
        'p4_delivery_differs_stock': chk(d4 != ds),
        'p4_three_extra_timeouts_behind_honest_replier': chk(rh, t4 - ts >= 3),
        'rp9c_more_timeouts_than_stock': chk(tc > ts),
        'rp9c_more_timeouts_than_p4': chk(tc > t4),
        'rp9c_delivery_differs_stock': chk(dc != ds),
        'rp9c_timeout_behind_honest_replier': chk(rh, tc > 0),
        'rp9c_disconnects_honest_replier': chk(rh, c_disc),
    }


Z_EXP = {'p4_more_timeouts_than_stock': 'sat', 'stock_more_timeouts_than_p4': 'sat',
         'p4_delivery_differs_stock': 'unsat', 'p4_three_extra_timeouts_behind_honest_replier': 'sat',
         'rp9c_more_timeouts_than_stock': 'unsat', 'rp9c_more_timeouts_than_p4': 'unsat',
         'rp9c_delivery_differs_stock': 'unsat', 'rp9c_timeout_behind_honest_replier': 'unsat',
         'rp9c_disconnects_honest_replier': 'unsat'}


# ------------------------------------------------------------ rule-text scan and regressions

def scan_drafts():
    out = {t: [] for t in SCAN_TOKENS}
    for f in sorted(DRAFTS.iterdir()):
        if not f.is_file() or f.suffix not in ('.py', '.md', '.typ', '.txt'):
            continue
        s = f.read_text(errors='ignore')
        for t in SCAN_TOKENS:
            if t in s:
                out[t].append(f.name)
    return out


def rerun(path, timeout=150):
    if not path.exists():
        return {'ran': False, 'reason': 'missing'}
    try:
        cp = subprocess.run([sys.executable, str(path)], cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'ran': False, 'reason': 'timeout'}
    lines = cp.stdout.strip().splitlines()
    return {'ran': True, 'rc': cp.returncode, 'last_line': (lines[-1][:400] if lines else '')}


def main():
    log('P.4 %s sha256 %s (imports P.2 and P.1 unchanged)' % (P4_PATH.name, P4_SHA[:16]))
    blocks, honest_accept = build_blocks()
    S = ap_f14_on_p4(blocks)
    log('AP-F14 on P.4: %s' % {k: (v['delivered'], v['trials'], v['honest_disconnected'], v['liar_penalized']) for k, v in S.items()})
    R = topology_replay(blocks)
    res, cnt, worst_p4_extra, worst_lab, worst_stock_extra, honest_rp9c_max = model_compare()
    log('order comparison %s; worst P.4 extra %d timeouts at %s' % (cnt, worst_p4_extra, worst_lab))
    zr = z3_lemmas()
    log('z3 %s' % zr)
    scan = scan_drafts()
    log('rule-text scan %s' % scan)
    reruns = {'p4': rerun(P4_PATH), 'f13_f14': rerun(F1314_PATH)}
    log('regressions %s' % {k: (v.get('ran'), v.get('rc')) for k, v in reruns.items()})

    k1, k2, k3, k4, k5 = ('S1_honest_collision_withholder_first', 'S2_honest_collision_only_withholder_other',
                          'S3_liar_withholder_first_honest_third', 'S4_trio_regression', 'S5_ap_f12_solo_honest_collision')
    s1, s2, s3, s4, s5 = S[k1], S[k2], S[k3], S[k4], S[k5]
    n3 = s3['trials']
    honest_rows = [v for k, v in R.items() if k.startswith('honest/')]
    liar_rows = [v for k, v in R.items() if not k.startswith('honest/')]
    ap13_files = sorted(set(scan['R-P2d']) & set(scan['getpqkey']))
    blockers = []
    if ap13_files:
        blockers.append('AP-F13: R-P2d/getpqkey text found in %s; Red-Team replay of that text pending' % ap13_files)
    else:
        blockers.append('AP-F13: no specs/drafts file states R-P2d (one-direction mirrored tx-path cache) or R-P11 (getpqkey on miss, never penalized)')
    blockers.append('T-018 shards 1053/1065 (safety_holds=false) remain unadjudicated')
    checks = {
        'p4_loaded_unchanged': callable(getattr(P4, 'handle_p4', None)) and callable(getattr(P4, 'stock_outcome', None)),
        'honest_blocks_accepted': honest_accept == BLOCKS,
        'every_trial_refetches': all(v['refetch'] == v['trials'] for v in R.values()),
        'no_valid_block_marked_invalid': all(v['marked_invalid'] == 0 for v in R.values()),
        'stock_model_matches_p4_stock_outcome': all(v['stock_model_mismatch'] == 0 for v in R.values()),
        'p4_handle_matches_order_model': all(v['p4_model_mismatch'] == 0 for v in R.values()),
        'rp9c_handle_matches_model': all(v['rp9c_model_mismatch'] == 0 for v in R.values()),
        'ap_f14_closed_on_p4': (s1['delivered'] == BLOCKS and s1['honest_disconnected'] == 0
                                and s1['withholders_disconnected'] == BLOCKS and s1['served_by_other'] == BLOCKS
                                and s2['delivered'] == BLOCKS and s2['honest_disconnected'] == 0
                                and s2['served_by_replier'] == BLOCKS and s2['withholders_disconnected'] == BLOCKS
                                and n3 > 0 and s3['delivered'] == n3 and s3['liar_penalized'] == n3
                                and s3['withholders_disconnected'] == n3
                                and s4['liar_penalized'] == s4['trials'] and s4['timeouts'] == 0),
        'ap_f12_still_closed_on_p4': s5['delivered'] == BLOCKS and s5['served_by_replier'] == BLOCKS and s5['timeouts'] == 0,
        'p4_never_disconnects_honest_replier': all(v['p4_honest_disconnected'] == 0 for v in honest_rows),
        'ap_f15_p4_slower_than_stock_exists': cnt['p4_slower_than_stock'] > 0 and worst_p4_extra >= 3,
        'stock_slower_than_p4_exists': cnt['stock_slower_than_p4'] > 0,
        'p4_delivery_equals_stock': cnt['p4_delivery_differs_stock'] == 0,
        'rp9c_never_slower': cnt['rp9c_slower_than_stock'] == 0 and cnt['rp9c_slower_than_p4'] == 0,
        'rp9c_delivery_equals_stock': cnt['rp9c_delivery_differs_stock'] == 0,
        'rp9c_zero_timeouts_behind_honest_replier': honest_rp9c_max == 0 and all(v['rp9c_timeouts'] == 0 for v in honest_rows),
        'rp9c_never_disconnects_honest_replier': all(v['rp9c_honest_disconnected'] == 0 for v in honest_rows),
        'delivered_liar_always_penalized': all(v['p4_liar_penalized'] == v['p4_delivered'] and v['rp9c_liar_penalized'] == v['rp9c_delivered'] for v in liar_rows),
        'rp9c_at_most_one_duplicate_block': all(v['rp9c_max_downloads'] <= 2 for v in R.values()),
        'regression_p4_pass': reruns['p4'].get('ran') is True and reruns['p4'].get('rc') == 0,
        'regression_f13_f14_pass': reruns['f13_f14'].get('ran') is True and reruns['f13_f14'].get('rc') == 0,
        'z3_as_expected': zr == Z_EXP,
    }
    ok = all(checks.values())
    dup_b_per_block = COLLISION_PER_BLOCK * FULL_BLOCK_B
    report = {
        'audit': 'Red-Team closure gate on SIT-BIP-0002 Annex P.4 (Turn 1616), imported unchanged: AP-F14 replay, new AP-F15, AP-F13 rule-text scan',
        'p4_sha256': P4_SHA,
        'closures_confirmed_on_p4_if_pass': ['AP-F14 (honest replier kept, withholders charged their own timeout, third peer serves)',
                                             'AP-F12 (solo honest collision served by replier)', 'AP-A1 (Architect self-audit; P.4 replay rerun)'],
        'findings': {
            'AP-F15': 'Non-blocking. R-P9a asks every other announcer before the replier; stock Core READ_STATUS_FAILED asks the replier (pfrom) first. Behind an honest replier, %d withholding announcers add %d stock timeouts (>= %d s) that stock never pays (%s). Requires a receiver short-ID collision (%.3g per block) or a withholding liar replier.' % (worst_p4_extra, worst_p4_extra, worst_p4_extra * TIMEOUT_S, worst_lab, COLLISION_PER_BLOCK),
        },
        'proposed_rule_text': {
            'R-P9c': 'After an Annex P reply fails, send getdata(block) to the replier and to the first other peer that announced the block at the same time and accept the first block that validates. If both requests expire under the stock block-download timeout, stock Core handles both peers and the receiver walks the remaining announcers in announcement order. R-P8b and R-P10a are unchanged. Cost: at most one duplicate full block per failed reply.',
        },
        'ap_f14_on_p4': S,
        'topology_rows': R,
        'order_comparison_counts': cnt, 'order_comparison_labels': res,
        'worst_p4_extra_timeouts': worst_p4_extra, 'worst_p4_extra_s_lower_bound': worst_p4_extra * TIMEOUT_S,
        'worst_p4_extra_topology': worst_lab, 'worst_stock_extra_timeouts_vs_p4': worst_stock_extra,
        'rp9c_expected_duplicate_B_per_block_honest_path': round(dup_b_per_block, 2),
        'rule_text_scan_specs_drafts': scan,
        'p4_source_mentions': {'R-P2d': b'R-P2d' in P4_SRC, 'R-P11': b'R-P11' in P4_SRC, 'getpqkey': b'getpqkey' in P4_SRC},
        'veto_blockers_remaining': blockers,
        'regressions': reruns,
        'z3': zr, 'z3_expected': Z_EXP, 'z3_version': z3.get_version_string(),
        'checks': checks,
        'scope': 'Byte-level relay model reusing the unchanged P.4, P.2 and P.1 drafts: 6 synthetic 768-tx blocks, receiver short-ID collision injected into one mempool slot, unsourced-elision liar. 45 topologies (3 replier kinds x 0..3 other announcers). Timeouts count sequential stock block-download periods at 600 s each (lower bound). Not run in bitcoind; Sybil reconnection out of scope.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    print('%s: AP-F14 on P.4 S1 delivered %d/%d honest-disc %d, S3 liars penalized %d/%d; AP-F15 P.4 slower than stock in %d/%d topologies (worst +%d timeouts >= %d s at %s), stock slower in %d; R-P9c slower than stock %d, than P.4 %d, faster than P.4 in %d, honest-replier timeouts %d, dup %.1f B/block; AP-F13 files %s; regressions P.4 rc %s F13/F14 rc %s' % (
        report['status'], s1['delivered'], BLOCKS, s1['honest_disconnected'], s3['liar_penalized'], n3,
        cnt['p4_slower_than_stock'], len(TOPOS), worst_p4_extra, worst_p4_extra * TIMEOUT_S, worst_lab,
        cnt['stock_slower_than_p4'], cnt['rp9c_slower_than_stock'], cnt['rp9c_slower_than_p4'], cnt['rp9c_faster_than_p4'],
        honest_rp9c_max, dup_b_per_block, ap13_files, reruns['p4'].get('rc'), reruns['f13_f14'].get('rc')))
    if not ok:
        print('FAILED CHECKS: %s' % [k for k, v in checks.items() if not v], file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
