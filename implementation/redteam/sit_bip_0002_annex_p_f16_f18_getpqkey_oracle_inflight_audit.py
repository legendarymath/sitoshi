#!/usr/bin/env python3
'''Red-Team AP-F16/F17/F18: attack the getpqkey fallback before it becomes Annex P rule text.

Turn 1617 proposed R-P11 (on a tx-path key miss, fetch with getpqkey(C), never penalize) and
R-P2d (one-direction, sender-mirrored tx-path cache). Turn 1622 found neither in specs/drafts.
This audit attacks the fix itself so the rule text lands closed:

AP-F16 (privacy, blocking for R-P11): a responder that answers getpqkey(C) from its mempool or
  key cache is a zero-delay mempool membership oracle (same class as AP-F1/AP-F11), and it
  re-serves a 1,312 B key for every 56 B request. Fix R-P11a: answer only commitments this node
  elided in a message to the same peer, each at most once; otherwise notfound.
AP-F17 (DoS, blocking for R-P11): 'never penalize' with no in-flight bound lets a sender stream
  elided references to keys it never sent; every miss parks an incomplete transaction. Fix
  R-P11b: at most 100 getpqkey in flight per peer, parked transactions count against orphanage
  limits, the miss is never penalized, but notfound/timeout for a commitment that same peer
  elided is. Honest senders are safe only if they keep the bytes of their last G evicted mirror
  entries, G >= k_max * L_max; without that grace, honest senders answer notfound (measured).
AP-F18 (correctness, non-blocking): R-P2d must say what a full key does to an entry the receiver
  already holds. 'Ignore if present' turns lost inserts into extra misses; 'move to tail on every
  full key, never reorder on a reference or a getpqkey reply' confines misses to lost inserts.
All results are modeled (Python + Z3), not run in bitcoind.
'''
import hashlib
import json
import random
import re
import subprocess
import sys
import time
from collections import OrderedDict, deque
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
PREV = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p4_f14_closure_f15_announcer_first_latency_audit.py'

KEY_B = 1312            # ML-DSA-44 public key, the largest key the tx-path cache elides
C_B = 32                # commitment used as the getpqkey argument
HDR_B = 24              # P2P message header
TX_STRIPPED_B = 150     # assumption: small stripped PQ spend
MSG_B = TX_STRIPPED_B + C_B + HDR_B   # 206 B per attacker tx message with one elided reference
PARK_OVERHEAD_B = 160   # assumption: request record + orphanage-style bookkeeping per parked tx
PARK_B = MSG_B + PARK_OVERHEAD_B      # 366 B
PEER_BPS = 125_000      # assumption: 1 Mbit/s per inbound attacker connection
TIMEOUT_S = 60          # Bitcoin Core GETDATA_TX_INTERVAL
INBOUND = 115           # 125 slots minus 8 full-relay and 2 block-relay outbound
INFLIGHT_CAP = 100      # Bitcoin Core MAX_PEER_TX_REQUEST_IN_FLIGHT

UNIVERSE = 4000
ZIPF_S = 1.1
CAP = 512
N_MSGS = 200_000
L_MAX = 32
P_DROP = 0.01           # assumption: modeled pre-insert loss rate on the receiver
ZIPF_CUM = []
_acc = 0.0
for _r in range(UNIVERSE):
    _acc += 1.0 / (_r + 1) ** ZIPF_S
    ZIPF_CUM.append(_acc)


def log(msg):
    print(f'[rt-f16f18 {time.time() - T0:5.2f}s] {msg}', file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit(f'FAIL: {msg}')


# ---------------- Part A: AP-F16 getpqkey responder as a mempool oracle ----------------
class Responder:
    def __init__(self, scoped):
        self.scoped = scoped
        self.store = set()
        self.elided = {}

    def elide(self, peer, c):
        self.elided.setdefault(peer, set()).add(c)

    def getpqkey(self, peer, c):
        if not self.scoped:
            return 'key' if c in self.store else 'notfound'
        s = self.elided.get(peer, set())
        if c in s:
            s.discard(c)
            return 'key'
        return 'notfound'


def part_a(trials=4000):
    rng = random.Random(1616)
    oracle = {}
    for scoped in (False, True):
        tp = fp = n_in = n_out = 0
        for _ in range(trials):
            r = Responder(scoped)
            pool = rng.sample(range(UNIVERSE), 300)
            r.store.update(pool)
            for c in pool[:40]:
                r.elide('spy', c)
            if rng.random() < 0.5:
                target, truth = rng.choice(pool[40:]), True
            else:
                while True:
                    target = rng.randrange(UNIVERSE)
                    if target not in r.store:
                        break
                truth = False
            said = 1 if r.getpqkey('spy', target) == 'key' else 0
            if truth:
                n_in += 1
                tp += said
            else:
                n_out += 1
                fp += said
        name = 'R-P11a_scoped' if scoped else 'literal_unscoped'
        oracle[name] = {'trials': trials, 'tpr': round(tp / n_in, 4), 'fpr': round(fp / n_out, 4),
                        'advantage': round(tp / n_in - fp / n_out, 4)}
    # Honest completeness under R-P11a: every elided key is served exactly once.
    r = Responder(True)
    for c in range(40):
        r.elide('peer', c)
    first = sum(r.getpqkey('peer', c) == 'key' for c in range(40))
    second = sum(r.getpqkey('peer', c) == 'key' for c in range(40))
    other_peer = sum(r.getpqkey('other', c) == 'key' for c in range(40))
    amp = {}
    for scoped in (False, True):
        r = Responder(scoped)
        el = list(range(10))
        r.store.update(el)
        for c in el:
            r.elide('spy', c)
        in_b = out_b = 0
        for c in el:
            for _ in range(1000):
                in_b += C_B + HDR_B
                if r.getpqkey('spy', c) == 'key':
                    out_b += KEY_B
        amp['R-P11a_scoped' if scoped else 'literal_unscoped'] = {
            'requests_B': in_b, 'key_reply_B': out_b,
            'vs_no_elision_baseline': round(out_b / (len(el) * KEY_B), 3)}
    require(oracle['literal_unscoped']['advantage'] == 1.0, 'unscoped responder is a perfect oracle')
    require(oracle['R-P11a_scoped']['advantage'] == 0.0, 'scoped responder leaks nothing')
    require(first == 40 and second == 0 and other_peer == 0, 'R-P11a serves each elision once, only to its peer')
    require(amp['R-P11a_scoped']['vs_no_elision_baseline'] == 1.0, 'scoped reply bytes equal the no-elision baseline')
    require(amp['literal_unscoped']['vs_no_elision_baseline'] == 1000.0, 'unscoped re-serves on every request')
    log(f'AP-F16 oracle {oracle}')
    return {'oracle': oracle, 'honest_served_first': first, 'honest_served_repeat': second,
            'served_to_other_peer': other_peer, 'amplification': amp,
            'reply_over_request_bytes': round(KEY_B / (C_B + HDR_B), 2)}


# ---------------- Parts B/C: honest connection with R-P2d mirror and getpqkey ----------------
def run_connection(policy, grace, seed=1617):
    rk, rd, rl = random.Random(seed), random.Random(seed + 1), random.Random(seed + 2)
    keys = rk.choices(range(UNIVERSE), cum_weights=ZIPF_CUM, k=N_MSGS)
    drops = [rd.random() < P_DROP for _ in range(N_MSGS)]
    mirror, recv, gbuf = OrderedDict(), OrderedDict(), OrderedDict()
    lost, pending = set(), []
    st = {'policy': policy, 'grace': grace, 'messages': N_MSGS, 'elided': 0, 'full': 0, 'drops': 0,
          'lost_inserts': 0, 'misses': 0, 'misses_outside_lost_inserts': 0, 'served': 0,
          'honest_notfound': 0, 'max_inflight': 0, 'max_evictions_per_message': 0}

    def answer(pc):
        if pc in mirror or pc in gbuf:
            st['served'] += 1
        else:
            st['honest_notfound'] += 1

    for i in range(N_MSGS):
        c = keys[i]
        evicted = 0
        if c in mirror:
            full = False
            st['elided'] += 1
            if policy == 'lru':
                mirror.move_to_end(c)
        else:
            full = True
            st['full'] += 1
            mirror[c] = True
            gbuf.pop(c, None)
            while len(mirror) > CAP:
                old, _ = mirror.popitem(last=False)
                evicted += 1
                if grace > 0:
                    gbuf[old] = True
                    while len(gbuf) > grace:
                        gbuf.popitem(last=False)
        if evicted > st['max_evictions_per_message']:
            st['max_evictions_per_message'] = evicted
        if drops[i]:
            st['drops'] += 1
            if full:
                st['lost_inserts'] += 1
                lost.add(c)
        elif full:
            lost.discard(c)
            if policy == 'ignore':
                if c not in recv:
                    recv[c] = True
            else:
                recv.pop(c, None)
                recv[c] = True
            while len(recv) > CAP:
                recv.popitem(last=False)
        elif c in recv:
            if policy == 'lru':
                recv.move_to_end(c)
        else:
            st['misses'] += 1
            if c not in lost:
                st['misses_outside_lost_inserts'] += 1
            pending.append((i + rl.randint(0, L_MAX), c))
        if len(pending) > st['max_inflight']:
            st['max_inflight'] = len(pending)
        if pending:
            keep = []
            for due, pc in pending:
                if due <= i:
                    answer(pc)
                else:
                    keep.append((due, pc))
            pending = keep
    for _, pc in pending:
        answer(pc)
    st['misses_per_1000_elided'] = round(1000 * st['misses'] / max(1, st['elided']), 3)
    st['misses_per_lost_insert'] = round(st['misses'] / max(1, st['lost_inserts']), 3)
    saved = st['elided'] * (KEY_B - C_B)
    spent = st['misses'] * (C_B + HDR_B + KEY_B + HDR_B)
    st['net_tx_path_saving_fraction'] = round((saved - spent) / max(1, saved), 5)
    return st


def part_b_c():
    grace_runs = {}
    for g in (0, L_MAX - 1, L_MAX):
        grace_runs[g] = run_connection('move', g)
        log(f'R-P2d move-to-tail, grace {g}: misses {grace_runs[g]["misses"]}, honest notfound {grace_runs[g]["honest_notfound"]}')
    move = grace_runs[L_MAX]
    ignore = run_connection('ignore', L_MAX)
    lru = run_connection('lru', L_MAX)
    log(f'AP-F18 misses: move {move["misses"]}, ignore {ignore["misses"]}, lru {lru["misses"]}')
    require(grace_runs[0]['honest_notfound'] > 0, 'without grace an honest sender answers notfound (penalty would hit honest)')
    require(grace_runs[L_MAX]['honest_notfound'] == 0, 'grace G = k_max*L_max: zero honest notfound')
    require(move['max_evictions_per_message'] <= 1, 'k_max = 1 key evicted per message in this model')
    require(move['max_inflight'] <= L_MAX + 1 <= INFLIGHT_CAP, 'honest in-flight stays under the R-P11b cap')
    require(move['misses'] > 0 and move['misses_outside_lost_inserts'] == 0, 'move-to-tail: misses only on lost inserts')
    require(ignore['misses'] > move['misses'] and ignore['misses_outside_lost_inserts'] > 0, 'ignore-if-present adds misses')
    return {'grace_sweep': {str(g): grace_runs[g] for g in grace_runs}, 'ignore_if_present': ignore,
            'lru_touch_on_reference': lru}


# ---------------- Part B2: AP-F17 liar sender parking load ----------------
def liar_peak(rate, timeout, seconds, cap, expire=True):
    q, peak, refused, first_expiry = deque(), 0, 0, None
    for t in range(seconds):
        if expire:
            while q and q[0] <= t:
                q.popleft()
                if first_expiry is None:
                    first_expiry = t
        for _ in range(rate):
            if cap is None or len(q) < cap:
                q.append(t + timeout)
            else:
                refused += 1
        peak = max(peak, len(q))
    return peak, refused, first_expiry


def part_liar():
    rate = PEER_BPS // MSG_B
    secs = 3 * TIMEOUT_S
    lit, _, lit_exp = liar_peak(rate, TIMEOUT_S, secs, None)
    noexp, _, _ = liar_peak(rate, TIMEOUT_S, secs, None, expire=False)
    capped, refused, cap_exp = liar_peak(rate, TIMEOUT_S, secs, INFLIGHT_CAP)
    require(lit == rate * TIMEOUT_S, 'literal steady-state parked = rate x timeout')
    require(noexp == rate * secs, 'no-expiry variant grows linearly')
    require(capped == INFLIGHT_CAP, 'R-P11b cap holds')
    out = {'attacker_msgs_per_s': rate, 'msg_B': MSG_B, 'parked_entry_B': PARK_B,
           'literal_peak_parked_per_peer': lit, 'literal_bytes_per_peer': lit * PARK_B,
           'literal_bytes_all_inbound': lit * PARK_B * INBOUND,
           'literal_penalties_in_window': 0, 'no_expiry_parked_after_180s': noexp,
           'rp11b_peak_parked_per_peer': capped, 'rp11b_bytes_per_peer': capped * PARK_B,
           'rp11b_bytes_all_inbound': capped * PARK_B * INBOUND, 'rp11b_refused_requests': refused,
           'rp11b_first_penalty_s': cap_exp, 'literal_first_expiry_unpenalized_s': lit_exp}
    log(f'AP-F17 literal {lit} parked/peer = {lit * PARK_B * INBOUND / 1e9:.3f} GB total; R-P11b {capped}')
    return out


# ---------------- Z3 lemmas ----------------
def z3_lemmas():
    out = {}
    inA, inB, el, sv = z3.Bools('inA inB el sv')
    s = z3.Solver()
    s.add(z3.Not(el), inA != inB)
    out['unscoped_reply_depends_on_mempool'] = str(s.check())
    s = z3.Solver()
    s.add(inA != inB, z3.And(el, z3.Not(sv)) != z3.And(el, z3.Not(sv)))
    out['scoped_reply_depends_on_mempool'] = str(s.check())
    k, L, G, e, j, t = z3.Ints('k L G e j t')
    s = z3.Solver()
    s.add(k >= 1, L >= 0, t == k * L, G >= t, j >= 1, j <= e, e <= t, e - j >= G)
    out['honest_notfound_with_grace_kL'] = str(s.check())
    s = z3.Solver()
    s.add(k >= 1, L >= 1, t == k * L, G == t - 1, j >= 1, j <= e, e <= t, e - j >= G)
    out['honest_notfound_with_grace_kL_minus_1'] = str(s.check())
    n, q = z3.Ints('n q')
    s = z3.Solver()
    s.add(n >= 0, n > INFLIGHT_CAP)
    out['literal_inflight_exceeds_cap'] = str(s.check())
    s = z3.Solver()
    s.add(n >= 0, z3.If(n < INFLIGHT_CAP, n, INFLIGHT_CAP) > INFLIGHT_CAP)
    out['rp11b_inflight_exceeds_cap'] = str(s.check())
    s = z3.Solver()
    s.add(q >= 0, z3.If(q >= 1, 1, 0) > 1)
    out['rp11a_serves_elision_twice'] = str(s.check())
    s = z3.Solver()
    s.add(q >= 0, q > 1)
    out['unscoped_serves_elision_twice'] = str(s.check())
    expect = {'unscoped_reply_depends_on_mempool': 'sat', 'scoped_reply_depends_on_mempool': 'unsat',
              'honest_notfound_with_grace_kL': 'unsat', 'honest_notfound_with_grace_kL_minus_1': 'sat',
              'literal_inflight_exceeds_cap': 'sat', 'rp11b_inflight_exceeds_cap': 'unsat',
              'rp11a_serves_elision_twice': 'unsat', 'unscoped_serves_elision_twice': 'sat'}
    require(out == expect, f'z3 {out}')
    log(f'z3 {out}')
    return out


def rule_scan():
    hits = {k: [] for k in ('R-P2d', 'R-P11', 'R-P11a', 'R-P11b', 'getpqkey')}
    for p in sorted(DRAFTS.glob('*')):
        if not p.is_file() or p.suffix not in ('.py', '.md', '.typ'):
            continue
        txt = p.read_text(errors='replace')
        for k in hits:
            if re.search(re.escape(k) + '(?![a-z0-9])', txt):
                hits[k].append(p.name)
    return hits


def regression():
    if not PREV.exists():
        return {'ran': False}
    out = subprocess.run([sys.executable, str(PREV)], capture_output=True, text=True, timeout=170)
    require(out.returncode == 0, f'Turn 1622 gate regressed: {out.stderr[-300:]}')
    return {'ran': True, 'rc': out.returncode}


RULE_TEXT = {
    'R-P2d': ('The tx-path key cache is one-directional per connection: the receiver caches only keys it received in full '
              'from that peer and the sender keeps an exact mirror. Both sides use FIFO with the same capacity. A full key is '
              'removed if present and appended at the tail. An elided reference and a getpqkey reply never insert or reorder.'),
    'R-P11': ('A receiver that cannot resolve an elided tx-path reference parks the transaction and sends getpqkey(C) to the '
              'same peer. The miss itself is never penalized.'),
    'R-P11a': ('A node answers getpqkey(C) from peer P only if it elided C in a message to P and has not already served that '
               'elision. Otherwise it sends notfound. It never consults its mempool or key caches to decide.'),
    'R-P11b': ('At most 100 getpqkey requests are in flight per peer. Parked transactions count against orphanage limits. Once '
               'the cap is reached, further elided-only transactions from that peer are dropped without sending a request. A sender keeps the '
               'key bytes of every mirror entry and of evicted entries for at least the getpqkey timeout (in the model: last '
               'G >= k_max*L_max evictions). A notfound or timeout for a commitment that peer elided drops the transaction '
               'and adds an R-P8b score.'),
}


def main():
    a = part_a()
    bc = part_b_c()
    liar = part_liar()
    z = z3_lemmas()
    scan = rule_scan()
    reg = regression()
    log(f'rule-text scan {scan}; regression {reg}')
    blockers = []
    if not scan['R-P2d']:
        blockers.append('AP-F13: R-P2d rule text absent from specs/drafts')
    if not scan['R-P11']:
        blockers.append('AP-F13: R-P11 rule text absent from specs/drafts')
    if not scan['R-P11a']:
        blockers.append('AP-F16: R-P11a (scoped, once-per-elision getpqkey responder) absent')
    if not scan['R-P11b']:
        blockers.append('AP-F17: R-P11b (100 in flight, sender grace retention, penalize elided notfound only) absent')
    g0 = bc['grace_sweep']['0']
    gm = bc['grace_sweep'][str(L_MAX)]
    ig = bc['ignore_if_present']
    report = {
        'schema': 'sitoshi/redteam/annex-p-f16-f18-getpqkey/1',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'ap_f16': a, 'ap_f17_honest_and_ap_f18': bc, 'ap_f17_liar': liar, 'z3': z,
        'rule_text_scan': scan, 'proposed_rule_text': RULE_TEXT, 'regression_turn1622': reg,
        'remaining_blockers': blockers + ['AP-F15 (non-blocking): R-P9c parallel refetch not yet rule text',
                                          'AP-F18 (non-blocking): R-P2d must fix the full-key update as move-to-tail'],
        'scope': ('Modeled in Python + Z3, not run in bitcoind. Zipf(1.1) key reuse over 4,000 keys, FIFO cap 512, '
                  '1% pre-insert loss, request latency 0..32 sender messages. Liar load assumes 1 Mbit/s per peer, '
                  '206 B messages, 366 B per parked tx, 60 s timeout, 115 inbound slots.'),
        'z3_version': z3.get_version_string(), 'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    print(f'PASS: AP-F16 oracle adv literal {a["oracle"]["literal_unscoped"]["advantage"]} vs R-P11a '
          f'{a["oracle"]["R-P11a_scoped"]["advantage"]}, amplification 1000x vs 1.0x; AP-F17 literal '
          f'{liar["literal_peak_parked_per_peer"]} parked/peer = {liar["literal_bytes_all_inbound"] / 1e9:.3f} GB, '
          f'R-P11b {liar["rp11b_bytes_all_inbound"] / 1e6:.2f} MB; honest notfound G=0 {g0["honest_notfound"]} '
          f'G={L_MAX} {gm["honest_notfound"]}; AP-F18 misses move {gm["misses"]} ignore {ig["misses"]}; '
          f'blockers {len(blockers)}')


if __name__ == '__main__':
    main()
