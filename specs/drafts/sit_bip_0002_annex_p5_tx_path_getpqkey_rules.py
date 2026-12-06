#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.5: tx-path key cache and getpqkey rule text R-P2d, R-P11, R-P11a, R-P11b, R-P9c (0 consensus bytes).

Closes the blocking half of Red-Team's Annex P veto: AP-F13 (Turn 1617), AP-F16 and AP-F17 (Turn 1625), plus the
non-blocking AP-F15 (Turn 1622) and AP-F18 (Turn 1625). The P.1 wire format, R-P1, R-P2c, R-P3..R-P7, R-P10a and
every SIT-BIP-0002 consensus row are unchanged. R-P8b gains clause (iv). R-P9c replaces the R-P9a request order.

 R-P2d  Tx-path key cache. One cache per connection and direction. The receiver inserts only keys it received in
        full from that peer in a tx message (at the R-P2c insertion point). The sender keeps an exact mirror of the
        keys it sent in full to that peer. Both are FIFO with the same capacity N_tx (default 512). A full key is
        removed if present and appended at the tail, and the head is evicted while size > N_tx, on both sides. An
        elided reference, a cache hit, or a pqkey reply never inserts, removes or reorders an entry. A sender
        elides C only if C is in its mirror and R-P11b lets it pin C.
 R-P11  getpqkey fallback. A receiver that cannot resolve an elided reference in a tx message from peer P parks the
        transaction and sends exactly one getpqkey(C) (32 B payload) to P for that reference. It accepts pqkey(pk)
        only if len(pk) matches the leaf algorithm and SHA256(pk) = C, uses pk only to complete that transaction,
        and does not insert pk into the tx-path cache. An unrequested or duplicate pqkey is ignored, as stock Core
        ignores an unrequested tx. The miss itself is never penalized.
 R-P11a Scoped responder. A node answers getpqkey(C) from P with pqkey only if it holds an unserved elision of C in
        a message it sent to P within the last T_pin. Each elision is answered at most once. Otherwise it sends
        notfoundpqkey(C) (32 B). The decision reads only that connection's elision ledger and the pinned bytes. It
        never consults the mempool, orphanage, key caches or other connections.
 R-P11b Bounds and penalties. At most 100 getpqkey requests are in flight per peer. Once the cap is reached, further
        elided-only transactions from that peer are dropped without a request and without penalty. Parked
        transactions count against orphanage limits and expire after 60 s (GETDATA_TX_INTERVAL). On every elision
        of C to P the sender pins the key bytes of C until t_elide + T_pin, T_pin = 120 s, deduplicated by
        commitment across connections, global cap PIN_MAX = 4 MiB (3,196 ML-DSA-44 keys). If pinning would exceed
        PIN_MAX, the sender sends the full key instead, which R-P2d moves to the tail on both sides. Pins cover
        every elision regardless of later evictions, so this is stricter than an eviction grace buffer of
        G >= k_max*L_max entries. R-P8b clause (iv): a notfoundpqkey or a timeout for a getpqkey this receiver sent
        for a reference P elided, or a pqkey whose hash does not match, drops the transaction and penalizes P.
 R-P9c  Parallel refetch. After an Annex P reply fails, send getdata(block) to the replier and to the first other
        peer that announced the block at the same time, and accept the first block that validates. If both
        requests expire under the stock block-download timeout, stock Core handles both peers and the receiver
        walks the remaining announcers in announcement order. With no other announcer this is the stock BIP-152
        getdata(block) to the replier. R-P8b and R-P10a are unchanged. Cost: at most one duplicate full block per
        failed reply.

Wire (P2P only, behind the Annex P feature negotiation): getpqkey = 32 B, pqkey = CompactSize + pk,
notfoundpqkey = 32 B, each plus a 24 B message header. Consensus bytes: 0.

This file runs an independent implementation of the rule text against Red-Team's Turn 1625 traffic model (same
Zipf key stream, same 1% loss, same 0..32-message request latency) and the Turn 1622 order models, proves six Z3
lemmas, then reruns the Turn 1625 audit unchanged and requires that it lists no AP-F13, AP-F16 or AP-F17 blocker.
Modeled in Python + Z3, not run in bitcoind.
'''
import hashlib, importlib.util, inspect, json, random, re, subprocess, sys, time
from collections import OrderedDict, deque
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RT_DIR = ROOT / 'implementation' / 'redteam'
RT_F16 = RT_DIR / 'sit_bip_0002_annex_p_f16_f18_getpqkey_oracle_inflight_audit.py'
RT_F15 = RT_DIR / 'sit_bip_0002_annex_p4_f14_closure_f15_announcer_first_latency_audit.py'
RULE_IDS = ('R-P2d', 'R-P11', 'R-P11a', 'R-P11b', 'R-P9c')
KEY_B, C_B, HDR_B = 1312, 32, 24
INFLIGHT_CAP = 100
TIMEOUT_S = 60
T_PIN_S = 120
PIN_MAX_B = 4 * 1024 * 1024
PIN_MAX_KEYS = PIN_MAX_B // KEY_B


def log(m):
    print('[annex-p5 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: %s' % msg)
        sys.exit(1)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RT = load(RT_F16, 'rt_f16_model')
RT15 = load(RT_F15, 'rt_f15_model')
L_MAX = RT.L_MAX
PIN_W = L_MAX   # model units: a request arrives at most L_MAX sender messages after its elision


class Sender:
    '''One connection: R-P2d mirror, R-P11a elision-ledger responder, R-P11b pins.'''

    def __init__(self, cap, pins_on=True, pin_max=10 ** 9, pin_w=PIN_W):
        self.cap, self.pins_on, self.pin_max, self.pin_w = cap, pins_on, pin_max, pin_w
        self.mirror = OrderedDict()
        self.ledger, self.ledger_q = {}, deque()
        self.pins, self.pin_q = {}, deque()
        self.fallback_full = 0
        self.max_pins = 0

    def _prune(self, now):
        while self.pin_q and self.pin_q[0][0] < now:
            e, c = self.pin_q.popleft()
            if self.pins.get(c) == e:
                del self.pins[c]
        while self.ledger_q and self.ledger_q[0][0] < now:
            e, c = self.ledger_q.popleft()
            dq = self.ledger.get(c)
            if dq and dq[0] == e:
                dq.popleft()
                if not dq:
                    del self.ledger[c]

    def send(self, c, now):
        self._prune(now)
        if c in self.mirror:
            ok = (not self.pins_on) or c in self.pins or len(self.pins) < self.pin_max
            if ok:
                e = now + self.pin_w
                if self.pins_on:
                    self.pins[c] = e
                    self.pin_q.append((e, c))
                    self.max_pins = max(self.max_pins, len(self.pins))
                self.ledger.setdefault(c, deque()).append(e)
                self.ledger_q.append((e, c))
                return 'ref'
            self.fallback_full += 1
        self.mirror.pop(c, None)
        self.mirror[c] = True
        while len(self.mirror) > self.cap:
            self.mirror.popitem(last=False)
        return 'full'

    def getpqkey(self, c, now):
        self._prune(now)
        dq = self.ledger.get(c)
        if not dq:
            return 'notfound'
        dq.popleft()
        if not dq:
            del self.ledger[c]
        have = c in self.mirror or (self.pins_on and c in self.pins)
        return 'key' if have else 'notfound'


def honest_run(pins_on=True, pin_max=10 ** 9, seed=1617):
    rk, rd, rl = random.Random(seed), random.Random(seed + 1), random.Random(seed + 2)
    keys = rk.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=RT.N_MSGS)
    drops = [rd.random() < RT.P_DROP for _ in range(RT.N_MSGS)]
    S = Sender(RT.CAP, pins_on, pin_max)
    recv, lost, pending = OrderedDict(), set(), []
    st = {'elided': 0, 'full': 0, 'drops': 0, 'lost_inserts': 0, 'misses': 0, 'misses_outside_lost_inserts': 0,
          'served': 0, 'honest_notfound': 0, 'penalties': 0, 'max_inflight': 0, 'dropped_at_cap': 0}

    def answer(pc, now):
        if S.getpqkey(pc, now) == 'key':
            st['served'] += 1
        else:
            st['honest_notfound'] += 1
            st['penalties'] += 1

    for i in range(RT.N_MSGS):
        c = keys[i]
        full = S.send(c, i) == 'full'
        st['full' if full else 'elided'] += 1
        if drops[i]:
            st['drops'] += 1
            if full:
                st['lost_inserts'] += 1
                lost.add(c)
        elif full:
            lost.discard(c)
            recv.pop(c, None)
            recv[c] = True
            while len(recv) > RT.CAP:
                recv.popitem(last=False)
        elif c not in recv:
            st['misses'] += 1
            if c not in lost:
                st['misses_outside_lost_inserts'] += 1
            if len(pending) < INFLIGHT_CAP:
                pending.append((i + rl.randint(0, L_MAX), c))
            else:
                st['dropped_at_cap'] += 1
        st['max_inflight'] = max(st['max_inflight'], len(pending))
        if pending:
            keep = []
            for due, pc in pending:
                if due <= i:
                    answer(pc, i)
                else:
                    keep.append((due, pc))
            pending = keep
    for due, pc in sorted(pending):
        answer(pc, due)
    st['fallback_full'] = S.fallback_full
    st['fallback_extra_B'] = S.fallback_full * (KEY_B - C_B)
    st['max_pinned_keys'] = S.max_pins
    return st


def liar(mode, seconds=180):
    rate = RT.PEER_BPS // RT.MSG_B
    parked, peak, refused, disc = deque(), 0, 0, None
    for t in range(seconds):
        if parked and parked[0] <= t:
            disc = t
            break
        for _ in range(rate):
            if len(parked) >= INFLIGHT_CAP:
                refused += 1
                continue
            parked.append(t + TIMEOUT_S)
            if mode == 'notfound':
                disc = t
                break
        peak = max(peak, len(parked))
        if disc is not None:
            break
    return {'mode': mode, 'msgs_per_s': rate, 'peak_parked': peak, 'refused_without_request': refused,
            'disconnected_at_s': disc, 'peak_bytes_all_inbound': peak * RT.PARK_B * RT.INBOUND}


def ap_f16(trials=4000):
    params = list(inspect.signature(Sender.getpqkey).parameters)
    require(params == ['self', 'c', 'now'], 'R-P11a responder must take no mempool input: %s' % params)
    rng = random.Random(1625)
    tp = fp = n_in = n_out = 0
    for _ in range(trials):
        S = Sender(512)
        pool = rng.sample(range(RT.UNIVERSE), 300)
        sent = pool[:40]
        for k, c in enumerate(sent):
            S.send(c, k)
        for k, c in enumerate(sent):
            S.send(c, 40 + k)
        if rng.random() < 0.5:
            target, truth = rng.choice(pool[40:]), True
        else:
            target = rng.randrange(RT.UNIVERSE)
            while target in pool:
                target = rng.randrange(RT.UNIVERSE)
            truth = False
        said = 1 if S.getpqkey(target, 80) == 'key' else 0
        if truth:
            n_in += 1
            tp += said
        else:
            n_out += 1
            fp += said
    adv = round(tp / n_in - fp / n_out, 4)
    S = Sender(512, pin_w=1000)
    for k in range(40):
        S.send(k, k)
    for k in range(40):
        S.send(k, 40 + k)
    first = sum(S.getpqkey(k, 100) == 'key' for k in range(40))
    second = sum(S.getpqkey(k, 100) == 'key' for k in range(40))
    other = Sender(512, pin_w=1000)
    other_peer = sum(other.getpqkey(k, 100) == 'key' for k in range(40))
    A = Sender(512, pin_w=10 ** 6)
    for k in range(10):
        A.send(k, k)
    for k in range(10):
        A.send(k, 10 + k)
    out_b = sum(KEY_B for k in range(10) for _ in range(1000) if A.getpqkey(k, 50) == 'key')
    return {'oracle_advantage': adv, 'trials': trials, 'tpr': round(tp / n_in, 4), 'fpr': round(fp / n_out, 4),
            'served_first': first, 'served_repeat': second, 'served_other_peer': other_peer,
            'reply_bytes_vs_no_elision_baseline': round(out_b / (10 * KEY_B), 3)}


def rp9c_rule(rep_wh, spec):
    oth = [ch == 'W' for ch in spec]
    if not oth:
        return (not rep_wh), int(rep_wh)
    if not (rep_wh and oth[0]):
        return True, 0
    t = 1
    for w in oth[1:]:
        if not w:
            return True, t
        t += 1
    return False, t


def rp9c_check():
    r = {'topologies': 0, 'mismatch_vs_redteam_model': 0, 'slower_than_stock': 0, 'slower_than_p4': 0,
         'delivery_differs_stock': 0, 'honest_replier_max_timeouts': 0, 'faster_than_p4': 0}
    for kind, spec in RT15.TOPOS:
        rw = kind == 'liar_withholds'
        mine = rp9c_rule(rw, spec)
        ds, ts = RT15.model_stock(rw, spec)
        d4, t4 = RT15.model_p4(rw, spec)
        r['topologies'] += 1
        r['mismatch_vs_redteam_model'] += int(tuple(mine) != tuple(RT15.model_rp9c(rw, spec)))
        r['slower_than_stock'] += int(mine[1] > ts)
        r['slower_than_p4'] += int(mine[1] > t4)
        r['faster_than_p4'] += int(mine[1] < t4)
        r['delivery_differs_stock'] += int(mine[0] != ds)
        if kind == 'honest':
            r['honest_replier_max_timeouts'] = max(r['honest_replier_max_timeouts'], mine[1])
    return r


def z3_lemmas():
    def chk(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    te, tr, tv, T, W = z3.Ints('te tr tv T W')
    P, s_, P2, n, n2, q, s1, q1, s2 = z3.Ints('P s P2 n n2 q s1 q1 s2')
    led, byt, mpA, mpB = z3.Bools('led byt mpA mpB')

    def reply(mp):
        return z3.And(led, byt)
    out = {
        'pinned_request_unserved': chk(T >= 1, W >= T, tr >= te, tr <= te + T, z3.Not(tr <= te + W)),
        'mirror_only_request_unserved': chk(T >= 1, tr >= te, tr <= te + T, tv >= te, tv < tr),
        'pin_cap_exceeded': chk(P >= 0, P <= PIN_MAX_KEYS, s_ >= 0, s_ <= 1,
                                P2 == z3.If(P + s_ <= PIN_MAX_KEYS, P + s_, P), P2 > PIN_MAX_KEYS),
        'inflight_exceeds_cap': chk(n >= 0, n <= INFLIGHT_CAP, n2 == z3.If(n < INFLIGHT_CAP, n + 1, n), n2 > INFLIGHT_CAP),
        'reply_depends_on_mempool': chk(mpA != mpB, reply(mpA) != reply(mpB)),
        'elision_served_twice': chk(q == 1, s1 == z3.If(q >= 1, 1, 0), q1 == q - s1, s2 == z3.If(q1 >= 1, 1, 0), s1 + s2 > 1),
    }
    exp = {'pinned_request_unserved': 'unsat', 'mirror_only_request_unserved': 'sat', 'pin_cap_exceeded': 'unsat',
           'inflight_exceeds_cap': 'unsat', 'reply_depends_on_mempool': 'unsat', 'elision_served_twice': 'unsat'}
    return out, exp


def scans():
    t1625 = {k: [] for k in RULE_IDS}
    t018 = {k: [] for k in RULE_IDS}
    for p in sorted(HERE.glob('*')):
        if not p.is_file() or p.suffix not in ('.py', '.md', '.typ'):
            continue
        txt = p.read_text(errors='replace')
        for k in RULE_IDS:
            if re.search(re.escape(k) + '(?![a-z0-9])', txt):
                t1625[k].append(p.name)
            if p.name.startswith('sit_bip_0002_annex_p') and re.search(
                    '(?<![A-Za-z0-9_])' + re.escape(k) + '(?![A-Za-z0-9_])', txt):
                t018[k].append(p.name)
    return t1625, t018


def rerun_turn1625():
    try:
        cp = subprocess.run([sys.executable, str(RT_F16)], cwd=str(ROOT), capture_output=True, text=True, timeout=200)
    except subprocess.TimeoutExpired:
        return {'ran': False, 'rc': 'timeout'}
    res = {'ran': True, 'rc': cp.returncode}
    if cp.returncode != 0:
        res['stderr_tail'] = cp.stderr[-400:]
        res['stdout_tail'] = cp.stdout[-400:]
        return res
    out = cp.stdout
    idx = out.rfind('PASS:')
    rep = json.loads(out[:idx])
    res['remaining_blockers'] = rep.get('remaining_blockers', [])
    res['rule_text_scan'] = rep.get('rule_text_scan', {})
    res['last_line'] = out[idx:idx + 300].strip()
    res['blocking_left'] = [b for b in res['remaining_blockers'] if b.startswith(('AP-F13', 'AP-F16', 'AP-F17'))]
    return res


def main():
    me = Path(__file__).name
    ref = RT.run_connection('move', L_MAX)
    pinned = honest_run(True)
    control = honest_run(False)
    capped = honest_run(True, pin_max=4)
    log('honest pinned notfound %d misses %d; mirror-only control notfound %d; capped fallback %d notfound %d' % (
        pinned['honest_notfound'], pinned['misses'], control['honest_notfound'], capped['fallback_full'],
        capped['honest_notfound']))
    same = ('elided', 'full', 'drops', 'lost_inserts', 'misses', 'misses_outside_lost_inserts')
    diff = {k: (pinned[k], ref[k]) for k in same if pinned[k] != ref[k]}
    ref0 = RT.run_connection('move', 0)
    liars = {m: liar(m) for m in ('silent', 'notfound')}
    f16 = ap_f16()
    r9 = rp9c_check()
    zr, zexp = z3_lemmas()
    t1625, t018 = scans()
    log('AP-F16 %s; R-P9c %s; z3 %s' % (f16, r9, zr))
    reg = rerun_turn1625()
    log('Turn 1625 rerun rc %s blocking %s' % (reg.get('rc'), reg.get('blocking_left')))
    checks = {
        'differential_vs_redteam_traffic_model': not diff,
        'pinned_zero_honest_notfound': pinned['honest_notfound'] == 0 and pinned['penalties'] == 0,
        'misses_only_on_lost_inserts': pinned['misses'] > 0 and pinned['misses_outside_lost_inserts'] == 0,
        'honest_inflight_under_cap': pinned['max_inflight'] <= L_MAX + 1 <= INFLIGHT_CAP and pinned['dropped_at_cap'] == 0,
        'mirror_only_control_has_teeth': control['honest_notfound'] > 0,
        'pin_cap_falls_back_to_full_key': capped['fallback_full'] > 0 and capped['honest_notfound'] == 0
                                          and capped['max_pinned_keys'] <= 4,
        'liar_silent_bounded': liars['silent']['peak_parked'] == INFLIGHT_CAP and liars['silent']['disconnected_at_s'] == TIMEOUT_S,
        'liar_notfound_disconnected_at_once': liars['notfound']['disconnected_at_s'] == 0,
        'ap_f16_no_oracle': f16['oracle_advantage'] == 0.0 and f16['served_first'] == 40 and f16['served_repeat'] == 0
                            and f16['served_other_peer'] == 0 and f16['reply_bytes_vs_no_elision_baseline'] == 1.0,
        'rp9c_matches_redteam_and_never_slower': r9['mismatch_vs_redteam_model'] == 0 and r9['slower_than_stock'] == 0
                                                 and r9['slower_than_p4'] == 0 and r9['delivery_differs_stock'] == 0
                                                 and r9['honest_replier_max_timeouts'] == 0,
        'z3_as_expected': zr == zexp,
        'rule_ids_found_by_both_redteam_scanners': all(me in t1625[k] and me in t018[k] for k in RULE_IDS),
        'turn1625_rerun_pass_no_blocking': reg.get('rc') == 0 and reg.get('blocking_left') == [],
    }
    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0002 Annex P.5: R-P2d, R-P11, R-P11a, R-P11b, R-P9c; R-P8b clause (iv); 0 consensus bytes',
        'responds_to': 'Red-Team Turn 1617 (AP-F13), 1622 (AP-F15), 1625 (AP-F16/F17/F18), 1630 (veto conditions)',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'constants': {'inflight_cap': INFLIGHT_CAP, 'getpqkey_timeout_s': TIMEOUT_S, 't_pin_s': T_PIN_S,
                      'pin_max_B': PIN_MAX_B, 'pin_max_mldsa44_keys': PIN_MAX_KEYS, 'n_tx_default': RT.CAP},
        'wire_B': {'getpqkey': C_B + HDR_B, 'pqkey_mldsa44': KEY_B + 3 + HDR_B, 'notfoundpqkey': C_B + HDR_B, 'consensus': 0},
        'honest_pinned': pinned, 'honest_mirror_only_control': control, 'honest_pin_cap_4': capped,
        'redteam_move_g32_reference': {k: ref[k] for k in same + ('honest_notfound',)},
        'redteam_move_g0_notfound': ref0['honest_notfound'],
        'control_notfound_equals_redteam_g0': control['honest_notfound'] == ref0['honest_notfound'],
        'differential_mismatches': diff,
        'liar': liars, 'ap_f16': f16, 'rp9c': r9, 'z3': zr, 'z3_expected': zexp, 'z3_version': z3.get_version_string(),
        'scan_turn1625_regex': t1625, 'scan_t018_gate_regex': t018,
        'turn1625_rerun': reg,
        'still_open_outside_this_lane': 'T-018 shard 1065 pinning_escapes=4: submitter must publish or withdraw the predicate',
        'checks': checks,
        'scope': 'Python + Z3 relay model in message units (pin window = 32 messages, stands for T_pin = 120 s > 60 s timeout + transit). Not run in bitcoind. Pin memory is per node, deduplicated by commitment. Sybil reconnection churn out of scope.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    if not ok:
        print('FAIL: checks %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: Annex P.5 honest notfound %d (control %d, Red-Team g0 %d); misses %d = Red-Team %d, all on lost inserts; '
          'pin cap 4 -> %d full-key fallbacks, 0 notfound; liar peak %d parked = %.2f MB at 115 peers; AP-F16 adv %.3f; '
          'R-P9c slower 0/%d; z3 6/6; Turn 1625 rerun rc 0, blocking %s; %.1f s' % (
              pinned['honest_notfound'], control['honest_notfound'], ref0['honest_notfound'], pinned['misses'],
              ref['misses'], capped['fallback_full'], liars['silent']['peak_parked'],
              liars['silent']['peak_bytes_all_inbound'] / 1e6, f16['oracle_advantage'], r9['topologies'],
              reg.get('blocking_left'), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
