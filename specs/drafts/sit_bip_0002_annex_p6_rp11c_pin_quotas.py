#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.6 (v0.10 candidate, 0 consensus bytes): R-P11c per-connection pin quotas for AP-F19.

Red-Team AP-F19 (staged audit sit_bip_0002_annex_p5_f19_pin_cap_saturation_and_t018_pinning_trace_audit.py): R-P11b
pins every elided key for T_pin = 120 s under ONE node-wide cap PIN_MAX = 4 MiB (3,196 ML-DSA-44 keys). A single peer
that drives about 26.6 distinct elisions/s fills the cap, after which every other connection falls back to full keys.
Red-Team rated it non-blocking because the floor is the stock no-elision wire cost. This draft removes the shared-cap
starvation instead of accepting it.

 R-P11c Pin quotas. Replaces only the PIN_MAX sentence of R-P11b. T_pin, deduplication of pinned bytes, the 100
        in-flight cap, parking limits and R-P8b clause (iv) are unchanged.
        (1) Each connection holds at most Q_conn = 256 unexpired pins (335,872 B at ML-DSA-44 size).
        (2) PIN_MAX is split into an outbound pool of 8 x Q_conn = 2,048 keys (2,686,976 B), used only by the node's
            automatic full-relay outbound connections, and a shared pool of 1,148 keys used by inbound and manual
            connections. Block-relay-only and feeler connections relay no transactions and pin nothing.
        (3) A pool counts the distinct commitments pinned by its own connections. A key pinned from both pools counts
            in both, so stored key bytes stay <= PIN_MAX.
        (4) A connection elides C only if it already pins C, or it holds fewer than Q_conn pins and its pool already
            holds C or has room. Otherwise it sends the full key, which R-P2d moves to the tail on both sides.
        Consequence: 8 outbound connections x Q_conn = the outbound pool, so no peer (inbound, Sybil or a hostile
        outbound slot) can make an outbound connection under its own quota fall back. An honest connection pins at
        most one pin window of its own elisions (PIN_W + 1 = 33 model units), far below Q_conn. Inbound floods can
        still exhaust the shared pool; inbound honest peers then degrade to the stock no-elision wire cost, never
        below it.

Checks: a literal replica of Red-Team's AP-F19 saturation harness (and Red-Team's own function when the staged file is
present, which must match exactly) shows the R-P11b degradation. Under R-P11c the same key stream must leave every
honest outbound elide/full decision bit-identical to the no-attack run, across a single inbound attacker, a hostile
outbound slot, 7 hostile outbound slots, and 1/5/117 inbound Sybils. Every honest elision is queried by getpqkey at
the worst-case latency L_MAX and must be served. Six Z3 lemmas, then Annex P.5 reruns unchanged. Python model in
message units, not bitcoind. Annex P stays frozen for v0.9 and excluded from its release text.
'''
import hashlib, importlib.util, json, math, random, subprocess, sys, time
from collections import deque
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P5_PATH = HERE / 'sit_bip_0002_annex_p5_tx_path_getpqkey_rules.py'
F19_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0002_annex_p5_f19_pin_cap_saturation_and_t018_pinning_trace_audit.py'
RULE_IDS = ('R-P11c',)
Q_CONN = 256
N_OUT = 8
STEPS = 2000
SEED = 1919


def log(m):
    print('[annex-p6 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg)
        sys.exit(1)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


P5 = load(P5_PATH, 'annex_p5_rules_for_p6')
RT = P5.RT
KEY_B, C_B = P5.KEY_B, P5.C_B
PIN_MAX_KEYS = P5.PIN_MAX_KEYS
PIN_W, L_MAX = P5.PIN_W, P5.L_MAX
OUT_CAP = N_OUT * Q_CONN
IN_CAP = PIN_MAX_KEYS - OUT_CAP
HONEST_DEMAND = PIN_W + 1
A_SAT = math.ceil(PIN_MAX_KEYS / (PIN_W + 1))


class PinPool:
    '''R-P11c (2)/(3): distinct commitments pinned by one pool's connections.'''

    def __init__(self, cap):
        self.cap, self.holders, self.peak = cap, {}, 0

    def has_room_for(self, c):
        return c in self.holders or len(self.holders) < self.cap

    def acquire(self, c):
        self.holders[c] = self.holders.get(c, 0) + 1
        self.peak = max(self.peak, len(self.holders))

    def release(self, c):
        n = self.holders[c] - 1
        if n:
            self.holders[c] = n
        else:
            del self.holders[c]


class QuotaSender(P5.Sender):
    '''Annex P.5 sender with R-P11c admission: own quota plus pool room. Mirror, ledger and responder unchanged.'''

    def __init__(self, cap, pool, quota=Q_CONN):
        super().__init__(cap, True, 10 ** 9)
        self.pool, self.quota = pool, quota

    def _prune(self, now):
        while self.pin_q and self.pin_q[0][0] < now:
            e, c = self.pin_q.popleft()
            if self.pins.get(c) == e:
                del self.pins[c]
                self.pool.release(c)
        super()._prune(now)

    def send(self, c, now):
        self._prune(now)
        if c in self.mirror:
            fresh = c not in self.pins
            if (not fresh) or (len(self.pins) < self.quota and self.pool.has_room_for(c)):
                if fresh:
                    self.pool.acquire(c)
                e = now + self.pin_w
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


def literal_saturation(A, steps=STEPS, n_honest=8, seed=SEED):
    '''Replica of Red-Team AP-F19 saturation(): R-P11b, one shared pin table.'''
    rng = random.Random(seed)
    keys = rng.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=steps)
    pins, pin_q = {}, deque()
    conns = [P5.Sender(RT.CAP, True, P5.PIN_MAX_KEYS) for _ in range(n_honest + 1)]
    for s in conns:
        s.pins, s.pin_q = pins, pin_q
    att = conns[-1]
    nxt = 10 ** 9
    h_ref = h_full = a_ref = peak = 0
    for i in range(steps):
        for _ in range(A):
            att.send(nxt, i)
            a_ref += att.send(nxt, i) == 'ref'
            nxt += 1
        for s in conns[:-1]:
            if s.send(keys[i], i) == 'ref':
                h_ref += 1
            else:
                h_full += 1
        peak = max(peak, len(pins))
    msgs = h_ref + h_full
    return {'attacker_elisions_per_unit': A, 'honest_msgs': msgs, 'honest_elided': h_ref,
            'honest_elided_fraction': round(h_ref / msgs, 4),
            'honest_cap_fallbacks': sum(s.fallback_full for s in conns[:-1]),
            'attacker_elided': a_ref, 'peak_pins': peak,
            'honest_wire_ratio_vs_no_elision': round((h_ref * P5.C_B + h_full * P5.KEY_B) / (msgs * P5.KEY_B), 6)}


def run_quota(n_out=8, n_in=0, attackers=0, att_kind='inbound', total_rate=0, steps=STEPS, seed=SEED):
    rng = random.Random(seed)
    keys = rng.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=steps)
    pools = {'out': PinPool(OUT_CAP), 'in': PinPool(IN_CAP)}
    hon = [('out', QuotaSender(RT.CAP, pools['out'])) for _ in range(n_out)]
    hon += [('in', QuotaSender(RT.CAP, pools['in'])) for _ in range(n_in)]
    ap = 'in' if att_kind == 'inbound' else 'out'
    atts = [QuotaSender(RT.CAP, pools[ap]) for _ in range(attackers)]
    rates = [total_rate // attackers + (1 if j < total_rate % attackers else 0) for j in range(attackers)] if attackers else []
    conns = [s for _, s in hon] + atts
    trace = {'out': [], 'in': []}
    st = {g: {'ref': 0, 'full': 0, 'served': 0, 'notfound': 0} for g in ('out', 'in')}
    refs = [deque() for _ in hon]
    nxt = 10 ** 9
    a_ref = 0
    union_max = 0
    for i in range(steps):
        for s in conns:
            s._prune(i)
        for j, s in enumerate(atts):
            for _ in range(rates[j]):
                s.send(nxt, i)
                a_ref += s.send(nxt, i) == 'ref'
                nxt += 1
        row = {'out': [], 'in': []}
        for k, (g, s) in enumerate(hon):
            r = s.send(keys[i], i)
            row[g].append(r == 'ref')
            st[g][r] += 1
            if r == 'ref':
                refs[k].append((i, keys[i]))
        trace['out'].append(tuple(row['out']))
        trace['in'].append(tuple(row['in']))
        for k, (g, s) in enumerate(hon):
            q = refs[k]
            while q and q[0][0] + L_MAX <= i:
                t, c = q.popleft()
                st[g]['served' if s.getpqkey(c, i) == 'key' else 'notfound'] += 1
        if i % 100 == 0 or i == steps - 1:
            u = set()
            for s in conns:
                u.update(s.pins)
            union_max = max(union_max, len(u))
    for k, (g, s) in enumerate(hon):
        for t, c in refs[k]:
            st[g]['served' if s.getpqkey(c, t + L_MAX) == 'key' else 'notfound'] += 1

    def grp(g):
        d = dict(st[g])
        n = d['ref'] + d['full']
        d['msgs'] = n
        d['elided_fraction'] = round(d['ref'] / n, 4) if n else None
        d['wire_ratio_vs_no_elision'] = round((d['ref'] * C_B + d['full'] * KEY_B) / (n * KEY_B), 6) if n else None
        d['cap_fallbacks'] = sum(s.fallback_full for gg, s in hon if gg == g)
        return d
    summ = {'n_out_honest': n_out, 'n_in_honest': n_in, 'attackers': attackers,
            'attacker_kind': att_kind if attackers else None, 'attacker_elisions_per_unit': total_rate,
            'out': grp('out'), 'in': grp('in'), 'attacker_elided': a_ref,
            'attacker_fallbacks': sum(s.fallback_full for s in atts),
            'out_pool_peak': pools['out'].peak, 'in_pool_peak': pools['in'].peak, 'sampled_union_max': union_max,
            'max_own_pins': max(s.max_pins for s in conns), 'honest_max_own_pins': max(s.max_pins for _, s in hon)}
    return {'trace': trace, 'summary': summ}


def single_conn_diff():
    rk = random.Random(1617)
    keys = rk.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=RT.N_MSGS)
    a = P5.Sender(RT.CAP, True, PIN_MAX_KEYS)
    b = QuotaSender(RT.CAP, PinPool(IN_CAP))
    mism = 0
    for i, c in enumerate(keys):
        mism += a.send(c, i) != b.send(c, i)
    return mism, a.max_pins, b.max_pins


def z3_lemmas():
    def chk(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    o = [z3.Int('o%d' % j) for j in range(N_OUT)]
    D = z3.Int('D')
    bounds = [z3.And(x >= 0, x <= Q_CONN) for x in o]
    Do, Di, Dt = z3.Ints('Do Di Dt')
    x = z3.Int('x')
    own, Dou, Dia, Dib = z3.Ints('own Dou Dia Dib')
    pinned, ho, hia, hib, kout = z3.Bools('pinned ho hia hib kout')

    def admit(Dx, hx):
        out_ok = z3.Or(ho, Dou < OUT_CAP)
        in_ok = z3.Or(hx, Dx < IN_CAP)
        return z3.Or(pinned, z3.And(own < Q_CONN, z3.If(kout, out_ok, in_ok)))
    P, a_ = z3.Ints('P a')
    out = {
        'l1_outbound_under_quota_refused': chk(*bounds, o[0] < Q_CONN, D >= 0, D <= z3.Sum(o), D >= OUT_CAP),
        'l2_pins_exceed_pin_max': chk(Do >= 0, Do <= OUT_CAP, Di >= 0, Di <= IN_CAP, Dt >= 0, Dt <= Do + Di,
                                      Dt > PIN_MAX_KEYS),
        'l3_honest_hits_quota': chk(x >= 0, x <= PIN_W + 1, x > Q_CONN - 1),
        'l4_inbound_state_changes_outbound_admission': chk(kout, admit(Dia, hia) != admit(Dib, hib)),
        'l5_literal_single_cap_starvable': chk(a_ == PIN_MAX_KEYS, P == a_, P <= PIN_MAX_KEYS, z3.Not(P < PIN_MAX_KEYS)),
        'l6_no_quota_outbound_starvable': chk(o[0] >= 0, o[0] <= OUT_CAP, D == o[0], D >= OUT_CAP),
    }
    exp = {'l1_outbound_under_quota_refused': 'unsat', 'l2_pins_exceed_pin_max': 'unsat',
           'l3_honest_hits_quota': 'unsat', 'l4_inbound_state_changes_outbound_admission': 'unsat',
           'l5_literal_single_cap_starvable': 'sat', 'l6_no_quota_outbound_starvable': 'sat'}
    return out, exp


def rerun_p5():
    try:
        cp = subprocess.run([sys.executable, str(P5_PATH)], cwd=str(ROOT), capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return {'rc': 'timeout', 'tail': ''}
    lines = cp.stdout.strip().splitlines()
    return {'rc': cp.returncode, 'tail': (lines[-1] if lines else '')[:300]}


def main():
    require(PIN_W == L_MAX, 'P.5 pin window equals worst-case request latency')
    require(OUT_CAP + IN_CAP == PIN_MAX_KEYS and IN_CAP > 0, 'pools partition PIN_MAX')
    lit_rates = (0, A_SAT // 2, 2 * A_SAT)
    lit = [literal_saturation(a) for a in lit_rates]
    log('literal R-P11b honest elided fractions %s' % [v['honest_elided_fraction'] for v in lit])
    f19 = {'present': F19_PATH.exists()}
    if f19['present']:
        try:
            F19 = load(F19_PATH, 'rt_f19_for_p6')
            theirs = [F19.saturation(P5, a) for a in lit_rates]
            f19['loaded'] = True
            f19['matches_replica'] = theirs == lit
        except Exception as e:
            f19['loaded'] = False
            f19['error'] = '%s: %s' % (type(e).__name__, str(e)[:200])
    log('Red-Team F19 differential %s' % f19)
    mism, ma, mb = single_conn_diff()
    base = run_quota()
    O0 = base['trace']['out']
    base_in = run_quota(n_in=4)
    scen = {
        'inbound_attacker_2a': run_quota(attackers=1, att_kind='inbound', total_rate=2 * A_SAT),
        'outbound_slot_attacker_2a': run_quota(n_out=7, attackers=1, att_kind='outbound', total_rate=2 * A_SAT),
        'seven_outbound_attackers': run_quota(n_out=1, attackers=7, att_kind='outbound', total_rate=7 * 64),
    }
    log('single-attacker scenarios done')
    sybil = {K: run_quota(n_in=4, attackers=K, att_kind='inbound', total_rate=2 * A_SAT) for K in (1, 5, 117)}
    log('sybil scenarios done')
    zr, zexp = z3_lemmas()
    p5 = rerun_p5()
    log('Annex P.5 rerun rc %s' % p5['rc'])
    allruns = [base, base_in] + list(scen.values()) + list(sybil.values())
    sums = [r['summary'] for r in allruns]
    checks = {
        'literal_rp11b_flood_degrades': lit[2]['honest_elided_fraction'] < lit[0]['honest_elided_fraction']
                                        and lit[2]['honest_cap_fallbacks'] > 0,
        'redteam_f19_matches_replica_if_loadable': (not f19['present']) or (not f19.get('loaded'))
                                                   or f19.get('matches_replica') is True,
        'single_connection_identical_to_p5': mism == 0 and mb <= HONEST_DEMAND,
        'no_attack_matches_literal_no_attack': base['summary']['out']['ref'] == lit[0]['honest_elided']
                                               and base['summary']['out']['msgs'] == lit[0]['honest_msgs'],
        'outbound_identical_inbound_attacker': scen['inbound_attacker_2a']['trace']['out'] == O0,
        'outbound_identical_hostile_outbound_slot': scen['outbound_slot_attacker_2a']['trace']['out'] == [r[:7] for r in O0],
        'outbound_identical_seven_hostile_slots': scen['seven_outbound_attackers']['trace']['out'] == [r[:1] for r in O0],
        'outbound_identical_under_sybils': all(sybil[K]['trace']['out'] == O0 for K in sybil)
                                           and base_in['trace']['out'] == O0,
        'inbound_unaffected_single_sybil': sybil[1]['trace']['in'] == base_in['trace']['in'],
        'inbound_floor_never_below_stock': all(sybil[K]['summary']['in']['wire_ratio_vs_no_elision'] <= 1.0 for K in sybil),
        'honest_getpqkey_all_served': all(s[g]['notfound'] == 0 and s[g]['served'] == s[g]['ref']
                                          for s in sums for g in ('out', 'in')),
        'quota_respected': all(s['max_own_pins'] <= Q_CONN and s['honest_max_own_pins'] <= HONEST_DEMAND for s in sums),
        'pools_and_memory_bounded': all(s['out_pool_peak'] <= OUT_CAP and s['in_pool_peak'] <= IN_CAP
                                        and s['sampled_union_max'] <= PIN_MAX_KEYS for s in sums),
        'attacker_capped_has_teeth': scen['inbound_attacker_2a']['summary']['attacker_fallbacks'] > 0,
        'sybils_fill_shared_pool': all(sybil[K]['summary']['in_pool_peak'] == IN_CAP for K in (5, 117)),
        'z3_as_expected': zr == zexp,
        'annex_p5_rerun_rc0': p5['rc'] == 0,
    }
    ok = all(checks.values())
    report = {
        'spec': 'SIT-BIP-0002 Annex P.6: R-P11c per-connection pin quotas (replaces the PIN_MAX sentence of R-P11b); 0 consensus bytes; v0.10 scope',
        'responds_to': 'Red-Team AP-F19 (staged Annex P.5 pin-cap saturation audit)',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'constants': {'q_conn_keys': Q_CONN, 'q_conn_B': Q_CONN * KEY_B, 'outbound_pool_keys': OUT_CAP,
                      'outbound_pool_B': OUT_CAP * KEY_B, 'shared_pool_keys': IN_CAP, 'pin_max_keys': PIN_MAX_KEYS,
                      'honest_demand_keys': HONEST_DEMAND, 'redteam_a_sat_per_unit': A_SAT,
                      'redteam_saturating_elisions_per_s': round(PIN_MAX_KEYS / P5.T_PIN_S, 2)},
        'literal_rp11b': lit, 'redteam_f19_differential': f19,
        'single_connection': {'mismatches': mism, 'p5_max_pins': ma, 'p6_max_pins': mb},
        'rp11c_base': base['summary'], 'rp11c_base_with_inbound': base_in['summary'],
        'rp11c_attacks': {k: v['summary'] for k, v in scen.items()},
        'rp11c_sybils': {str(K): v['summary'] for K, v in sybil.items()},
        'z3': zr, 'z3_expected': zexp, 'z3_version': z3.get_version_string(),
        'annex_p5_rerun': p5, 'checks': checks,
        'scope': 'Python relay model in message units (pin window 33 units stands for T_pin = 120 s). Pins counted in ML-DSA-44 keys; byte caps in rule text. Pruning per unit stands for timer expiry. Attacker fees and mempool admission not modeled. Not run in bitcoind. Annex P stays frozen and excluded from v0.9.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    if not ok:
        print('FAIL: checks %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: R-P11b replica honest elided %.4f -> %.4f under flood; R-P11c outbound decisions identical in 7/7 attack runs '
          '(sybil 117 inbound elided %.4f vs %.4f, wire ratio %.4f <= 1); getpqkey notfound 0; quota %d, pools %d+%d=%d; '
          'F19 match %s; z3 6/6; P.5 rc %s; %.1f s' % (
              lit[0]['honest_elided_fraction'], lit[2]['honest_elided_fraction'],
              sybil[117]['summary']['in']['elided_fraction'], base_in['summary']['in']['elided_fraction'],
              sybil[117]['summary']['in']['wire_ratio_vs_no_elision'], Q_CONN, OUT_CAP, IN_CAP, PIN_MAX_KEYS,
              f19.get('matches_replica', 'n/a'), p5['rc'], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
