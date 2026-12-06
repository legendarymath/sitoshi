#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P.6a (v0.10 candidate, 0 consensus bytes): wall-clock sizing of the R-P11c pin quota (AP-F20).

Red-Team AP-F20 (Turn 1654): Annex P.6 justified Q_conn = 256 with "an honest connection pins at most PIN_W + 1 = 33
keys". PIN_W counted sender messages, while the rule text sets T_pin = 120 s of wall-clock time. The 33-key bound was
true by construction of the model, not a property of the rule. Red-Team's rerun with one-second steps measured Zipf
demand of 48..204 pins at 1..12 cached keys/s and found no binding rate.

R-P11c.1 replaces the "Consequence" paragraph of R-P11c. Constants and clauses (1)-(4) are unchanged.
  (a) A connection's pins at time t are the distinct commitments it elided in the closed window [t - T_pin, t]
      (T_pin + 1 = 121 one-second ticks at the rule's granularity). Eliding a key that is already pinned costs no quota.
  (b) Q_conn = 256 never changes an honest elide/full decision while that connection's distinct elided commitments per
      window stay <= Q_conn. A sufficient sustained rate is Q_conn / (T_pin + 1) = 256/121 (about 2.116) NEW distinct
      elided keys per second per connection. Repeat keys within the window are free.
  (c) Above that rate the excess keys are sent in full (R-P2d tail). Wire cost never exceeds stock Core, and no getpqkey
      miss results. Outbound isolation (8 x Q_conn = outbound pool) holds at every rate because it never refers to time.
  (d) The sentence "an honest connection pins at most PIN_W + 1 = 33 keys" is withdrawn.

Checks: Red-Team's own F20 run_wall/keystream harness (imported, not copied) drives Architect's unchanged P.6
QuotaSender with T_pin = 120 one-second steps. Two stream families:
  - Zipf cached-key candidates at 1..96 keys/s per connection (Red-Team F16 universe)
  - a worst case for honest peers: every key is new, sent once in full and elided one second later
Required: the quota binds exactly when unlimited demand exceeds Q_conn; traces are bit-identical to unlimited when it
fits; every honest elision is served by getpqkey; wire ratio <= 1; worst-case demand matches the window formula and
the 256/121 threshold; a hostile outbound slot leaves honest decisions identical to the same quota run without attack.
Z3 proves the window lemma. Red-Team F20 Part 2 and Annex P.6 rerun unchanged. Python relay model, not bitcoind.
Annex P stays frozen for v0.9 and excluded from its release text.
'''
import hashlib, importlib.util, json, math, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P6_PATH = HERE / 'sit_bip_0002_annex_p6_rp11c_pin_quotas.py'
F20_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_v09_sentence_gate_and_annex_p6_f20_wallclock_quota_audit.py'
RULE_IDS = ('R-P11c.1',)
ZIPF_RATES = (1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96)
DISTINCT_RATES = (0.5, 1, 1.5, 2, 2.25, 3, 4, 8)
HOSTILE_ZIPF = (12, 96)
HOSTILE_DISTINCT = (2, 3, 8)
SEED = 2021


def log(m):
    print('[annex-p6a %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg)
        sys.exit(1)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


require(P6_PATH.exists(), 'Annex P.6 draft missing')
require(F20_PATH.exists(), 'Red-Team AP-F20 audit missing')
P6 = load(P6_PATH, 'annex_p6_for_p6a')
F20 = load(F20_PATH, 'rt_f20_for_p6a')
RT = P6.RT
T_PIN = int(P6.P5.T_PIN_S)
Q = P6.Q_CONN
N_OUT = P6.N_OUT
OUT_CAP = P6.OUT_CAP
WIN = T_PIN + 1
SECS = F20.SECS


def distinct_stream(rate, secs=SECS, base=5 * 10 ** 8):
    '''Worst case for honest pins: every key is new, sent in full at t and elided at t + 1.'''
    per = [[] for _ in range(secs)]
    nxt = base
    for t in range(secs - 1):
        n = math.floor((t + 1) * rate) - math.floor(t * rate)
        for _ in range(n):
            per[t].append(nxt)
            per[t + 1].append(nxt)
            nxt += 1
    return per


def case(per, label, rate, hostile):
    tu, su = F20.run_wall(P6, per, 10 ** 9, 10 ** 9, T_PIN, N_OUT)
    tq, sq = F20.run_wall(P6, per, Q, OUT_CAP, T_PIN, N_OUT)
    d = su['honest_max_own_pins']
    keep = ('ref', 'full', 'served', 'notfound', 'elided_fraction', 'wire_ratio_vs_no_elision',
            'honest_cap_fallbacks', 'honest_max_own_pins', 'pool_peak')
    wu, wq = su['wire_ratio_vs_no_elision'], sq['wire_ratio_vs_no_elision']
    row = {'stream': label, 'rate': rate, 'demand_pins': d, 'unlimited_notfound': su['notfound'],
           'unlimited_elided_fraction': su['elided_fraction'], 'rp11c': {k: sq[k] for k in keep},
           'identical_to_unlimited': tq == tu, 'binds': sq['honest_cap_fallbacks'] > 0,
           'saving_retained': round((1 - wq) / (1 - wu), 4) if (wu is not None and wq is not None and wu < 1) else None}
    if hostile:
        a = 2 * math.ceil(N_OUT * Q / T_PIN)
        t7, s7 = F20.run_wall(P6, per, Q, OUT_CAP, T_PIN, N_OUT - 1)
        ta, sa = F20.run_wall(P6, per, Q, OUT_CAP, T_PIN, N_OUT - 1, attacker_rate=a)
        row['hostile_outbound_slot'] = {'attacker_keys_per_s': a, 'identical_to_quota_no_attack': ta == t7,
                                        'attacker_elided': sa['attacker_elided'],
                                        'attacker_fallbacks': sa['attacker_fallbacks'],
                                        'pool_peak': sa['pool_peak'], 'honest_notfound': sa['notfound'],
                                        'honest_served_all': sa['served'] == sa['ref']}
    log('%-8s r=%-5s demand %5d binds %-5s elided %s vs %s' % (label, rate, d, row['binds'], sq['elided_fraction'],
                                                               su['elided_fraction']))
    return row


def z3_lemmas():
    def chk(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    r = z3.Real('r')
    p = z3.Int('p')
    o = [z3.Int('o%d' % j) for j in range(N_OUT)]
    D = z3.Int('D')
    out = {
        'w1_window_rate_at_or_below_safe_never_binds': chk(r >= 0, p >= 0, p <= r * WIN, r * WIN <= Q, p > Q),
        'w2_rate_9_4_can_bind': chk(r == z3.Q(9, 4), p >= 0, p <= r * WIN, p > Q),
        'w3_outbound_under_quota_refused_any_clock': chk(*[z3.And(x >= 0, x <= Q) for x in o], o[0] < Q, D >= 0,
                                                         D <= z3.Sum(o), D >= OUT_CAP),
        'w4_one_pin_above_safe_rate_binds': chk(r == z3.Q(Q + 1, WIN), p >= 0, p <= r * WIN, p > Q),
    }
    exp = {'w1_window_rate_at_or_below_safe_never_binds': 'unsat', 'w2_rate_9_4_can_bind': 'sat',
           'w3_outbound_under_quota_refused_any_clock': 'unsat', 'w4_one_pin_above_safe_rate_binds': 'sat'}
    return out, exp


def rerun_p6():
    try:
        cp = subprocess.run([sys.executable, str(P6_PATH)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return {'rc': 'timeout', 'tail': ''}
    lines = cp.stdout.strip().splitlines()
    return {'rc': cp.returncode, 'tail': (lines[-1] if lines else '')[:300]}


def main():
    require(OUT_CAP == N_OUT * Q, 'outbound pool equals 8 x Q_conn')
    require(T_PIN == 120, 'rule text T_pin = 120 s')
    p6_sha = hashlib.sha256(P6_PATH.read_bytes()).hexdigest()
    f20_sha = hashlib.sha256(F20_PATH.read_bytes()).hexdigest()
    f20 = F20.part2()
    log('Red-Team F20 part2 first binding rate %s' % f20['first_binding_rate'])
    zipf_rows = [case(F20.keystream(RT, r, SEED), 'zipf', r, r in HOSTILE_ZIPF) for r in ZIPF_RATES]
    distinct_rows = [case(distinct_stream(r), 'distinct', r, r in HOSTILE_DISTINCT) for r in DISTINCT_RATES]
    rows = zipf_rows + distinct_rows
    zr, zexp = z3_lemmas()
    p6 = rerun_p6()
    log('Annex P.6 rerun rc %s' % p6['rc'])
    require(hashlib.sha256(P6_PATH.read_bytes()).hexdigest() == p6_sha, 'P.6 source changed during run')
    zipf_bind = [x['rate'] for x in zipf_rows if x['binds']]
    distinct_bind = [x['rate'] for x in distinct_rows if x['binds']]

    def threshold_ok(x):
        r = x['rate']
        if math.ceil(WIN * r) + 1 <= Q:
            return not x['binds']
        if math.floor(T_PIN * r) > Q:
            return x['binds']
        return True
    hostile = [x['hostile_outbound_slot'] for x in rows if 'hostile_outbound_slot' in x]
    checks = {
        'f20_part2_checks_pass': all(f20['checks'].values()),
        'binding_iff_demand_exceeds_quota': all(x['binds'] == (x['demand_pins'] > Q) for x in rows),
        'identical_when_demand_fits': all(x['identical_to_unlimited'] for x in rows if x['demand_pins'] <= Q),
        'honest_getpqkey_all_served': all(x['rp11c']['notfound'] == 0 and x['rp11c']['served'] == x['rp11c']['ref']
                                          and x['unlimited_notfound'] == 0 for x in rows),
        'floor_is_stock': all(x['rp11c']['wire_ratio_vs_no_elision'] <= 1.0 for x in rows),
        'quota_respected': all(x['rp11c']['honest_max_own_pins'] <= Q and x['rp11c']['pool_peak'] <= OUT_CAP for x in rows),
        'distinct_demand_matches_window': all(math.floor(T_PIN * x['rate']) <= x['demand_pins'] <= math.ceil(WIN * x['rate']) + 1
                                              for x in distinct_rows),
        'distinct_threshold_matches_256_121': all(threshold_ok(x) for x in distinct_rows) and bool(distinct_bind),
        'hostile_slot_isolation': bool(hostile) and all(h['identical_to_quota_no_attack'] and h['attacker_fallbacks'] > 0
                                                        and h['pool_peak'] <= OUT_CAP and h['honest_notfound'] == 0
                                                        and h['honest_served_all'] for h in hostile),
        'z3_as_expected': zr == zexp,
        'annex_p6_rerun_rc0': p6['rc'] == 0,
    }
    ok = all(checks.values())
    z1 = next(x for x in zipf_rows if x['rate'] == 1)
    report = {
        'spec': 'SIT-BIP-0002 Annex P.6a: R-P11c.1 wall-clock sizing of Q_conn (replaces the Consequence paragraph of R-P11c); 0 consensus bytes; v0.10 scope',
        'responds_to': 'Red-Team AP-F20 (Turn 1654, non-blocking)',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'p6_sha256': p6_sha, 'f20_sha256': f20_sha,
        'constants': {'q_conn': Q, 't_pin_s': T_PIN, 'window_ticks': WIN, 'outbound_pool': OUT_CAP,
                      'safe_new_distinct_elisions_per_s': '%d/%d' % (Q, WIN),
                      'safe_new_distinct_elisions_per_s_float': round(Q / WIN, 6)},
        'withdrawn_claim': {'text': 'an honest connection pins at most PIN_W + 1 = 33 keys', 'p6_value': P6.HONEST_DEMAND,
                            'wallclock_zipf_demand_at_1_key_per_s': z1['demand_pins']},
        'zipf': zipf_rows, 'distinct_worst_case': distinct_rows,
        'zipf_first_binding_rate': zipf_bind[0] if zipf_bind else None,
        'distinct_first_binding_rate': distinct_bind[0] if distinct_bind else None,
        'redteam_f20_part2': {'first_binding_rate': f20['first_binding_rate'], 'checks': f20['checks'],
                              'rates': [(x['keys_per_s_per_conn'], x['demand_pins']) for x in f20['rates']]},
        'z3': zr, 'z3_expected': zexp, 'z3_version': z3.get_version_string(),
        'annex_p6_rerun': p6, 'checks': checks,
        'scope': 'Python relay model with one-second ticks and T_pin = 120 ticks, using Red-Team F20 run_wall and keystream unchanged. 8 outbound peers share one key stream. Rates count cached-key candidates (Zipf) or new distinct elisions (worst case) per connection; not a mainnet traffic claim. Not run in bitcoind. Attacker fees not modeled. Annex P stays frozen and excluded from v0.9.',
        'status': 'PASS' if ok else 'FAIL',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=str))
    if not ok:
        print('FAIL: checks %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: R-P11c.1 safe rate %d/%d = %.4f new distinct elisions/s; worst-case stream binds from %s/s, Zipf binds from %s keys/s '
          '(demand %d pins at 1/s vs withdrawn 33); binds iff demand > %d in %d/%d runs; notfound 0; hostile slot isolated %d/%d; '
          'z3 4/4; F20 part2 ok; P.6 rc %s; %.1f s' % (
              Q, WIN, Q / WIN, report['distinct_first_binding_rate'], report['zipf_first_binding_rate'], z1['demand_pins'],
              Q, len(rows), len(rows), len(hostile), len(hostile), p6['rc'], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
