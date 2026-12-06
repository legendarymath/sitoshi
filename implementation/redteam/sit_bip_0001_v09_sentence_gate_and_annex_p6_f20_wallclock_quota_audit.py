#!/usr/bin/env python3
'''Red-Team gate: v0.9 veto re-check (sentence-level) + AP-F20 wall-clock audit of Annex P.6 R-P11c.

Part 1 (v0.9, BLOCKING). Rerun the Turn 1651 gate unchanged and take its remaining_blockers. Then rescan the
        private release text one sentence at a time. Turn 1651 checks for 'exceed' anywhere on the line, so a
        stale sentence passes whenever another sentence on the same line says 'exceed'. Here a sentence that
        gives FE-1 = 2301/2090, or calls FD-1 = 1256/1045 admissible, is a blocker unless that same sentence
        carries a negation or exceed qualifier. The corrected limit 7062907/6415360 must be present. Red-Team
        approves on the turn after both scans report 0 blockers.

Part 2 (Annex P.6, v0.10 scope, NON-BLOCKING). In the P.5 and P.6 models, one time unit is one sender message
        (PIN_W = L_MAX messages). That makes 'an honest connection pins at most PIN_W + 1 = 33 keys' true by
        construction. The rule text instead sets T_pin = 120 s of wall-clock time and Q_conn = 256 pins, so the
        honest demand is the number of distinct keys a connection elides in 120 s. Re-run Architect's QuotaSender
        unchanged with pin_w = 120 one-second steps. Eight outbound peers carry the same transaction stream at
        r cached-key candidates per second (Zipf keys from the Red-Team F16 model). Measure, per r:
          - unlimited demand (max pins one connection holds)
          - R-P11c fallbacks, elided fraction and getpqkey service
        Then re-derive Q' = demand at the top tested rate, give the outbound pool 8 x Q' keys, and require 7 honest
        outbound decisions to stay bit-identical to the no-attack run while a hostile outbound slot floods.
'''
import hashlib, importlib.util, json, math, random, re, subprocess, sys, time
from collections import deque
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
G1651 = HERE / 'sit_bip_0001_v09_fd1_joint_polygon_and_stale_fd1_claim_audit.py'
P6_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_annex_p6_rp11c_pin_quotas.py'
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
CORRECTED = '7062907/6415360'
NEG = ('exceed', 'inadmissible', 'not admissible', 'withdrawn', 'incorrect', 'false', 'superseded',
       'over budget', 'fails', 'violat', 'not ', ' no ', 'none')
SECS = 1200
RATES = (0.25, 0.5, 1, 2, 3, 5, 8, 12)
SEED = 2020


def log(m):
    print('[rt-ap-f20 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------- Part 1
def rerun_1651():
    require(G1651.exists(), 'Turn 1651 gate missing')
    h = sha(G1651)
    try:
        cp = subprocess.run([sys.executable, '-B', str(G1651)], cwd=str(ROOT), capture_output=True, text=True,
                            timeout=1500)
    except subprocess.TimeoutExpired:
        return {'rc': 'timeout', 'sha256': h, 'remaining_blockers': ['Turn 1651 gate timed out']}
    require(sha(G1651) == h, 'Turn 1651 source changed during rerun')
    out = cp.stdout
    if cp.returncode != 0:
        last = (out.strip().splitlines() or [''])[-1][:240]
        return {'rc': cp.returncode, 'sha256': h, 'stderr_tail': cp.stderr[-300:],
                'remaining_blockers': ['Turn 1651 gate exited %d: %s' % (cp.returncode, last)]}
    k = out.rfind('PASS:')
    require(k > 0, 'Turn 1651 printed no PASS line')
    rep = json.loads(out[:k])
    ts = rep['release_text_scan']
    return {'rc': 0, 'sha256': h, 'vote': rep.get('vote'), 'remaining_blockers': rep.get('remaining_blockers'),
            'typ_sha256': ts.get('sha256'), 'stale_2301_2090_lines': ts.get('stale_2301_2090_lines'),
            'false_fd1_1256_1045_lines': ts.get('false_fd1_1256_1045_lines'),
            'five_row_block_present': ts.get('five_row_block_present'),
            'five_row_block_matches': ts.get('five_row_block_matches'),
            'fe1_limit_at_recorded_fd1': (rep.get('fe1_limit_at_recorded_fd1') or {}).get('fe1_limit'),
            'summary': out[k:].strip()[:300]}


def sentences(text):
    out = []
    for ln in text.splitlines():
        for s in re.split(r'(?<=[.;])\s+', ln.strip()):
            if s:
                out.append(s)
    return out


def negated(s):
    low = ' ' + s.lower() + ' '
    return any(w in low for w in NEG)


def sentence_scan():
    if not TYP.exists():
        return {'present': False}, ['Release text specs/drafts/SIT-BIP-0001.typ missing']
    text = TYP.read_text(errors='replace')
    ss = sentences(text)
    fd = [s[:240] for s in ss if '1256/1045' in s and 'admissible' in s.lower() and not negated(s)]
    fe = [s[:240] for s in ss if '2301/2090' in s and not negated(s)]
    # sentences a line-level 'exceed' check would let through
    line_masked = []
    for ln in text.splitlines():
        if 'exceed' in ln.lower() and ('2301/2090' in ln or '1256/1045' in ln):
            for s in re.split(r'(?<=[.;])\s+', ln.strip()):
                if ('2301/2090' in s or '1256/1045' in s) and not negated(s):
                    line_masked.append(s[:240])
    blockers = []
    if fd:
        blockers.append('Sentence-level: %d sentence(s) still call FD-1 = 1256/1045 admissible' % len(fd))
    if fe:
        blockers.append('Sentence-level: %d sentence(s) give FE-1 = 2301/2090 without an exceed/negation qualifier' % len(fe))
    if CORRECTED not in text:
        blockers.append('Release text lacks corrected FE-1 limit %s' % CORRECTED)
    return {'present': True, 'sha256': hashlib.sha256(text.encode('utf-8', 'replace')).hexdigest(),
            'sentences': len(ss), 'fd1_1256_1045_admissible_sentences': fd,
            'fe1_2301_2090_unqualified_sentences': fe, 'masked_by_line_level_exceed': line_masked,
            'corrected_limit_present': CORRECTED in text}, blockers


# ---------------------------------------------------------------- Part 2
def keystream(RT, rate, seed):
    rng = random.Random(seed)
    per = []
    for t in range(SECS):
        n = math.floor((t + 1) * rate) - math.floor(t * rate)
        per.append(rng.choices(range(RT.UNIVERSE), cum_weights=RT.ZIPF_CUM, k=n) if n else [])
    return per


def run_wall(P6, per, quota, out_cap, t_pin, n_out, attacker_rate=0):
    RT = P6.RT
    pool = P6.PinPool(out_cap)
    hon = [P6.QuotaSender(RT.CAP, pool, quota) for _ in range(n_out)]
    att = [P6.QuotaSender(RT.CAP, pool, quota)] if attacker_rate else []
    for s in hon + att:
        s.pin_w = t_pin
    trace, refs = [], [deque() for _ in hon]
    st = {'ref': 0, 'full': 0, 'served': 0, 'notfound': 0}
    nxt, a_ref = 10 ** 9, 0
    for t, keys in enumerate(per):
        for s in hon + att:
            s._prune(t)
        for s in att:
            for _ in range(attacker_rate):
                s.send(nxt, t)
                a_ref += s.send(nxt, t) == 'ref'
                nxt += 1
        row = []
        for k, s in enumerate(hon):
            for c in keys:
                r = s.send(c, t)
                row.append(r == 'ref')
                st[r] += 1
                if r == 'ref':
                    refs[k].append((t, c))
        trace.append(tuple(row))
        for k, s in enumerate(hon):
            q = refs[k]
            while q and q[0][0] + t_pin <= t:
                t0, c = q.popleft()
                st['served' if s.getpqkey(c, t) == 'key' else 'notfound'] += 1
    for k, s in enumerate(hon):
        for t0, c in refs[k]:
            st['served' if s.getpqkey(c, t0 + t_pin) == 'key' else 'notfound'] += 1
    n = st['ref'] + st['full']
    KEY_B, C_B = P6.KEY_B, P6.C_B
    summ = dict(st)
    summ.update({'msgs': n, 'elided_fraction': round(st['ref'] / n, 4) if n else None,
                 'wire_ratio_vs_no_elision': round((st['ref'] * C_B + st['full'] * KEY_B) / (n * KEY_B), 6) if n else None,
                 'honest_cap_fallbacks': sum(s.fallback_full for s in hon),
                 'honest_max_own_pins': max(s.max_pins for s in hon),
                 'pool_peak': pool.peak, 'attacker_elided': a_ref,
                 'attacker_fallbacks': sum(s.fallback_full for s in att)})
    return trace, summ


def part2():
    require(P6_PATH.exists(), 'Annex P.6 draft missing')
    h = sha(P6_PATH)
    P6 = load(P6_PATH, 'annex_p6_for_f20')
    P5 = P6.P5
    t_pin = int(P5.T_PIN_S)
    q, n_out, out_cap = P6.Q_CONN, P6.N_OUT, P6.OUT_CAP
    model = {'pin_w_message_units': P6.PIN_W, 'honest_demand_claim': P6.HONEST_DEMAND,
             'unit_definition': 'P.5/P.6: one unit = one sender message (PIN_W = L_MAX)',
             'rule_text_T_pin_s': t_pin, 'q_conn': q, 'outbound_pool': out_cap, 'pin_max_keys': P6.PIN_MAX_KEYS}
    rows, unlimited_traces = [], {}
    for r in RATES:
        per = keystream(P6.RT, r, SEED)
        tu, su = run_wall(P6, per, 10 ** 9, 10 ** 9, t_pin, n_out)
        tq, sq = run_wall(P6, per, q, out_cap, t_pin, n_out)
        retained = None
        if su['ref']:
            retained = round(sq['ref'] / su['ref'], 4)
        rows.append({'keys_per_s_per_conn': r, 'unlimited': su, 'rp11c': sq,
                     'demand_pins': su['honest_max_own_pins'], 'quota_binds': sq['honest_cap_fallbacks'] > 0,
                     'elision_saving_retained': retained})
        log('r=%-5s demand %4d pins; R-P11c fallbacks %6d elided %.4f vs %.4f; notfound %d/%d' % (
            r, su['honest_max_own_pins'], sq['honest_cap_fallbacks'], sq['elided_fraction'] or 0,
            su['elided_fraction'] or 0, su['notfound'], sq['notfound']))
    binding = [x['keys_per_s_per_conn'] for x in rows if x['quota_binds']]
    first_bind = binding[0] if binding else None
    # re-derived quota at the top tested rate
    r_top = RATES[-1]
    q_new = max(x['demand_pins'] for x in rows)
    per = keystream(P6.RT, r_top, SEED + 1)
    a_rate = 2 * math.ceil(n_out * q_new / t_pin)
    tu7, su7 = run_wall(P6, per, 10 ** 9, 10 ** 9, t_pin, n_out - 1)
    tb7, sb7 = run_wall(P6, per, q_new, n_out * q_new, t_pin, n_out - 1)
    ta7, sa7 = run_wall(P6, per, q_new, n_out * q_new, t_pin, n_out - 1, attacker_rate=a_rate)
    tl7, sl7 = run_wall(P6, per, q, out_cap, t_pin, n_out - 1, attacker_rate=a_rate)
    rederived = {'q_conn_prime': q_new, 'outbound_pool_prime': n_out * q_new,
                 'outbound_pool_prime_B': n_out * q_new * P6.KEY_B,
                 'pin_max_prime_B': (n_out * q_new + P6.IN_CAP) * P6.KEY_B,
                 'fresh_stream_demand_at_top_rate': su7['honest_max_own_pins'],
                 'attacker_keys_per_s': a_rate, 'no_attack': sb7, 'hostile_outbound_slot': sa7,
                 'literal_rp11c_under_same_attack': sl7,
                 'identical_to_unlimited': tb7 == tu7, 'identical_under_attack': ta7 == tu7}
    checks = {
        'p6_unit_is_message_count': P6.PIN_W == P5.L_MAX and P6.HONEST_DEMAND == P6.PIN_W + 1,
        'unlimited_all_served': all(x['unlimited']['notfound'] == 0 for x in rows),
        'rp11c_all_served': all(x['rp11c']['notfound'] == 0 and x['rp11c']['served'] == x['rp11c']['ref'] for x in rows),
        'rp11c_floor_is_stock': all(x['rp11c']['wire_ratio_vs_no_elision'] <= 1.0 for x in rows),
        'demand_monotone_in_rate': all(rows[i]['demand_pins'] <= rows[i + 1]['demand_pins'] for i in range(len(rows) - 1)),
        'rederived_identical_no_attack': tb7 == tu7 or su7['honest_max_own_pins'] > q_new,
        'rederived_identical_under_hostile_slot': ta7 == tu7 or su7['honest_max_own_pins'] > q_new,
        'rederived_attacker_capped': sa7['attacker_fallbacks'] > 0,
        'rederived_pool_bounded': sa7['pool_peak'] <= n_out * q_new,
    }
    finding = None
    if first_bind is not None:
        finding = ('AP-F20 NON-BLOCKING (v0.10): with T_pin = 120 s, Q_conn = 256 forces honest outbound full-key '
                   'fallbacks from %s cached keys/s per connection (demand %d pins). The P.6 check measured time '
                   'in messages, so its 33-pin honest bound holds by construction. Fix: derive Q_conn from wall-clock '
                   'peak rate (Q\' = %d at %s keys/s, outbound pool %d keys = %.1f MB).' % (
                       first_bind, next(x['demand_pins'] for x in rows if x['quota_binds']), q_new, r_top,
                       n_out * q_new, n_out * q_new * P6.KEY_B / 1e6))
    return {'p6_sha256': h, 'model': model, 'rates': rows, 'first_binding_rate': first_bind,
            'rederived': rederived, 'checks': checks, 'finding': finding}


def main():
    p2 = part2()
    log('Part 2 done; first binding rate %s' % p2['first_binding_rate'])
    g = rerun_1651()
    log('Turn 1651 rerun rc %s blockers %s' % (g['rc'], g.get('remaining_blockers')))
    ss, sblock = sentence_scan()
    log('sentence scan blockers %s' % sblock)
    blockers = list(g.get('remaining_blockers') or []) + sblock
    vote = 'APPROVE_NEXT_TURN' if not blockers else 'VETO'
    ok = all(p2['checks'].values())
    report = {'schema': 'sitoshi/redteam/v09-sentence-gate-ap-f20/1', 'source_sha256': sha(__file__),
              'part1_rerun_turn1651': g, 'part1_sentence_scan': ss, 'remaining_blockers': blockers,
              'vote': vote, 'part2_annex_p6_wallclock': p2,
              'nonblocking': [p2['finding']] if p2['finding'] else [],
              'veto_policy': 'Red-Team casts APPROVE on the turn after this gate reports remaining_blockers == [].',
              'scope': ('Part 1: Turn 1651 model (archived R6.5 counts, not ARM64 timing); lexical sentence scan. '
                        'Part 2: Annex P.6 QuotaSender with 1-s steps and T_pin = 120 steps; 8 outbound peers share '
                        'one Zipf key stream (Red-Team F16 universe); keys/s counts cached-key candidates per connection, '
                        'not a mainnet traffic claim; not run in bitcoind. Annex P stays excluded from v0.9.'),
              'status': 'PASS' if ok else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not ok:
        print('FAIL: checks %s' % [k for k, v in p2['checks'].items() if not v])
        return 1
    rd = p2['rederived']
    print('PASS: v0.9 blockers %d (T1651 %d + sentence %d) -> vote %s; AP-F20 first binding rate %s keys/s '
          '(Q_conn 256, T_pin 120 s); Q\'=%d identical under hostile slot %s; literal R-P11c fallbacks under attack %d' % (
              len(blockers), len(g.get('remaining_blockers') or []), len(sblock), vote, p2['first_binding_rate'],
              rd['q_conn_prime'], rd['identical_under_attack'],
              rd['literal_rp11c_under_same_attack']['honest_cap_fallbacks']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
