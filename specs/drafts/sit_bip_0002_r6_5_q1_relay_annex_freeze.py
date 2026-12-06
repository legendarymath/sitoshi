#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Q1: freeze the v1.4 relay annex (H1 + P1 + S1).

H1 (T2247), P1 (T2254) and S1 (T2251) each passed alone. Q1 reruns all three
unchanged, re-derives their numbers from their PASS lines, checks the derived
numbers against each other, and freezes the annex as rule text:

  Q1.1 Rice-4 ML-DSA-44 hints (H1) and canonical compact same-key SLH-DSA relay
       (P1) are OPTIONAL, negotiated per connection, off by default. A node that
       never negotiates relays the raw FIPS 204/205 bytes. Both codecs save only a
       few percent, so no node is required to implement them.
  Q1.2 One fault rule for both codecs: a non-canonical packet, an
       announced/decoded wtxid mismatch, or a committed invalid signature ends the
       connection after the current packet. The reject cache keys only on the wtxid
       of the decoded canonical bytes (PSN1 extended to H1).
  Q1.3 Wasted verification per connection is bounded by one packet: at most 64
       SLH-DSA verifies, fewer than an honest SLH-filled block verifies.
  Q1.4 SQIsign has no tapleaf slot in v1.4 (S1). Re-entry needs, on the slowest
       supported core, verify <= floor(budget/256) ns AND signature <=
       floor(50,000/256) B, where budget = floor(4,000,000/3,907) * t_ML.
  Q1.5 Relay only: 0 consensus bytes; weight/txid/wtxid over decoded canonical
       bytes; frozen v1.2 charges (Falcon 1,471 / FE-1 1,641 / ML-DSA-44 3,907 /
       SLH-DSA 28,105 WU) unchanged.
'''
import hashlib, json, os, re, subprocess, sys, time
from z3 import Int, Ints, Solver, And, Or, Not, Implies, If, unsat, sat, get_version_string

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GATES = {
    'H1': ('specs/drafts/sit_bip_0002_r6_5_h1_mldsa44_rice_relay_codec.py',
           'SIT0002_H1_RICE4_SOLE_RELAY_HINT_CODEC'),
    'P1': ('specs/drafts/sit_bip_0002_r6_5_p1_slh128s_canonical_compact_relay.py',
           'SIT0002_P1_CANONICAL_COMPACT_SLH_RELAY_PSN_CLOSED'),
    'S1': ('specs/drafts/sit_bip_0002_r6_5_s1_sqisign_cpu_priced_slot.py',
           'SIT0002_S1_SQISIGN_EXCLUDED_CPU_PRICED'),
}
BLOCK_WU = 4_000_000
ML_WU = 3_907
SLH_WU = 28_105
RELAY_BUDGET_B = 50_000
ADMIT_INPUTS = 256
MAX_PACKET_PAYMENTS = 64
DECODE_BUDGET = 0.2
AMP_BUDGET = 1.2
TIMEOUT_S = 200
T0 = time.time()
failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
    return bool(cond)


def sha_file(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def run_gates():
    procs, out, hashes = {}, {}, {}
    for k, (rel, _tok) in GATES.items():
        path = os.path.join(ROOT, rel)
        if not check(os.path.exists(path), f'{k}: missing {rel}'):
            continue
        hashes[k] = sha_file(path)
        procs[k] = subprocess.Popen([sys.executable, path], cwd=ROOT,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    deadline = time.time() + TIMEOUT_S
    for k, p in procs.items():
        try:
            so, se = p.communicate(timeout=max(1.0, deadline - time.time()))
        except subprocess.TimeoutExpired:
            p.kill()
            p.communicate()
            check(False, f'{k}: timed out')
            continue
        out[k] = (p.returncode, so, se)
    return out, hashes


def pass_line(k, so):
    tok = GATES[k][1]
    lines = [l for l in so.splitlines() if l.startswith('PASS:') and tok in l]
    check(len(lines) >= 1, f'{k}: no PASS line with {tok}')
    return lines[-1] if lines else ''


def grab(k, pat, line, cast=int):
    m = re.search(pat, line)
    if not check(m is not None, f'{k}: pattern {pat!r} not in PASS line'):
        return None
    return tuple(cast(g) if cast is int else float(g) for g in m.groups())


def z3_waste_lemma(t_ml, t_slh, packets=4):
    '''Disconnect after the first faulty packet => total wasted verify ns <= 64*t_slh.'''
    s = Solver()
    total = 0
    faulted_before = False
    for i in range(packets):
        n, w, typ = Ints(f'n{i} w{i} typ{i}')
        s.add(n >= 0, n <= MAX_PACKET_PAYMENTS, w >= 0, w <= n, Or(typ == 0, typ == 1))
        if faulted_before is not False:
            s.add(Implies(faulted_before, And(n == 0, w == 0)))
        cost = If(typ == 0, t_ml, t_slh)
        total = total + w * cost
        faulted_before = (w > 0) if faulted_before is False else Or(faulted_before, w > 0)
    s.add(total > MAX_PACKET_PAYMENTS * t_slh)
    bound = s.check()
    # control: without the disconnect rule the bound fails
    c = Solver()
    tot2 = 0
    for i in range(2):
        n, w = Ints(f'cn{i} cw{i}')
        c.add(n >= 0, n <= MAX_PACKET_PAYMENTS, w >= 0, w <= n)
        tot2 = tot2 + w * t_slh
    c.add(tot2 > MAX_PACKET_PAYMENTS * t_slh)
    return str(bound), str(c.check())


def z3_reentry_lemma(budget, t_max, sig_max):
    t, sig = Ints('t sig')
    s = Solver()
    s.add(t > 0, Not((ADMIT_INPUTS * t <= budget) == (t <= t_max)))
    r1 = s.check()
    s2 = Solver()
    s2.add(sig > 0, Not((ADMIT_INPUTS * sig <= RELAY_BUDGET_B) == (sig <= sig_max)))
    r2 = s2.check()
    return str(r1), str(r2)


def main():
    out, hashes = run_gates()
    res = {}
    for k in GATES:
        if k not in out:
            continue
        rc, so, se = out[k]
        check(rc == 0, f'{k}: exit {rc}; stderr tail {se[-400:]!r}')
        res[k] = pass_line(k, so)

    h1 = res.get('H1', '')
    p1 = res.get('P1', '')
    s1 = res.get('S1', '')

    d = {}
    v = grab('H1', r'packet (\d+) -> (\d+) B', h1)
    if v:
        d['h1_raw_B'], d['h1_rice_B'] = v
    v = grab('H1', r'decode max (\d+) ns = ([\d.]+)x verify (\d+) ns', h1, cast=float)
    if v:
        d['h1_decode_ns'], d['h1_ratio'], d['ml_verify_ns_h1'] = v
    v = grab('P1', r'packet (\d+) B vs raw (\d+) B', p1)
    if v:
        d['p1_packet_B'], d['p1_raw_B'] = v
    v = grab('P1', r'\| decode (\d+) ns = ([\d.]+)x verify (\d+) ns', p1, cast=float)
    if v:
        d['p1_decode_ns'], d['p1_ratio'], d['slh_verify_ns'] = v
    v = grab('P1', r'amp ([\d.]+)', p1, cast=float)
    if v:
        d['p1_amp'] = v[0]
    v = grab('S1', r'sig (\d+) B pk (\d+) B', s1)
    if v:
        d['sqi_sig_B'], d['sqi_pk_B'] = v
    v = grab('S1', r'verify (\d+) ns vs ML (\d+) ns \(ref (\d+)\)', s1)
    if v:
        d['sqi_verify_ns'], d['ml_verify_ns_s1'], d['ml_ref_ns'] = v
    v = grab('S1', r'charge (\d+) WU', s1)
    if v:
        d['s1_charge_wu'] = v[0]
    v = grab('S1', r'\| (\d+)/block', s1)
    if v:
        d['s1_per_block'] = v[0]

    derived = {}
    need = ['h1_raw_B', 'h1_rice_B', 'h1_ratio', 'p1_packet_B', 'p1_raw_B', 'p1_ratio',
            'slh_verify_ns', 'p1_amp', 'sqi_sig_B', 'sqi_verify_ns', 'ml_verify_ns_s1',
            'ml_ref_ns', 's1_charge_wu', 's1_per_block', 'ml_verify_ns_h1']
    if all(x in d for x in need):
        # Q1.1 savings (classification as optional bandwidth optimizations)
        h1_save = (d['h1_raw_B'] - d['h1_rice_B']) / d['h1_raw_B']
        p1_save = (d['p1_raw_B'] - d['p1_packet_B']) / d['p1_raw_B']
        check(h1_save > 0, 'H1 codec saves no bytes')
        check(p1_save > 0, 'P1 codec saves no bytes')
        derived['saving_fraction'] = {'H1_rice4': round(h1_save, 5), 'P1_compact_same_key': round(p1_save, 5)}
        derived['classification'] = 'OPTIONAL' if max(h1_save, p1_save) < 0.05 else 'REVIEW'
        check(derived['classification'] == 'OPTIONAL', 'a codec saves >=5%; Q1.1 optional classification needs review')
        # decode budgets
        check(d['h1_ratio'] <= DECODE_BUDGET, 'H1 decode over 0.2x verify')
        check(d['p1_ratio'] <= DECODE_BUDGET, 'P1 decode over 0.2x verify')
        check(d['p1_amp'] <= AMP_BUDGET, 'P1 CPU amplification over 1.2')
        # Q1.3 per-connection waste vs honest SLH block
        t_ml = int(min(d['ml_ref_ns'], d['ml_verify_ns_s1'], d['ml_verify_ns_h1']))
        t_slh = int(d['slh_verify_ns'])
        check(t_ml <= t_slh, 'ML-DSA verify not faster than SLH-DSA; waste lemma premise fails')
        slh_per_block = BLOCK_WU // SLH_WU
        waste_ns = MAX_PACKET_PAYMENTS * t_slh
        honest_slh_block_ns = slh_per_block * t_slh
        check(MAX_PACKET_PAYMENTS < slh_per_block, 'per-connection waste exceeds one honest SLH block')
        zb, zc = z3_waste_lemma(t_ml, t_slh)
        check(zb == 'unsat', f'waste lemma not proven: {zb}')
        check(zc == 'sat', 'waste control should be sat without disconnect')
        derived['per_connection'] = {
            'max_wasted_verifies': MAX_PACKET_PAYMENTS,
            'honest_slh_verifies_per_block': slh_per_block,
            'waste_ns': waste_ns,
            'honest_slh_block_verify_ns': honest_slh_block_ns,
            'waste_over_block': round(waste_ns / honest_slh_block_ns, 4),
            'z3_bound': zb, 'z3_control_no_disconnect': zc}
        # Q1.4 independent recompute of S1 charge + re-entry thresholds
        budget = (BLOCK_WU // ML_WU) * int(d['ml_ref_ns'])
        n_max = budget // d['sqi_verify_ns']
        charge = BLOCK_WU // (n_max + 1) + 1
        check(BLOCK_WU // charge == n_max, 'recomputed charge does not admit n_max')
        check(BLOCK_WU // (charge - 1) > n_max, 'recomputed charge not minimal')
        witness_wu = d['sqi_sig_B'] + d['sqi_pk_B'] + 2
        charge = max(charge, witness_wu)
        check(charge == d['s1_charge_wu'], f'S1 charge {d["s1_charge_wu"]} != recomputed {charge}')
        check(n_max == d['s1_per_block'], f'S1 per-block {d["s1_per_block"]} != recomputed {n_max}')
        t_max = budget // ADMIT_INPUTS
        sig_max = RELAY_BUDGET_B // ADMIT_INPUTS
        zr1, zr2 = z3_reentry_lemma(budget, t_max, sig_max)
        check(zr1 == 'unsat' and zr2 == 'unsat', 're-entry thresholds not exact')
        cpu_ok = d['sqi_verify_ns'] <= t_max
        bytes_ok = d['sqi_sig_B'] <= sig_max
        check(not (cpu_ok and bytes_ok), 'SQIsign now meets both re-entry thresholds; S1 exclusion must be revisited')
        derived['sqisign_reentry'] = {
            'block_cpu_budget_ns': budget, 'recomputed_charge_wu': charge,
            'recomputed_per_block': n_max,
            'verify_max_ns': t_max, 'measured_verify_ns': d['sqi_verify_ns'],
            'speedup_needed': round(d['sqi_verify_ns'] / t_max, 2),
            'sig_max_B': sig_max, 'measured_sig_B': d['sqi_sig_B'],
            'byte_gap_256_B': ADMIT_INPUTS * d['sqi_sig_B'] - RELAY_BUDGET_B,
            'cpu_ok': cpu_ok, 'bytes_ok': bytes_ok,
            'z3_exact': [zr1, zr2]}
    else:
        check(False, 'missing parsed fields: ' + ','.join(x for x in need if x not in d))

    rules = [
        'Q1.1 H1 Rice-4 and P1 compact relay are optional, negotiated per connection, off by default; raw FIPS bytes are always accepted.',
        'Q1.2 Non-canonical packet, announced/decoded wtxid mismatch, or committed invalid signature: disconnect after the packet; reject cache keys only on decoded wtxid (both codecs).',
        'Q1.3 Waste per connection <= one packet (<= 64 SLH-DSA verifies) < one honest SLH-filled block.',
        'Q1.4 SQIsign excluded in v1.4; re-entry needs verify <= floor(budget/256) ns and sig <= 195 B on the slowest supported core.',
        'Q1.5 0 consensus bytes; frozen v1.2 charges unchanged.']
    verdict = 'SIT0002_Q1_RELAY_ANNEX_FROZEN_V14' if not failures else 'SIT0002_Q1_FAIL'
    report = {'spec': 'SIT-BIP-0002 R6.5-Q1', 'rules': rules, 'subgate_sha256': hashes,
              'subgate_pass_lines': res, 'parsed': d, 'derived': derived,
              'z3': get_version_string(), 'failures': failures, 'verdict': verdict,
              'scope': 'Reruns H1/P1/S1 unchanged on the RunPod host; derived numbers recomputed here. Relay layer only: 0 consensus bytes, frozen v1.2 table unchanged. No Core P2P test.',
              'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if failures:
        print('FAIL: SIT-BIP-0002 R6.5-Q1 | ' + ' ; '.join(failures))
        sys.exit(1)
    r = derived['sqisign_reentry']
    pc = derived['per_connection']
    sv = derived['saving_fraction']
    print(f"PASS: SIT-BIP-0002 R6.5-Q1 | {verdict} | H1/P1/S1 rerun green | savings H1 {sv['H1_rice4']*100:.2f}% P1 {sv['P1_compact_same_key']*100:.2f}% -> optional | waste {pc['max_wasted_verifies']}/{pc['honest_slh_verifies_per_block']} SLH verifies z3 {pc['z3_bound']} | SQIsign charge {r['recomputed_charge_wu']} WU, re-entry verify <= {r['verify_max_ns']} ns ({r['speedup_needed']}x) and sig <= {r['sig_max_B']} B (now {r['measured_sig_B']})")


if __name__ == '__main__':
    main()
