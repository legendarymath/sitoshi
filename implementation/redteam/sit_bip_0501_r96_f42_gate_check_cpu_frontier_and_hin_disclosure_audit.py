#!/usr/bin/env python3
'''Red-Team SR1-F42 audit of SIT-BIP-0501 R9.5/R9.6 (Turns 1727, 1732, 1736).

The F38 width frontier (Turn 1718) spends the whole per-proof CPU allowance
1.2 * P * 399,580 / 4,000,000 on GGM leaf expansion and charges nothing for the
gate check that every VOLE verifier must run on each AND. Turn 1734 has now
measured that check on one core for complete hardened BIP-32 HMACs:
7.7488 ms for 226,242 ANDs and 7.1971 ms for 209,816 ANDs (about 34.3 ns/AND).

This gate:
  1. recompiles the R9.5 circuit (private c_par, private k_par, private H_in) and the
     publish-H_in variant with the Red-Team bit-exact SHA-512 compiler of Turn 1736;
  2. charges leaf expansion (Turn 1700 throughput) PLUS the Turn 1734 gate check and
     re-derives the width frontier for P = 232.88 ms (T1710) and 209.77 ms (T1712);
  3. checks with Z3, at all 120 tree counts, which profile fits, cross-checks every
     Z3 verdict against exact rational arithmetic, and reports the CPU left for
     seed-opening verification (the last unmeasured verifier layer, F36);
  4. rules on H_in disclosure with a truncated replay: how many SHA-512 compressions
     one c_par guess costs with and without the published H_in.
'''
import hashlib
import hmac
import json
import os
import statistics
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402
import sit_bip_0501_r95_f40_hidden_schedule_width_and_f41_c_acct_forgery_audit as f40  # noqa: E402

GATE_JSON = ROOT / 'benchmarks' / 'sr1h_hmac_field_gate_replay.json'
PUB_1734 = {'private_inner': (226242, '7.7488285'), 'disclosed_inner': (209816, '7.1971405')}
EXTRA_BITS = f40.KEY_BITS + f40.X_BITS
PROFILES = {'r95_as_written': 'R95_T1727_private_x_private_Hin',
            'r96_publish_Hin': 'R95_fix_private_x_public_Hin'}
PS = {'P_T1710': f38.P_T1710, 'P_T1712': f38.P_T1712}
REPLAY_BITS = 8
TURN_1736_ANCHORED_FIX = 219017


def log(msg):
    print('[rt-sr1-f42 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def rv(x):
    x = Fr(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def load_gate():
    panels = {k: (a, Fr(ms)) for k, (a, ms) in PUB_1734.items()}
    src = 'Turn 1734 published PASS output'
    try:
        data = json.loads(GATE_JSON.read_text())
        found = {}

        def walk(o, name=None):
            if isinstance(o, dict):
                if name and 'and_gates' in o and 'fused_median_cpu_ms' in o:
                    found[name] = (int(o['and_gates']), Fr(str(o['fused_median_cpu_ms'])))
                for k, v in o.items():
                    walk(v, k)
            elif isinstance(o, list):
                for v in o:
                    walk(v, name)
        walk(data)
        if set(PUB_1734) <= set(found):
            panels = {k: found[k] for k in PUB_1734}
            src = 'dataset ' + str(GATE_JSON.relative_to(ROOT))
        else:
            log('gate dataset lacks both panels; using Turn 1734 published output')
    except Exception as exc:
        log('gate dataset unavailable (%s); using Turn 1734 published output' % type(exc).__name__)
    for k, (a, ms) in panels.items():
        require(a > 100000 and ms > 0, 'bad gate panel ' + k)
    rates = {k: ms / a for k, (a, ms) in panels.items()}
    return max(rates.values()), panels, rates, src


def cpu_parts(tau, width, ands, g):
    exp = Fr(f38.expanded_leaves(tau) * (-(-width // 8))) / f38.THR
    return exp, ands * g


def cpu_ms(tau, width, ands, g):
    e, q = cpu_parts(tau, width, ands, g)
    return e + q


def l_wire(tau):
    return max((8 * f38.CAP - (tau - 1) * f38.TWO_LAMBDA) // tau, 0)


def l_cpu_gate(tau, p, g):
    a = f38.allowance_ms(p)
    lo, hi = 0, 8 * f38.CAP
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cpu_ms(tau, mid, max(mid - EXTRA_BITS, 0), g) <= a:
            lo = mid
        else:
            hi = mid - 1
    return lo


def frontier_gate(p, g):
    rows = {t: min(l_cpu_gate(t, p, g), l_wire(t)) for t in range(1, f38.K + 1)}
    best = max(rows, key=rows.get)
    return best, rows[best]


def z3_fit(tau, width, p, g):
    leaves = f38.expanded_leaves(tau)
    l, r = z3.Int('l'), z3.Int('r')
    s = z3.Solver()
    s.add(l >= width, r >= 0, 8 * r >= l,
          tau * l + (tau - 1) * f38.TWO_LAMBDA <= 8 * f38.CAP,
          rv(Fr(leaves) / f38.THR) * z3.ToReal(r) + rv(g) * z3.ToReal(l - EXTRA_BITS) <= rv(f38.allowance_ms(p)))
    return s.check() == z3.sat


def exact_fit(tau, width, ands, p, g):
    return tau * width + (tau - 1) * f38.TWO_LAMBDA <= 8 * f38.CAP and cpu_ms(tau, width, ands, g) <= f38.allowance_ms(p)


def compile_profiles():
    out = {}
    for name, cfg in PROFILES.items():
        rows = [f40.build(cfg, c, x, a) for c, x, a in f40.fixtures()]
        require(all(r['matches_hmac'] for r in rows), name + ' circuit must equal hashlib HMAC')
        worst = max(rows, key=lambda r: r['ands'])
        require(worst['witness_bits'] == worst['ands'] + EXTRA_BITS, name + ': witness = ANDs + 512 private input bits')
        out[name] = {'ands': worst['ands'], 'witness_bits': worst['witness_bits'],
                     'ands_ipad_opad_inner_outer': worst['ands_ipad_opad_inner_outer'],
                     'fixtures_bit_exact': len(rows)}
    return out


def hin_replay(t=REPLAY_BITS):
    rows = []
    for n, (c_par, x, acct) in enumerate(f40.fixtures()):
        m = bytes(1) + x + acct.to_bytes(4, 'big')
        target = hmac.digest(c_par, m, 'sha512')
        h_in = hashlib.sha512(bytes(b ^ 0x36 for b in c_par + bytes(96)) + m).digest()
        base = (int.from_bytes(c_par, 'big') >> t) << t
        true_v = int.from_bytes(c_par, 'big') - base
        f40.COMPRESSIONS[0] = 0
        hits_a = []
        for v in range(1 << t):
            kb = (base | v).to_bytes(32, 'big') + bytes(96)
            ist = f40.compress(f40.IV, bytes(b ^ 0x36 for b in kb))
            hin = f40.wbytes(f40.compress(ist, f40.pad_block(m, 128)))
            ost = f40.compress(f40.IV, bytes(b ^ 0x5c for b in kb))
            if f40.wbytes(f40.compress(ost, f40.pad_block(hin, 128))) == target:
                hits_a.append(v)
        cost_a = Fr(f40.COMPRESSIONS[0], 1 << t)
        f40.COMPRESSIONS[0] = 0
        hits_b = []
        for v in range(1 << t):
            kb = (base | v).to_bytes(32, 'big') + bytes(96)
            ost = f40.compress(f40.IV, bytes(b ^ 0x5c for b in kb))
            if f40.wbytes(f40.compress(ost, f40.pad_block(h_in, 128))) == target:
                hits_b.append(v)
        cost_b = Fr(f40.COMPRESSIONS[0], 1 << t)
        require(hits_a == [true_v] and hits_b == [true_v], 'replay fixture %d: each oracle must isolate exactly the true c_par' % n)
        rows.append({'fixture': n, 'unknown_c_par_bits': t,
                     'oracle_output_with_known_k_par': {'candidates': len(hits_a), 'compressions_per_guess': float(cost_a)},
                     'oracle_published_H_in_no_k_par': {'candidates': len(hits_b), 'compressions_per_guess': float(cost_b)}})
    return rows


def opening_reference(tau=15):
    depths = f38.depths(tau, f38.K)
    leaves = sum(1 << d for d in depths)
    prg = sum((1 << (d + 1)) - 2 - d for d in depths)
    commits = f38.expanded_leaves(tau)
    calls = prg + commits
    bufs = [hashlib.sha256(b'rt-f42-%d' % i).digest() * 2 for i in range(calls)]
    sha = []
    for _ in range(9):
        t = time.perf_counter_ns()
        for b in bufs:
            hashlib.sha256(b).digest()
        sha.append((time.perf_counter_ns() - t) / 1e6)
    out = {'tau': tau, 'leaves': leaves, 'ggm_prg_nodes_rebuilt': prg, 'leaf_commitments_checked': commits,
           'sha256_calls': calls, 'hashlib_sha256_64B_median_ms': round(statistics.median(sha), 4)}
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
        data = bytes(32 * calls)
        aes = []
        for _ in range(9):
            t = time.perf_counter_ns()
            enc = Cipher(algorithms.AES(bytes(16)), modes.ECB()).encryptor()
            enc.update(data)
            aes.append((time.perf_counter_ns() - t) / 1e6)
        out['aes128_ecb_2_blocks_per_call_median_ms'] = round(statistics.median(aes), 4)
    except Exception as exc:
        out['aes128_ecb_2_blocks_per_call_median_ms'] = None
        out['aes_note'] = type(exc).__name__
    return out


def main():
    try:
        os.sched_setaffinity(0, {8})
    except Exception:
        pass
    require(f40.sha512_selftest(), 'SHA-512 compression self-test')
    b10, rows10 = f38.frontier(f38.P_T1710)
    b12, rows12 = f38.frontier(f38.P_T1712)
    require((b10, rows10[b10][2]) == (14, 228093) and (b12, rows12[b12][2]) == (15, 212870), 'F38 leaf-only frontiers')

    g, panels, rates, gsrc = load_gate()
    log('gate check %.3f ns/AND (max of panels) from %s' % (float(g) * 1e6, gsrc))
    prof = compile_profiles()
    log('compiled: ' + '; '.join('%s %d ANDs / %d bits' % (k, v['ands'], v['witness_bits']) for k, v in prof.items()))

    fronts = {}
    for label, p in PS.items():
        bt0, lm0 = frontier_gate(p, Fr(0))
        bt, lm = frontier_gate(p, g)
        fronts[label] = {'allowance_ms': round(float(f38.allowance_ms(p)), 4), 'leaf_only_tau': bt0, 'leaf_only_l_max': lm0,
                         'with_gate_tau': bt, 'with_gate_l_max': lm}
    require(fronts['P_T1710']['leaf_only_l_max'] == 228093 and fronts['P_T1712']['leaf_only_l_max'] == 212870,
            'g = 0 must reproduce the F38 frontiers')

    fits, mism = {}, 0
    for name, v in prof.items():
        w, a = v['witness_bits'], v['ands']
        cell = {}
        for label, p in PS.items():
            A = f38.allowance_ms(p)
            sat_gate, sat_leaf = [], []
            for t in range(1, f38.K + 1):
                zg, zl = z3_fit(t, w, p, g), z3_fit(t, w, p, Fr(0))
                mism += (zg != exact_fit(t, w, a, p, g)) + (zl != exact_fit(t, w, a, p, Fr(0)))
                if zg:
                    sat_gate.append(t)
                if zl:
                    sat_leaf.append(t)
            c = {'z3_sat_taus_leaf_only': sat_leaf, 'z3_sat_taus_with_gate': sat_gate}
            wire_ok = [t for t in range(1, f38.K + 1) if t * w + (t - 1) * f38.TWO_LAMBDA <= 8 * f38.CAP]
            if sat_gate:
                t0 = max(sat_gate, key=lambda t: A - cpu_ms(t, w, a, g))
                e, q = cpu_parts(t0, w, a, g)
                c.update({'tau': t0, 'expansion_ms': round(float(e), 4), 'gate_ms': round(float(q), 4),
                          'cpu_ms': round(float(e + q), 4), 'opening_budget_ms': round(float(A - e - q), 4),
                          'proof_bytes': -(-(t0 * w + (t0 - 1) * f38.TWO_LAMBDA) // 8)})
            elif wire_ok:
                t0 = min(wire_ok, key=lambda t: cpu_ms(t, w, a, g) - A)
                c.update({'least_overrun_tau': t0, 'least_overrun_ms': round(float(cpu_ms(t0, w, a, g) - A), 4)})
            cell[label] = c
        fits[name] = cell
    require(mism == 0, 'Z3 and exact rational arithmetic disagree on %d cells' % mism)

    replay = hin_replay()
    cost_a = replay[0]['oracle_output_with_known_k_par']['compressions_per_guess']
    cost_b = replay[0]['oracle_published_H_in_no_k_par']['compressions_per_guess']
    require(cost_a == 4 and cost_b == 2, 'per-guess compression counts')
    openings = opening_reference(15)

    r95, r96 = prof['r95_as_written'], prof['r96_publish_Hin']
    f95, f96 = fits['r95_as_written'], fits['r96_publish_Hin']
    r95_dead = not f95['P_T1710']['z3_sat_taus_with_gate'] and not f95['P_T1712']['z3_sat_taus_with_gate']
    r96_ok = bool(f96['P_T1712']['z3_sat_taus_with_gate'])
    o12 = f96['P_T1712'].get('opening_budget_ms')
    o10 = f96['P_T1710'].get('opening_budget_ms')
    findings = [
        'SR1-F42 %s: the F38 frontier charges GGM leaf expansion only. Adding the Turn 1734 gate check (%.3f ns/AND, worst panel) '
        'moves the P_T1710 frontier from %d bits (tau=%d) to %d bits (tau=%d); under P_T1712 it stays %d bits (tau=%d) because tau=15 is wire-bound.' % (
            'CONFIRMED' if fronts['P_T1710']['with_gate_l_max'] < 228093 else 'NOT CONFIRMED', float(g) * 1e6,
            fronts['P_T1710']['leaf_only_l_max'], fronts['P_T1710']['leaf_only_tau'], fronts['P_T1710']['with_gate_l_max'],
            fronts['P_T1710']['with_gate_tau'], fronts['P_T1712']['with_gate_l_max'], fronts['P_T1712']['with_gate_tau']),
        'R9.5 as written: %d ANDs + 512 = %d bits (bit-exact vs hashlib). Expansion-only it fitted P_T1710 at tau %s; with the gate check Z3 admits '
        'tau %s (P_T1710) and %s (P_T1712); least overrun %s ms. %s' % (
            r95['ands'], r95['witness_bits'], f95['P_T1710']['z3_sat_taus_leaf_only'] or 'none',
            f95['P_T1710']['z3_sat_taus_with_gate'] or 'none', f95['P_T1712']['z3_sat_taus_with_gate'] or 'none',
            f95['P_T1710'].get('least_overrun_ms'), 'F40 stands.' if r95_dead else 'F40 must be re-examined.'),
        'Publish-H_in variant: %d ANDs + 512 = %d bits fits at tau %s (P_T1712): %s ms expansion + %s ms gate = %s of %s ms, leaving %s ms '
        '(P_T1710: %s ms) for seed-opening verification, transcript hashing and parsing; proof %s bytes.' % (
            r96['ands'], r96['witness_bits'], f96['P_T1712']['z3_sat_taus_with_gate'] or 'none',
            f96['P_T1712'].get('expansion_ms'), f96['P_T1712'].get('gate_ms'), f96['P_T1712'].get('cpu_ms'),
            fronts['P_T1712']['allowance_ms'], o12, o10, f96['P_T1712'].get('proof_bytes')),
        'Correction to Turn 1736: its anchored fix estimate (%d bits, T1712 unsat) added the Turn 1684 compiler gap on top of a circuit that is '
        'itself bit-exact against hashlib. That circuit is an achievable construction, so %d bits is the feasibility figure for the variant. '
        'The R8-anchored floor remains valid only within the Turn 1684 compiler.' % (TURN_1736_ANCHORED_FIX, r96['witness_bits']),
        'H_in disclosure ruling: with H_in public, one c_par guess costs %d SHA-512 compressions and needs no k_par. Without H_in it costs %d and '
        'needs k_par, which a Shor attacker already gets from the disclosed K_par. Replay (%d unknown bits, %d fixtures): each oracle isolates exactly '
        'the true c_par. Classical secrecy of (c_par, k_par) falls from a 2^512 joint search to two 2^256 searches. Quantum c_par recovery loses '
        'at most 1 bit (2 vs 4 compressions per Grover iteration), the same form as F41. H_in links nothing beyond K_par.' % (
            cost_b, cost_a, REPLAY_BITS, len(replay)),
        'F36 residual: at tau=15 the native opening layer (%d GGM nodes + %d leaf commitments) must verify in <= %s ms. Reference on this core: '
        '%d SHA-256 calls through hashlib take %s ms (Python per-call overhead included); batched AES-128-ECB takes %s ms.' % (
            openings['ggm_prg_nodes_rebuilt'], openings['leaf_commitments_checked'], o12, openings['sha256_calls'],
            openings['hashlib_sha256_64B_median_ms'], openings['aes128_ecb_2_blocks_per_call_median_ms']),
        'Fix R9.7 demand: (1) adopt the publish-H_in statement at tau=15 with a circuit of <= %d bits and a debit that includes expansion plus '
        'the gate check; (2) measure a native full verifier (openings + expansion + gate check + transcript) at <= 1.2P/10 on the pod; '
        '(3) keep F31-F41.' % r96['witness_bits'],
    ]
    out = {
        'audit': 'SIT-BIP-0501 R9.5/R9.6 gate-check-inclusive width frontier (SR1-F42) and H_in disclosure ruling',
        'gate_check': {'source': gsrc, 'ns_per_and_worst': round(float(g) * 1e6, 4),
                       'panels': {k: {'and_gates': a, 'fused_ms': float(ms), 'ns_per_and': round(float(rates[k]) * 1e6, 4)}
                                  for k, (a, ms) in panels.items()}},
        'leaf_expansion_bytes_per_ms': round(float(f38.THR)),
        'compiled_profiles': prof,
        'frontiers': fronts,
        'profile_fits': fits,
        'z3_exact_mismatches': mism,
        'hin_disclosure_replay': replay,
        'opening_reference': openings,
        'f42_confirmed': fronts['P_T1710']['with_gate_l_max'] < 228093,
        'r95_as_written_fits_any_tau': not r95_dead,
        'publish_hin_fits_T1712': r96_ok,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Width and CPU model: F38 leaf expansion (Turn 1700 throughput) plus the Turn 1734 fused gate check, scaled linearly in ANDs '
                  'and taken as independent of tau. P values are Turn 1710/1712 measurements, not re-measured here. Seed-opening verification, '
                  'transcript hashing and parsing are not charged, so the remaining opening budget is an upper bound. Synthetic fixtures; '
                  'the replay truncates c_par to 8 unknown bits. v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F42 T1710 frontier %d -> %d (tau %d); R9.5 %d bits fits=%s; publish-H_in %d bits fits T1712=%s, opening budget %s ms; '
          'H_in guess %d vs %d compressions; z3/exact mismatches %d' % (
              fronts['P_T1710']['leaf_only_l_max'], fronts['P_T1710']['with_gate_l_max'], fronts['P_T1710']['with_gate_tau'],
              r95['witness_bits'], not r95_dead, r96['witness_bits'], r96_ok, o12, cost_b, cost_a, mism))


if __name__ == '__main__':
    main()
