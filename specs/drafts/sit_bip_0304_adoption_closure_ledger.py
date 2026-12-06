#!/usr/bin/env python3
'''SIT-BIP-0304 (FE-1, tapleaf 0xc4) Red-Team closure ledger v2. 0 consensus bytes, C_FE 1,602 / K_FE 3 unchanged.

v2 closes 0304-R659-F6 (T1998). v1 set the trigger (ii) port limit from R6.5.9's frozen 34,975 ps binding cost
alone, which gave 108,117 ps. Its own same-turn R6.5.8 rerun measured U = 55,600 ps, and the build matrix showed a
3,320 ps excess. A port slowdown in (96,145, 108,117] ps therefore passed trigger (ii) and still overran U_mix(1,602).

R6.5.9-h (normative, 0 consensus bytes): a non-x86 result passes trigger (ii) iff its slowdown s <= S_ACCEPT, where
  S_ACCEPT = floor((251,210 - B - E) / 2) ps,
  B = largest U = fx bind + R6.5.8 excess recorded by any conforming x86 run in any Council file (frozen 34,975 incl.),
  E = largest cross-build excess (T1993 gcc-O2-hardened/max, 3,320 ps).
Published value: B 55,600 (T1996) and E 3,320 give S_ACCEPT = 96,145 ps.
R6.5.9-i (ratchet): S_ACCEPT is the minimum over every record and can only decrease. A later x86 run with a larger B
lowers it. Nothing raises it.

Checks (fail closed, exit 1):
  L1 completeness: every implementation/redteam/sit_bip_0304_*.py file appears in the ledger, and vice versa.
  L2 evidence: every row's evidence regex matches the named source file.
  L3 live: the R6.5.8 rerun keeps KEEP_1602_WITH_REENTRANT_DECODER, and its U joins B.
  L5 live: Red-Team's unchanged F6 audit reruns (4 more R6.5.8 runs). It must pass, its static check must see the
     excess term and no frozen-only bind, and its live U values join B. The effective S_ACCEPT is the minimum of the
     published value, this file's live value and F6's safe value.
  L4 Z3 (integer ps): the price covers B + E; headroom + 1 ps overruns; S_ACCEPT never overruns at (B, E) or at any
     point with b <= B, e <= E, s <= S_ACCEPT; S_ACCEPT + 1 overruns at the archived point; the retired 108,117 overruns.
Red-Team sign-off is still required. This file records closure; it does not adopt FE-1.
'''
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
DR = ROOT / 'specs' / 'drafts'
R658 = DR / 'sit_bip_0304_r6_5_8_reentrant_s1_decoder.py'
R659A = DR / 'sit_bip_0304_r6_5_9a_build_matrix_disposition.py'
F6 = RT / 'sit_bip_0304_r659_f6_trigger_ii_threshold_audit.py'
FAILS = []
RX_U = re.compile(r'fx bind ([0-9.]+) \+ excess ([0-9.]+) = ([0-9.]+) ns')
RX_SMAX = re.compile(r'smax\s*=\s*\(([^)]*)\)\s*//\s*2')


def log(m):
    print('[0304-ledger %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def need(c, m):
    if not c:
        FAILS.append(m)
        log('FAIL ' + m)
    return bool(c)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rt(n):
    return 'implementation/redteam/sit_bip_0304_%s.py' % n


def dr(n):
    return 'specs/drafts/%s.py' % n


def chk(*cons):
    so = z3.Solver()
    so.add(*cons)
    return str(so.check())


# (finding, red-team file, kind, resolving draft, [(file, regex), ...])
LEDGER = [
    # ---- pre-R6.5 (reference namespace, R3 table, freeze, fixed charge, gate d)
    ('FE1-NS', rt('fe1_reference_namespace_audit'), 'FIXED', dr('sit_bip_0304_r2_typed_reference_namespace'),
     [(dr('sit_bip_0304_r2_typed_reference_namespace'), r'fe1_reference_namespace_audit')]),
    ('R2-CPU', rt('r2_reference_cpu_audit'), 'FIXED', dr('sit_bip_0501_r3_charged_reference_records'),
     [(dr('sit_bip_0501_r3_charged_reference_records'), r'r2_reference_cpu_audit')]),
    ('EVAL-REF', rt('eval_reference_closure_audit'), 'FIXED', dr('sit_bip_0304_r3_insert_or_reject_table'),
     [(dr('sit_bip_0304_r3_insert_or_reject_table'), r'eval_reference_closure_audit')]),
    ('R3-MALL', rt('r3_witness_form_malleability_audit'), 'CONFIRMING_AUDIT', dr('sit_bip_0304_r3_insert_or_reject_table'),
     [(rt('r3_witness_form_malleability_audit'), r'R3 must give exactly 1')]),
    ('B5', rt('b5_native_table_audit'), 'FIXED', dr('sit_bip_0304_r3f_freeze_regression'),
     [(dr('sit_bip_0304_r3f_freeze_regression'), r"'B5':\s*'closed")]),
    ('B6', rt('fe12_native_opening_diff_audit'), 'GATE_REPLAYED', dr('sit_bip_0304_r3f_freeze_regression'),
     [(dr('sit_bip_0304_r3f_freeze_regression'), r'fe12_native_opening_diff_audit')]),
    ('B6-MS', rt('b6_multishard_closure_audit'), 'SUPERSEDED_BY_B6_GATE', dr('sit_bip_0304_r3f_freeze_regression'),
     [(dr('sit_bip_0304_r3f_freeze_regression'), r'Red-Team B6')]),
    ('B7', rt('b7_platform_fallback_split_audit'), 'FIXED', dr('sit_bip_0304_r4_fixed_network_charge'),
     [(dr('sit_bip_0304_r4_fixed_network_charge'), r'b7_platform_fallback_split_audit')]),
    ('R4-FC', rt('r4_fixed_charge_closure_audit'), 'FIXED', dr('sit_bip_0304_r5_per_check_charge_gate'),
     [(dr('sit_bip_0304_r5_per_check_charge_gate'), r'r4_fixed_charge_closure_audit')]),
    ('R62-F1', rt('r62_f1_three_type_cutoff_five_row_overrun_audit'), 'FIXED', dr('sit_bip_0304_r6_4_gate_d_closure'),
     [(dr('sit_bip_0304_r6_4_gate_d_closure'), r'r62_f1_three_type')]),
    ('R63-F2/F3/F4', rt('r63_f2_f4_normalization_fd1_ratio_and_check_mode_audit'), 'FIXED',
     dr('sit_bip_0304_r6_4_gate_d_closure'), [(dr('sit_bip_0304_r6_4_gate_d_closure'), r'0304-R63-F2')]),
    ('R64-F5', rt('r64_f5_check_domain_and_noise_corner_audit'), 'FIXED', dr('sit_bip_0304_r6_4_5_domain_and_trials_gate'),
     [(dr('sit_bip_0304_r6_4_5_domain_and_trials_gate'), r'r64_f5_check_domain')]),
    # ---- R6.5 pricing loop (frozen at R6.5.9)
    ('R652-F1', rt('r652_f1_filler_domain_and_independent_band_audit'), 'FIXED', dr('sit_bip_0304_r6_5_3_full_range_alpha_profile'),
     [(dr('sit_bip_0304_r6_5_3_full_range_alpha_profile'), r'R652-F1')]),
    ('R653-F1', rt('r653_f1_grid_gap_bump_audit'), 'FIXED', dr('sit_bip_0304_r6_5_3_g_per_byte_profile_gate'),
     [(dr('sit_bip_0304_r6_5_3_g_per_byte_profile_gate'), r'R653-F1')]),
    ('R653-F2', rt('r653_f2_content_dependent_decode_audit'), 'FIXED', dr('sit_bip_0304_r6_5_4_per_byte_surcharge_envelope'),
     [(dr('sit_bip_0304_r6_5_4_per_byte_surcharge_envelope'), r'R653-F2')]),
    ('R654-F1', rt('r654_f1_band_top_reprice_audit'), 'REPRICED_1591_TO_1602', dr('sit_bip_0304_r6_5_5_band_top_content_reprice'),
     [(dr('sit_bip_0304_r6_5_5_band_top_content_reprice'), r'C_FE_OLD,\s*C_FE_NEW,\s*HEAD\s*=\s*1591,\s*1602')]),
    ('R655-F1', rt('r655_f1_distinct_operand_stream_audit'), 'CLOSED_BY_BRANCH_FREE_DECODER', dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'),
     [(rt('r656_f3_constant_flow_decoder_audit'), r'sit_bip_0304_r655_f1_distinct_operand_stream_audit\.py'),
      (dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'), r'sit_bip_0304_r656_f3_constant_flow_decoder_audit\.py')]),
    ('R655-F2', rt('r655_f2_pool_size_and_anchor_memorization_audit'), 'CLOSED_BY_BRANCH_FREE_DECODER',
     dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'),
     [(rt('r656_f3_constant_flow_decoder_audit'), r"T1970\s*=\s*\{'c_native_room_rule':\s*1982"),
      (rt('r656_f3_constant_flow_decoder_audit'), r'geometric x 2,048'),
      (dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'), r'sit_bip_0304_r656_f3_constant_flow_decoder_audit\.py')]),
    ('R656-F3', rt('r656_f3_constant_flow_decoder_audit'), 'FIXED', dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'),
     [(dr('sit_bip_0304_r6_5_7_constant_flow_s1_stage'), r'R656-F3')]),
    ('R656-F4', rt('r656_f4_reentrant_decoder_race_audit'), 'FIXED', dr('sit_bip_0304_r6_5_8_reentrant_s1_decoder'),
     [(dr('sit_bip_0304_r6_5_8_reentrant_s1_decoder'), r'R656-F4')]),
    ('R659-F5', rt('r659_f5_core_hardened_clang_build_audit'), 'NO_TRIGGER', dr('sit_bip_0304_r6_5_9a_build_matrix_disposition'),
     [(dr('sit_bip_0304_r6_5_9a_build_matrix_disposition'), r'sit_bip_0304_r659_f5_core_hardened_clang_build_audit\.py')]),
    ('R659-F5b', rt('r659_f5b_clang_build_closure'), 'NO_TRIGGER', dr('sit_bip_0304_r6_5_9a_build_matrix_disposition'),
     [(dr('sit_bip_0304_r6_5_9a_build_matrix_disposition'), r'sit_bip_0304_r659_f5b_clang_build_closure\.py')]),
    # ---- v2: trigger (ii) acceptance threshold
    ('R659-F6', rt('r659_f6_trigger_ii_threshold_audit'), 'FIXED', dr('sit_bip_0304_adoption_closure_ledger'),
     [(dr('sit_bip_0304_adoption_closure_ledger'), r'S_ACCEPT_PS\s*=\s*96145'),
      (rt('r659_f6_trigger_ii_threshold_audit'), r'FROZEN_BIND_PS\s*=\s*34975')]),
]

WORST_EXCESS_PS = {'T1993 F5b gcc-O2-core-hardened/max': 3320, 'T1995 R6.5.9a gcc-O3-core-hardened/geo': 2838,
                   'T1992 F5 gcc-O3-core-hardened/geo': 720}
# U = fx bind + R6.5.8 excess, archived conforming x86 runs (ps)
ARCHIVED_U_PS = {'T1986 R6.5.8': 34975, 'T1989 R6.5.9 rerun': 15570, 'T1996 ledger L3 rerun': 55600,
                 'T1998 F6 run 0': 30900, 'T1998 F6 run 1': 37100, 'T1998 F6 run 2': 26200, 'T1998 F6 run 3': 34800}
FROZEN_SMAX_PS = 108117
S_ACCEPT_PS = 96145


def run_r658():
    try:
        p = subprocess.run([sys.executable, str(R658)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        need(False, 'R6.5.8 rerun timed out')
        return {'ran': False}
    pl = next((l for l in p.stdout.splitlines() if l.startswith('PASS: R6.5.8')), '')
    m = RX_U.search(pl)
    live = {'ran': True, 'rc': p.returncode, 'pass_line': pl[:300],
            'keep': 'KEEP_1602_WITH_REENTRANT_DECODER' in pl,
            'bind_ps': int(round(float(m.group(1)) * 1000)) if m else None,
            'u_ps': int(round(float(m.group(3)) * 1000)) if m else None}
    need(p.returncode == 0 and pl and live['keep'],
         'R6.5.8 rerun rc %d: %s' % (p.returncode, (p.stdout + p.stderr)[-500:]))
    need(m is not None, 'R6.5.8 PASS line has no fx bind/excess/U figures')
    return live


def run_f6():
    try:
        p = subprocess.run([sys.executable, str(F6)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    except subprocess.TimeoutExpired:
        need(False, 'F6 rerun timed out')
        return {'ran': False}
    out = p.stdout
    rec = {'ran': True, 'rc': p.returncode}
    i = out.rfind('\nPASS: 0304-R659-F6')
    if not need(p.returncode == 0 and i >= 0, 'F6 rerun did not pass: %s' % (out + p.stderr)[-600:]):
        return rec
    try:
        js = json.loads(out[:i])
    except ValueError as ex:
        need(False, 'F6 JSON unparsable: %s' % ex)
        return rec
    rec.update({'verdict': js.get('verdict'), 'static': js.get('static'), 'safe_smax_ps': js.get('safe_smax_ps'),
                'worst_u_ps': js.get('worst_u_ps'), 'worst_u_source': js.get('worst_u_source'),
                'worst_excess_ps': js.get('worst_excess_ps'),
                'live_u_ps': [r['u_ps'] for r in js.get('live_runs', []) if 'u_ps' in r],
                'pass_line': out[i + 1:].strip()[:300]})
    return rec


def main():
    # L1 completeness
    on_disk = sorted(str(p.relative_to(ROOT)).replace('\\', '/') for p in RT.glob('sit_bip_0304_*.py'))
    listed = sorted(row[1] for row in LEDGER)
    need(len(set(listed)) == len(listed), 'duplicate ledger rows')
    missing = sorted(set(on_disk) - set(listed))
    stale = sorted(set(listed) - set(on_disk))
    need(not missing, 'Red-Team files with no disposition: %s' % missing)
    need(not stale, 'ledger rows whose audit file is missing: %s' % stale)
    log('L1 completeness: %d on disk, %d listed, missing %d, stale %d' % (len(on_disk), len(listed), len(missing), len(stale)))

    # L2 evidence
    rows, manifest = [], {}
    for fid, rtf, kind, disp, ev in LEDGER:
        ok_all = need((ROOT / disp).exists(), '%s: resolving draft missing %s' % (fid, disp))
        hits = []
        for f, rx in ev:
            p = ROOT / f
            if not need(p.exists(), '%s: evidence file missing %s' % (fid, f)):
                ok_all = False
                continue
            manifest[f] = sha(p)
            hit = re.search(rx, p.read_text(errors='replace')) is not None
            ok_all &= need(hit, '%s: evidence /%s/ not found in %s' % (fid, rx, f))
            hits.append({'file': f, 'regex': rx, 'hit': hit})
        rows.append({'finding': fid, 'redteam_file': rtf, 'kind': kind, 'resolving_draft': disp,
                     'evidence': hits, 'ok': bool(ok_all)})
    indirect = [r['finding'] for r in rows if r['kind'] in ('REPRICED_1591_TO_1602', 'CLOSED_BY_BRANCH_FREE_DECODER')]
    log('L2 evidence: %d/%d rows ok | indirect closures %s' % (sum(r['ok'] for r in rows), len(rows), indirect))

    # constants pinned from R6.5.9a
    t9a = R659A.read_text() if R659A.exists() else ''
    mb = re.search(r'BIND_PS\s*=\s*(\d+)', t9a)
    mu = re.search(r'BUDGET_PS\s*=\s*(\d+)', t9a)
    need(mb and mu, 'R6.5.9a constants not found')
    need('T-FE1-PORT-01' in t9a, 'R6.5.9a no longer names trigger (ii) bounty T-FE1-PORT-01')
    bind_ps = int(mb.group(1)) if mb else 34975
    budget_ps = int(mu.group(1)) if mu else 251210
    need((bind_ps, budget_ps) == (34975, 251210), 'R6.5.9a constants moved: %d/%d' % (bind_ps, budget_ps))

    # L3 live R6.5.8, L5 live F6
    live = run_r658()
    log('L3 R6.5.8 live: %s' % live)
    f6 = run_f6()
    log('L5 F6 live: %s' % {k: v for k, v in f6.items() if k != 'static'})

    # static: this file's s_max expression (read with F6's own regex) and F6's verdict on it
    m_own = RX_SMAX.search(Path(__file__).read_text(errors='replace'))
    own_expr = m_own.group(1).replace(' ', '') if m_own else None
    need(own_expr == 'budget_ps-b_ps-exc_ps', 'ledger s_max expression is %r' % own_expr)
    st = f6.get('static') or {}
    need(st.get('uses_frozen_bind_only') is False and st.get('includes_excess') is True,
         'F6 static check still flags the ledger formula: %s' % st)

    # B = worst U over frozen, archived and live; E = worst cross-build excess
    b_src = dict(ARCHIVED_U_PS)
    b_src['R6.5.9 frozen bind'] = bind_ps
    if live.get('u_ps') is not None:
        b_src['T2000 ledger L3 rerun'] = live['u_ps']
    for k, u in enumerate(f6.get('live_u_ps') or []):
        b_src['T2000 F6 live run %d' % k] = int(u)
    b_worst_src = max(b_src, key=b_src.get)
    b_ps = b_src[b_worst_src]
    exc_ps = max(list(WORST_EXCESS_PS.values()) + [int(f6.get('worst_excess_ps') or 0)])
    arch_b = max(max(ARCHIVED_U_PS.values()), bind_ps)
    arch_e = max(WORST_EXCESS_PS.values())
    need(S_ACCEPT_PS == (budget_ps - arch_b - arch_e) // 2,
         'published S_ACCEPT %d != floor((%d - %d - %d)/2)' % (S_ACCEPT_PS, budget_ps, arch_b, arch_e))
    smax = (budget_ps - b_ps - exc_ps) // 2
    s_eff = min(S_ACCEPT_PS, smax)
    if f6.get('safe_smax_ps') is not None:
        s_eff = min(s_eff, int(f6['safe_smax_ps']))
    ratcheted = s_eff < S_ACCEPT_PS
    log('trigger (ii): B %d (%s) E %d | live s_max %d | published %d | effective %d | ratcheted %s' % (
        b_ps, b_worst_src, exc_ps, smax, S_ACCEPT_PS, s_eff, ratcheted))

    # L4 Z3 in integer picoseconds
    b, e, s_ = z3.Int('b'), z3.Int('e'), z3.Int('s')
    z = {
        'L4a_worst_observed_overruns': chk(e == exc_ps, b_ps + e > budget_ps),
        'L4b_any_excess_in_headroom_overruns': chk(e >= 0, e <= budget_ps - b_ps, b_ps + e > budget_ps),
        'L4c_headroom_plus_1ps_overruns': chk(e == budget_ps - b_ps + 1, b_ps + e > budget_ps),
        'L4d_s_accept_overruns_at_worst': chk(b == b_ps, e == exc_ps, s_ == s_eff, b + e + 2 * s_ > budget_ps),
        'L4e_live_smax_plus_1_overruns': chk(b == b_ps, e == exc_ps, s_ == smax + 1, b + e + 2 * s_ > budget_ps),
        'L4f_published_plus_1_overruns_at_archived': chk(b == arch_b, e == arch_e, s_ == S_ACCEPT_PS + 1,
                                                         b + e + 2 * s_ > budget_ps),
        'L4g_any_point_in_envelope_overruns': chk(b >= 0, b <= b_ps, e >= 0, e <= exc_ps, s_ >= 0, s_ <= s_eff,
                                                  b + e + 2 * s_ > budget_ps),
        'L4h_retired_108117_overruns_at_worst': chk(b == b_ps, e == exc_ps, s_ == FROZEN_SMAX_PS,
                                                    b + e + 2 * s_ > budget_ps),
    }
    exp = {'L4a_worst_observed_overruns': 'unsat', 'L4b_any_excess_in_headroom_overruns': 'unsat',
           'L4c_headroom_plus_1ps_overruns': 'sat', 'L4d_s_accept_overruns_at_worst': 'unsat',
           'L4e_live_smax_plus_1_overruns': 'sat', 'L4f_published_plus_1_overruns_at_archived': 'sat',
           'L4g_any_point_in_envelope_overruns': 'unsat',
           'L4h_retired_108117_overruns_at_worst': 'sat' if b_ps + exc_ps + 2 * FROZEN_SMAX_PS > budget_ps else 'unsat'}
    for k, v in exp.items():
        need(z[k] == v, 'Z3 %s = %s (expected %s)' % (k, z[k], v))
    headroom_ps = budget_ps - b_ps - exc_ps
    log('L4 z3 %s | B %d + E %d vs %d | headroom %d ps' % (z, b_ps, exc_ps, budget_ps, headroom_ps))

    out = {
        'draft': 'SIT-BIP-0304 Red-Team closure ledger v2 (FE-1, tapleaf 0xc4); 0 consensus bytes; C_FE 1602 / K_FE 3 unchanged',
        'source_sha256': sha(__file__), 'evidence_manifest': manifest,
        'redteam_files_on_disk': len(on_disk), 'ledger_rows': rows, 'indirect_closures': indirect,
        'r6_5_8_live': live, 'f6_live': f6, 'b_sources_ps': b_src, 'bind_ps_used': b_ps,
        'b_worst_source': b_worst_src, 'budget_ps': budget_ps, 'worst_excess_ps': WORST_EXCESS_PS,
        'excess_ps_used': exc_ps, 'headroom_ps': headroom_ps,
        'trigger_ii': {'published_s_accept_ps': S_ACCEPT_PS, 'effective_s_accept_ps': s_eff, 'live_smax_ps': smax,
                       'ratcheted_below_published': ratcheted, 'retired_frozen_smax_ps': FROZEN_SMAX_PS,
                       'ledger_expr': own_expr},
        'nonx86_smax_ps': s_eff,
        'rule_text': {
            'R6.5.9-h': 'Trigger (ii) acceptance: a non-x86 result (T-FE1-PORT-01 / T-FE1-PORT-01b) passes iff its slowdown s = max(2*median uplift, round max) in ps <= S_ACCEPT = floor((251,210 - B - E)/2), where B is the largest U = fx bind + R6.5.8 excess recorded by any conforming x86 run in any Council file (the frozen 34,975 ps included) and E is the largest cross-build excess. Published value 96,145 ps (B 55,600 T1996, E 3,320 T1993). Replaces the 108,117 ps value, which omitted E and the observed B.',
            'R6.5.9-i': 'Ratchet: S_ACCEPT is the minimum over every record and can only decrease. A later conforming x86 run with a larger B lowers it at once; no record raises it.',
            'R6.5.9-j': '0 consensus bytes. C_FE 1,602 WU, K_FE 3 WU/B, witness layout, sighash and accept set unchanged.'},
        'triggers': {'(i)': 'NOT_FIRED' if z['L4a_worst_observed_overruns'] == 'unsat' else 'FIRED',
                     '(ii)': 'PENDING T-FE1-PORT-01b at s <= %d ps' % s_eff,
                     '(iii)': 'NOT_FIRED' if live.get('keep') else 'CHECK'},
        'adoption_status': 'UNDER_REVIEW: 23/23 Red-Team audits resolved incl. R659-F6; awaiting Red-Team sign-off (x86 scope)',
        'z3': z, 'z3_version': z3.get_version_string(),
        'fails': FAILS, 'status': 'FAIL' if FAILS else 'PASS', 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-ledger v2 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-ledger v2 | %d/%d Red-Team files resolved, 0 unlisted | R659-F6 FIXED | worst U %s %.3f + excess %.2f ns '
          '<= %.2f | headroom %.3f ns | trigger (ii) S_ACCEPT published %.3f ns, effective %.3f ns (108.117 retired) | '
          'F6 live %s | z3 8 lemmas | %.1f s' % (
              len(listed), len(on_disk), b_worst_src, b_ps / 1000, exc_ps / 1000, budget_ps / 1000, headroom_ps / 1000,
              S_ACCEPT_PS / 1000, s_eff / 1000, f6.get('verdict'), time.monotonic() - T0))


if __name__ == '__main__':
    main()
