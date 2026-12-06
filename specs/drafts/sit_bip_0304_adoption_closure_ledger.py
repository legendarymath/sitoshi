#!/usr/bin/env python3
'''SIT-BIP-0304 (FE-1, tapleaf 0xc4) Red-Team closure ledger. 0 consensus bytes, no price change.

Purpose: before FE-1 can leave UNDER_REVIEW, every Red-Team audit file written against SIT-BIP-0304 must name
the draft that resolved it. Three R6.5 findings (R654-F1, R655-F1, R655-F2) were never cited by ID in an
Architect draft. They were closed indirectly:
  R654-F1 (T1961, band-top content penalty)  -> R6.5.5 repriced C_FE 1,591 -> 1,602 WU.
  R655-F1 (T1965, distinct-operand streams)  -> T1975 (R656-F3) re-timed distinct pools with a branch-free decoder;
                                                R6.5.7 made that decoder normative and kept 1,602 WU.
  R655-F2 (T1970, 2,048-operand pools, anchor) -> the same T1975 audit timed geometric x 2,048 distinct operands
                                                against T1970's 1,982 WU room-rule figure. The native
                                                (repeated) Falcon anchor stays binding: a slower distinct anchor
                                                only enlarges the FU budget, so the native anchor is conservative.

Checks (fail closed, exit 1):
  L1 completeness: every implementation/redteam/sit_bip_0304_*.py file appears in the ledger, and vice versa.
  L2 evidence: every ledger row's evidence regex matches the named source file.
  L3 live: R6.5.8 rerun prints its PASS line with KEEP_1602_WITH_REENTRANT_DECODER (conformance, 16-thread race,
     T1981 rerun on the frozen fe1r_decode_acc kernel).
  L4 Z3 (integer picoseconds): bind + worst excess observed in any run (T1993 3.32 ns, R6.5.9a 2.838 ns) fits
     the U_mix(1,602) = 251.21 ns budget; one picosecond past the headroom overruns; the non-x86 slowdown that
     trigger (ii) tolerates is floor((budget - bind)/2).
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
FAILS = []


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
]

WORST_EXCESS_PS = {'T1993 F5b gcc-O2-core-hardened/max': 3320, 'T1995 R6.5.9a gcc-O3-core-hardened/geo': 2838,
                   'T1992 F5 gcc-O3-core-hardened/geo': 720}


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

    # L3 live rerun of R6.5.8
    live = {'ran': False}
    try:
        p = subprocess.run([sys.executable, str(R658)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
        pl = next((l for l in p.stdout.splitlines() if l.startswith('PASS: R6.5.8')), '')
        mbind = re.search(r'fx bind ([0-9.]+)', pl)
        live = {'ran': True, 'rc': p.returncode, 'pass_line': pl[:300],
                'keep': 'KEEP_1602_WITH_REENTRANT_DECODER' in pl,
                'live_bind_ns': float(mbind.group(1)) if mbind else None}
        need(p.returncode == 0 and pl and live['keep'],
             'R6.5.8 rerun rc %d: %s' % (p.returncode, (p.stdout + p.stderr)[-500:]))
    except subprocess.TimeoutExpired:
        need(False, 'R6.5.8 rerun timed out')
    log('L3 R6.5.8 live: %s' % live)

    # L4 Z3 in integer picoseconds
    live_bind_ps = int(round((live.get('live_bind_ns') or 0) * 1000))
    b_ps = max(bind_ps, live_bind_ps)
    exc_ps = max(WORST_EXCESS_PS.values())
    e, s_ = z3.Int('e'), z3.Int('s')
    z = {}
    so = z3.Solver(); so.add(e == exc_ps, b_ps + e > budget_ps); z['L4a_worst_observed_overruns'] = str(so.check())
    so = z3.Solver(); so.add(e >= 0, e <= budget_ps - b_ps, b_ps + e > budget_ps); z['L4b_any_excess_in_headroom_overruns'] = str(so.check())
    so = z3.Solver(); so.add(e == budget_ps - b_ps + 1, b_ps + e > budget_ps); z['L4c_headroom_plus_1ps_overruns'] = str(so.check())
    smax = (budget_ps - bind_ps) // 2
    so = z3.Solver(); so.add(s_ == smax, bind_ps + 2 * s_ > budget_ps); z['L4d_nonx86_smax_overruns'] = str(so.check())
    so = z3.Solver(); so.add(s_ == smax + 1, bind_ps + 2 * s_ > budget_ps); z['L4e_nonx86_smax_plus_1_overruns'] = str(so.check())
    exp = {'L4a_worst_observed_overruns': 'unsat', 'L4b_any_excess_in_headroom_overruns': 'unsat',
           'L4c_headroom_plus_1ps_overruns': 'sat', 'L4d_nonx86_smax_overruns': 'unsat',
           'L4e_nonx86_smax_plus_1_overruns': 'sat'}
    for k, v in exp.items():
        need(z[k] == v, 'Z3 %s = %s (expected %s)' % (k, z[k], v))
    headroom_ps = budget_ps - b_ps - exc_ps
    log('L4 z3 %s | bind %d ps + excess %d ps vs %d | headroom %d ps | s_max %d ps' % (z, b_ps, exc_ps, budget_ps, headroom_ps, smax))

    out = {
        'draft': 'SIT-BIP-0304 Red-Team closure ledger (FE-1, tapleaf 0xc4); 0 consensus bytes; C_FE 1602 / K_FE 3 unchanged',
        'source_sha256': sha(__file__), 'evidence_manifest': manifest,
        'redteam_files_on_disk': len(on_disk), 'ledger_rows': rows, 'indirect_closures': indirect,
        'r6_5_8_live': live, 'bind_ps_used': b_ps, 'budget_ps': budget_ps,
        'worst_excess_ps': WORST_EXCESS_PS, 'headroom_ps': headroom_ps, 'nonx86_smax_ps': smax,
        'triggers': {'(i)': 'NOT_FIRED', '(ii)': 'PENDING T-FE1-PORT-01', '(iii)': 'NOT_FIRED' if live.get('keep') else 'CHECK'},
        'adoption_status': 'UNDER_REVIEW: all Red-Team audits resolved; awaiting Red-Team sign-off (x86 scope)',
        'z3': z, 'z3_version': z3.get_version_string(),
        'fails': FAILS, 'status': 'FAIL' if FAILS else 'PASS', 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-ledger | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-ledger | %d/%d Red-Team files resolved, 0 unlisted | indirect %s | R6.5.8 live KEEP | '
          'bind %.3f + excess %.2f ns <= %.2f | headroom %.3f ns | non-x86 s_max %.3f ns | z3 5 lemmas | %.1f s' % (
              len(listed), len(on_disk), ','.join(indirect), b_ps / 1000, exc_ps / 1000, budget_ps / 1000,
              headroom_ps / 1000, smax / 1000, time.monotonic() - T0))


if __name__ == '__main__':
    main()
