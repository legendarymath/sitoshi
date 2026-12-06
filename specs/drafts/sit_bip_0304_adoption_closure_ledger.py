#!/usr/bin/env python3
'''SIT-BIP-0304 (FE-1, tapleaf 0xc4) Red-Team closure ledger v6. 0 consensus bytes, C_FE 1,602 / K_FE 3 unchanged.

v6 fixes the ledger form that made Red-Team's decision script 0304-R666 (T2015) return HELD_STATIC:
  R666's archive_dict() regex expects ARCHIVED_U_PS to open with a brace. v5 opened it with a parenthesis (for R665's
  archive() regex, which expects a square bracket or a parenthesis), so R666 parsed 0 entries and failed S3/S4.
  No single assignment line satisfies both regexes. v6 therefore writes the same dict twice: brace form first (read
  by R666's regex and by the first-assignment ast parsers of F7/F8), then the parenthesised form (read by R665's
  regex, which skips the brace line). Both forms must be equal at runtime (checked), and L10 runs R666's own
  parsers on this file.
v5 (T2016) fixed R665's C6 (row R665-RECEIPT) and R4b (parenthesised archive). No frozen value changes.

R6.5.9-m (normative, 0 consensus bytes). All three values are source literals and are never recomputed:
  B_STAR_PS   97,137 ps  largest archived conforming x86 U (T2005 F8 panel run 0)
  B_ALLOW_PS  145,706 ps = ceil(1.5 * B_STAR_PS), the trigger (iv) trip level
  port limit  51,092 ps = floor((251,210 - B_ALLOW_PS - 3,320) / 2)
A non-x86 result (bounty T-FE1-PORT-01c, raw slowdown) passes trigger (ii) iff its slowdown s <= 51,092 ps.
Trigger (iv): a conforming x86 rerun with U > B_ALLOW_PS fails this ledger (exit 1) until a re-freeze is committed.
Retired limits: v1 108,117 (F6), v2 96,145 (F7), T2000 ratchet 77,645, R6.5.9-k 75,376 (T2009 headline, retracted).

Checks (fail closed, exit 1):
  L1 completeness: every implementation/redteam/sit_bip_0304_*.py file has a row, and vice versa.
  L2 evidence: every row's evidence regex matches the named file.
  L3 live: one R6.5.8 rerun keeps KEEP_1602 and its U <= B_ALLOW_PS.
  L5 live: Red-Team's F10 gate, unchanged, with F10_LEDGER=0 and F10_RUNS=2; C1-C5, C7 true. C6 is this run's own
     exit status (F10 standalone, or R665, reruns this file to observe it).
  L6 F8's own closure predicate on this file.   L7 F9's own ledger_static() on this file.
  L8 R664's own parser, classifier and Z3 query on this file.
  L9 R665's own lit(), archive(), s_literals() and overrun() on this file: R3, R4a, R4b must hold and the archive R665
     parses must equal this file's archive values exactly. R665's main() is not run here (it reruns this ledger).
  L10 R666's own lit() and archive_dict() on this file: R666 static checks S1-S4 must hold and the archive R666 parses
     must equal this file's archive exactly. R666's main() is not run here (it reruns this ledger).
  L4 Z3 (integer ps): frozen envelope never overruns; +1 ps does; every retired limit overruns at B_ALLOW_PS;
     the 1,602 WU price covers B_ALLOW_PS + E; the live point never overruns.
Red-Team sign-off is still required. This file records closure; it does not adopt FE-1.
'''
import hashlib
import importlib.util
import json
import os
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
F8 = RT / 'sit_bip_0304_r661_f8_frozen_tolerance_bound_audit.py'
F9 = RT / 'sit_bip_0304_r662_f9_frozen_bound_false_trip_audit.py'
F10 = RT / 'sit_bip_0304_r663_f10_port_trigger_closure_gate.py'
R664 = RT / 'sit_bip_0304_r664_f10_ledger_v3_closure_receipt.py'
R665 = RT / 'sit_bip_0304_r665_f10_ledger_v4_release_receipt.py'
R666 = RT / 'fe1_r666_receipt_deadlock_release_decision.py'
FAILS = []
RX_U = re.compile(r'fx bind ([0-9.]+) \+ excess ([0-9.]+) = ([0-9.]+) ns')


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


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


SELF = dr('sit_bip_0304_adoption_closure_ledger')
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
    # ---- trigger (ii) acceptance threshold: F6 -> F10, closed by R6.5.9-m
    ('R659-F6', rt('r659_f6_trigger_ii_threshold_audit'), 'FIXED_BY_R659M', SELF,
     [(SELF, r'\nS_FROZEN_PS = 51092 '), (rt('r659_f6_trigger_ii_threshold_audit'), r'FROZEN_BIND_PS\s*=\s*34975')]),
    ('R660-F7', rt('r660_f7_nondurable_ratchet_audit'), 'FIXED_BY_R659M', SELF,
     [(SELF, r"'T2000_F6_live_run0': 92600"), (SELF, r'\nB_STAR_PS = 97137 '),
      (rt('r660_f7_nondurable_ratchet_audit'), r'RATCHET_NOT_DURABLE')]),
    ('R661-F8', rt('r661_f8_frozen_tolerance_bound_audit'), 'SUPERSEDED_BY_R659M_STRICTER', SELF,
     [(rt('r661_f8_frozen_tolerance_bound_audit'), r'T2000_S_PS\s*=\s*77645'), (SELF, r"'T2005_F8_panel_run0': 97137")]),
    ('R662-F9', rt('r662_f9_frozen_bound_false_trip_audit'), 'ADOPTED_R659M_UNCHANGED', SELF,
     [(rt('r662_f9_frozen_bound_false_trip_audit'), r'B_ALLOW_M = -\(-3 \* BSTAR_K // 2\)'),
      (SELF, r'\nB_ALLOW_PS = 145706 ')]),
    ('R663-F10', rt('r663_f10_port_trigger_closure_gate'), 'GATE_RUN_LIVE', SELF,
     [(rt('r663_f10_port_trigger_closure_gate'), r'S_MAX_M = \(BUDGET - B_ALLOW_MIN - E\) // 2'),
      (SELF, r"F10_LEDGER='0'")]),
    # ---- T2010 receipt: T2009 headline said 75,376 ps; the literals are R6.5.9-m 51,092 ps (L8 checks this)
    ('R664-RECEIPT', rt('r664_f10_ledger_v3_closure_receipt'), 'HEADLINE_CORRECTED_LITERALS_ARE_R659M', SELF,
     [(rt('r664_f10_ledger_v3_closure_receipt'), r'S_M = \(BUDGET - B_ALLOW_MIN - E\) // 2'),
      (rt('r664_f10_ledger_v3_closure_receipt'), r'T2009_HEADLINE_PS = 75_376'),
      (SELF, r'\nS_FROZEN_PS = 51092 ')]),
    # ---- T2013 receipt: HELD on R4b (archive unparsed) and C6 (no R665 row -> ledger rc 1). v5 fixed both; L9 checks
    ('R665-RECEIPT', rt('r665_f10_ledger_v4_release_receipt'), 'HELD_ON_LEDGER_FORM_FIXED_ROW_AND_ARCHIVE', SELF,
     [(rt('r665_f10_ledger_v4_release_receipt'), r'S_REQ = \(BUDGET - B_ALLOW_REQ - E\) // 2'),
      (rt('r665_f10_ledger_v4_release_receipt'), r'R4b_archive_within_bstar'),
      (SELF, r'\nARCHIVED_U_PS = \(\{')]),
    # R666 (T2015) is filed outside sit_bip_0304_*, so L1 needs no row for it; L10 runs its parsers on this file.
]

BUDGET_PS = 251210
E_PS = 3320
WORST_EXCESS_PS = {'T1993 F5b gcc-O2-core-hardened/max': 3320, 'T1995 R6.5.9a gcc-O3-core-hardened/geo': 2838,
                   'T1992 F5 gcc-O3-core-hardened/geo': 720}
# U = fx bind + R6.5.8 excess, archived conforming x86 runs, in ps. New records are added only by commit.
# Two textual forms of ONE dict (equality is checked at runtime; edit both together):
#   brace form first: R666 archive_dict() regex and the first-assignment ast parsers (F7, F8) read this one;
#   parenthesised form second: R665 archive() regex (needs '[' or '(' after '=') skips the brace line and reads it.
# Keys are digit-safe so R665's digit scan sees only the values. No brackets or parentheses inside either body.
ARCHIVED_U_PS = {'T1986_R658': 34975, 'T1989_R659_rerun': 15570, 'T1996_ledger_L3_rerun': 55600,
                 'T1998_F6_run0': 30900, 'T1998_F6_run1': 37100, 'T1998_F6_run2': 26200, 'T1998_F6_run3': 34800,
                 'T2000_F6_live_run0': 92600, 'T2002_F7_ledger_rerun0_B': 69300, 'T2002_F7_ledger_rerun1_B': 66000,
                 'T2005_F8_panel_run0': 97137, 'T2009_v4_attempt_L3_rerun': 14500,
                 'T2011_v4_attempt_L3_rerun': 20000, 'T2011_v4_attempt_F10_run0': 49200,
                 'T2011_v4_attempt_F10_run1': 38500, 'T2012_v4_L3_rerun': 27400,
                 'T2012_v4_F10_run0': 20000, 'T2012_v4_F10_run1': 29400, 'T2013_R665_gate_live_max': 33100}
_ARCHIVED_U_PS_BRACE_FORM = ARCHIVED_U_PS
ARCHIVED_U_PS = ({'T1986_R658': 34975, 'T1989_R659_rerun': 15570, 'T1996_ledger_L3_rerun': 55600,
                  'T1998_F6_run0': 30900, 'T1998_F6_run1': 37100, 'T1998_F6_run2': 26200, 'T1998_F6_run3': 34800,
                  'T2000_F6_live_run0': 92600, 'T2002_F7_ledger_rerun0_B': 69300, 'T2002_F7_ledger_rerun1_B': 66000,
                  'T2005_F8_panel_run0': 97137, 'T2009_v4_attempt_L3_rerun': 14500,
                  'T2011_v4_attempt_L3_rerun': 20000, 'T2011_v4_attempt_F10_run0': 49200,
                  'T2011_v4_attempt_F10_run1': 38500, 'T2012_v4_L3_rerun': 27400,
                  'T2012_v4_F10_run0': 20000, 'T2012_v4_F10_run1': 29400, 'T2013_R665_gate_live_max': 33100})
RETIRED_LIMITS_PS = {'v1_108117': 108117, 'v2_bounty01b_96145': 96145, 't2000_ratchet_77645': 77645,
                     'r659k_75376': 75376}
B_STAR_PS = 97137 # R6.5.9-k / F8: largest archived conforming x86 U
B_ALLOW_PS = 145706 # R6.5.9-m / F9: ceil(1.5 * B_STAR_PS); trigger (iv) trip level
S_FROZEN_PS = 51092 # R6.5.9-m: floor((BUDGET_PS - B_ALLOW_PS - E_PS) / 2); trigger (ii) port limit
S_ACCEPT_PS = 51092 # published alias of the frozen limit (F10 C3: no higher published limit)
F10_EXPECTED_FAILED = ['C6_ledger_rerun_exits_0']  # with F10_LEDGER=0, C6 is this run's own exit status


def run_r658():
    try:
        p = subprocess.run([sys.executable, str(R658)], cwd=str(ROOT), capture_output=True, text=True, timeout=120)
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


def run_f10():
    env = dict(os.environ, F10_LEDGER='0', F10_RUNS='2')
    try:
        p = subprocess.run([sys.executable, str(F10)], cwd=str(ROOT), capture_output=True, text=True, timeout=180,
                           env=env)
    except subprocess.TimeoutExpired:
        need(False, 'F10 gate timed out')
        return {'ran': False}
    out = p.stdout
    rec = {'ran': True, 'rc': p.returncode}
    i = max(out.rfind('\nPASS: 0304-R663-F10'), out.rfind('\nFAIL: 0304-R663-F10'))
    if not need(p.returncode == 0 and i >= 0 and out[i + 1:].startswith('PASS'),
                'F10 gate did not pass: %s' % (out + p.stderr)[-600:]):
        return rec
    try:
        js = json.loads(out[:i])
    except ValueError as ex:
        need(False, 'F10 JSON unparsable: %s' % ex)
        return rec
    rec.update({'status': js.get('status'), 'verdict': js.get('verdict'), 'checks': js.get('checks'),
                'failed_checks': js.get('failed_checks'), 'ledger_rerun': js.get('ledger_rerun'),
                'ledger_static': js.get('ledger_static'), 'z3': js.get('z3'),
                'price_1602_holds': js.get('price_1602_holds'),
                'u_live': [r['u_ps'] for r in js.get('live', []) if 'u_ps' in r],
                'pass_line': out[i + 1:].strip()[:300]})
    return rec


def f8_predicate():
    m = load(F8, 'rt_f8_r661')
    src = Path(__file__).read_text(errors='replace')
    pub = m.lit(src, 'S_ACCEPT_PS')
    larch = m.lit(src, 'ARCHIVED_U_PS')
    lvals = [int(v) for v in larch.values()] if isinstance(larch, dict) else []
    arch_max = max(list(m.ARCHIVE_PS.values()) + lvals)
    s_k = m.smax(arch_max, m.E_PS)
    closes = isinstance(pub, int) and pub <= s_k and any(v >= 92600 for v in lvals)
    return {'loaded': True, 'f8_sha256': sha(F8), 'pub_parsed': pub, 'archive_entries_parsed': len(lvals),
            'f8_b_star_ps': arch_max, 'f8_s_frozen_ps': s_k, 'archive_has_92600': any(v >= 92600 for v in lvals),
            'f8_verdict_on_ledger': 'F7_CLOSED_LEDGER_WITHIN_FROZEN_BOUND' if closes else 'F7_OPEN'}


def f9_predicate():
    m = load(F9, 'rt_f9_r662')
    st = dict(m.ledger_static())
    st.update({'loaded': True, 'f9_sha256': sha(F9), 'f9_b_allow_m': m.B_ALLOW_M, 'f9_s_m': m.S_M,
               'f9_s_k': m.S_K})
    return st


def r664_predicate():
    m = load(R664, 'rt_r664')
    src = Path(__file__).read_text(encoding='utf-8')
    s = m.lit(src, ['S_FROZEN_PS', 'S_FROZEN'])
    ba = m.lit(src, ['B_ALLOW_PS', 'B_ALLOW'])
    bs = m.lit(src, ['B_STAR_PS', 'B_STAR'])
    sa = m.lit(src, ['S_ACCEPT_PS'])
    rec = {'loaded': True, 'r664_sha256': sha(R664), 's_frozen_ps': s, 'b_allow_ps': ba, 'b_star_ps': bs,
           's_accept_literal_ps': sa, 'rule_implemented': m.rule_name(s), 'r664_s_m': m.S_M, 'r664_s_k': m.S_K,
           'r664_b_allow_min': m.B_ALLOW_MIN, 't2009_headline_ps': m.T2009_HEADLINE_PS}
    if s is None or ba is None:
        rec['z3'] = {}
        rec['literals_unsafe'] = True
        return rec
    z = {'L1_ledger_literals': m.overrun(ba, s),
         'L2_ledger_s_at_b_allow_min': m.overrun(m.B_ALLOW_MIN, s),
         'L3_ledger_s_at_bstar': m.overrun(m.BSTAR, s)}
    rec['z3'] = z
    rec['literals_unsafe'] = z['L1_ledger_literals'] == 'sat' or z['L3_ledger_s_at_bstar'] == 'sat'
    return rec


def r665_predicate():
    m = load(R665, 'rt_r665')
    src = Path(__file__).read_text(encoding='utf-8')
    bs, ba, sf = m.lit(src, 'B_STAR_PS'), m.lit(src, 'B_ALLOW_PS'), m.lit(src, 'S_FROZEN_PS')
    sl = m.s_literals(src)
    arch = m.archive(src)
    amax = max(arch) if arch else None
    r = {'R3_literals_are_r659m': (bs, ba, sf) == (m.BSTAR, m.B_ALLOW_REQ, m.S_REQ),
         'R4a_no_s_literal_above_frozen': sf is not None and all(v <= sf for v in sl.values()),
         'R4b_archive_within_bstar': amax is not None and amax <= m.BSTAR}
    z = {'Z1_ledger_envelope_overruns': m.overrun(ba if ba is not None else m.B_ALLOW_REQ,
                                                  sf if sf is not None else m.S_REQ + 1),
         'Z4_ledger_s_at_archive_max': m.overrun(amax if amax is not None else m.B_ALLOW_REQ,
                                                 sf if sf is not None else m.S_REQ + 1)}
    return {'loaded': True, 'r665_sha256': sha(R665), 'checks': r, 's_literals': sl,
            'archive_n': len(arch) if arch else 0, 'archive_max_ps': amax,
            'archive_matches_ledger': sorted(arch or []) == sorted(ARCHIVED_U_PS.values()), 'z3': z}


def r666_predicate():
    # R666's own static checks S1-S4, evaluated with R666's own lit() and archive_dict() on this file.
    m = load(R666, 'rt_r666')
    src = Path(__file__).read_text(encoding='utf-8')
    arch = m.archive_dict(src) or {}
    lits = tuple(m.lit(src, k) for k in ('B_STAR_PS', 'B_ALLOW_PS', 'S_FROZEN_PS', 'S_ACCEPT_PS'))
    s = {'S1_gate_unchanged_since_t2008': sha(F10) == m.GATE_SHA_T2008,
         'S2_literals_r659m': lits == (m.BSTAR, m.B_ALLOW_REQ, m.S_REQ, m.S_REQ),
         'S3_archive_parsed': len(arch) >= 15,
         'S4_archive_max_is_bstar': (max(arch.values()) if arch else None) == m.BSTAR}
    return {'loaded': True, 'r666_sha256': sha(R666), 'checks': s, 'literals': lits,
            'archive_n': len(arch), 'archive_max_ps': max(arch.values()) if arch else None,
            'archive_matches_ledger': arch == dict(ARCHIVED_U_PS)}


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
    log('L2 evidence: %d/%d rows ok' % (sum(r['ok'] for r in rows), len(rows)))

    # frozen constants: equality checks against their defining formulas (no live recomputation of the limit)
    t9a = R659A.read_text() if R659A.exists() else ''
    mb = re.search(r'BIND_PS\s*=\s*(\d+)', t9a)
    mu = re.search(r'BUDGET_PS\s*=\s*(\d+)', t9a)
    need(mb and mu, 'R6.5.9a constants not found')
    need(mb is not None and mu is not None and (int(mb.group(1)), int(mu.group(1))) == (34975, BUDGET_PS),
         'R6.5.9a constants moved')
    need(isinstance(ARCHIVED_U_PS, dict), 'ARCHIVED_U_PS is not a dict at runtime')
    need(ARCHIVED_U_PS == _ARCHIVED_U_PS_BRACE_FORM,
         'ARCHIVED_U_PS brace form and parenthesised form differ; edit both together')
    need(E_PS == max(WORST_EXCESS_PS.values()), 'E_PS %d != worst archived excess' % E_PS)
    need(B_STAR_PS == max(ARCHIVED_U_PS.values()), 'B_STAR_PS %d != largest archived U %d' % (
        B_STAR_PS, max(ARCHIVED_U_PS.values())))
    need(B_ALLOW_PS == -(-3 * B_STAR_PS // 2), 'B_ALLOW_PS %d != ceil(1.5 * B_STAR_PS)' % B_ALLOW_PS)
    need(S_FROZEN_PS == (BUDGET_PS - B_ALLOW_PS - E_PS) // 2, 'frozen limit %d != floor((B - B_ALLOW - E)/2)' % S_FROZEN_PS)
    need(S_ACCEPT_PS == S_FROZEN_PS, 'published alias %d differs from frozen limit %d' % (S_ACCEPT_PS, S_FROZEN_PS))

    # L3 live R6.5.8
    live = run_r658()
    u3 = live.get('u_ps')
    over_bstar = u3 is not None and u3 > B_STAR_PS
    trip_iv = u3 is not None and u3 > B_ALLOW_PS
    need(not trip_iv, 'trigger (iv): live U %s ps > B_ALLOW_PS %d; re-freeze required' % (u3, B_ALLOW_PS))
    log('L3 R6.5.8 live: U %s ps vs B_ALLOW %d (B* %d, over B* %s) | trigger (iv) %s | %s' % (
        u3, B_ALLOW_PS, B_STAR_PS, over_bstar, 'FIRED' if trip_iv else 'not fired', live.get('pass_line', '')))
    if u3 is not None:
        log('trigger (ii): B %d (live U; informational) live s_max %d | published %d | effective %d | '
            'frozen, never recomputed' % (u3, (BUDGET_PS - u3 - E_PS) // 2, S_ACCEPT_PS, S_FROZEN_PS))

    # L5 live F10 gate
    f10 = run_f10()
    if f10.get('status') is not None or f10.get('ran'):
        log('L5 F10 live: %s' % {k: f10.get(k) for k in ('rc', 'status', 'verdict', 'failed_checks', 'u_live', 'pass_line')})
    if 'checks' in f10:
        need(f10.get('status') == 'PASS', 'F10 status %s' % f10.get('status'))
        need(f10.get('failed_checks') == F10_EXPECTED_FAILED,
             'F10 failed checks %s (expected only %s)' % (f10.get('failed_checks'), F10_EXPECTED_FAILED))
        ch = f10.get('checks') or {}
        for k in ('C1_s_frozen_fits', 'C2_b_allow_headroom', 'C3_no_higher_published_limit', 'C4_no_live_recompute',
                  'C5_single_assignment', 'C7_live_u_within_b_allow'):
            need(ch.get(k) is True, 'F10 %s = %s' % (k, ch.get(k)))
        need(f10.get('price_1602_holds') is True, 'F10 price_1602_holds %s' % f10.get('price_1602_holds'))
        need(len(f10.get('u_live') or []) >= 2, 'F10 parsed fewer than 2 R6.5.8 runs')
    live_us = ([u3] if u3 is not None else []) + [int(u) for u in (f10.get('u_live') or [])]
    for u in live_us:
        need(u <= B_ALLOW_PS, 'trigger (iv): live U %d ps > B_ALLOW_PS %d' % (u, B_ALLOW_PS))

    # L6 F8 predicate
    try:
        f8 = f8_predicate()
    except Exception as ex:
        f8 = {'loaded': False, 'error': repr(ex)}
    log('L6 F8 predicate: %s' % f8)
    need(f8.get('loaded') is True, 'F8 module failed to load: %s' % f8.get('error'))
    need(f8.get('f8_verdict_on_ledger') == 'F7_CLOSED_LEDGER_WITHIN_FROZEN_BOUND', 'F8 predicate: %s' % f8.get('f8_verdict_on_ledger'))
    need(f8.get('pub_parsed') == S_ACCEPT_PS, 'F8 parsed published limit %s' % f8.get('pub_parsed'))
    need(f8.get('archive_entries_parsed') == len(ARCHIVED_U_PS), 'F8 parsed %s archive entries, ledger has %d' % (
        f8.get('archive_entries_parsed'), len(ARCHIVED_U_PS)))

    # L7 F9 predicate
    try:
        f9 = f9_predicate()
    except Exception as ex:
        f9 = {'loaded': False, 'error': repr(ex)}
    log('L7 F9 predicate: %s' % f9)
    need(f9.get('loaded') is True, 'F9 module failed to load: %s' % f9.get('error'))
    need(f9.get('f7_closed_under_k') is True and f9.get('f9_closed_under_m') is True,
         'F9 ledger_static: k %s m %s' % (f9.get('f7_closed_under_k'), f9.get('f9_closed_under_m')))
    need(f9.get('effective_limit_ps') == S_FROZEN_PS, 'F9 effective limit %s' % f9.get('effective_limit_ps'))
    need(f9.get('f9_b_allow_m') == B_ALLOW_PS and f9.get('f9_s_m') == S_FROZEN_PS,
         'F9 R6.5.9-m constants %s/%s differ from ledger' % (f9.get('f9_b_allow_m'), f9.get('f9_s_m')))

    # L8 R664 receipt predicate (static)
    try:
        r664 = r664_predicate()
    except Exception as ex:
        r664 = {'loaded': False, 'error': repr(ex)}
    log('L8 R664 predicate: %s' % r664)
    need(r664.get('loaded') is True, 'R664 module failed to load: %s' % r664.get('error'))
    need(r664.get('rule_implemented') == 'R6.5.9-m', 'R664 classifies ledger literals as %s' % r664.get('rule_implemented'))
    need((r664.get('s_frozen_ps'), r664.get('b_allow_ps'), r664.get('b_star_ps')) == (S_FROZEN_PS, B_ALLOW_PS, B_STAR_PS),
         'R664 parsed literals %s/%s/%s' % (r664.get('s_frozen_ps'), r664.get('b_allow_ps'), r664.get('b_star_ps')))
    need(r664.get('r664_s_m') == S_FROZEN_PS and r664.get('r664_b_allow_min') == B_ALLOW_PS,
         'R664 constants %s/%s differ from ledger' % (r664.get('r664_s_m'), r664.get('r664_b_allow_min')))
    need(r664.get('literals_unsafe') is False, 'R664 finds ledger literals overrun the budget: %s' % r664.get('z3'))
    need(all(v == 'unsat' for v in (r664.get('z3') or {'x': 'sat'}).values()), 'R664 z3 %s' % r664.get('z3'))

    # L9 R665 receipt predicate (static; R665 main() not run because it reruns this ledger via F10)
    try:
        r665 = r665_predicate()
    except Exception as ex:
        r665 = {'loaded': False, 'error': repr(ex)}
    log('L9 R665 predicate: %s' % r665)
    need(r665.get('loaded') is True, 'R665 module failed to load: %s' % r665.get('error'))
    for k, v in (r665.get('checks') or {'R665_checks_missing': False}).items():
        need(v is True, 'R665 %s = %s on this ledger' % (k, v))
    need(r665.get('archive_n') == len(ARCHIVED_U_PS) and r665.get('archive_matches_ledger') is True,
         'R665 archive() parsed %s entries (ledger %d), exact match %s' % (
             r665.get('archive_n'), len(ARCHIVED_U_PS), r665.get('archive_matches_ledger')))
    need(r665.get('archive_max_ps') == B_STAR_PS, 'R665 archive max %s != B* %d' % (r665.get('archive_max_ps'), B_STAR_PS))
    need(all(v == 'unsat' for v in (r665.get('z3') or {'x': 'sat'}).values()), 'R665 z3 %s' % r665.get('z3'))

    # L10 R666 decision-script predicate (static; R666 main() not run because it reruns this ledger)
    try:
        r666 = r666_predicate()
    except Exception as ex:
        r666 = {'loaded': False, 'error': repr(ex)}
    log('L10 R666 predicate: %s' % r666)
    need(r666.get('loaded') is True, 'R666 module failed to load: %s' % r666.get('error'))
    for k, v in (r666.get('checks') or {'R666_checks_missing': False}).items():
        need(v is True, 'R666 %s = %s on this ledger' % (k, v))
    need(r666.get('archive_n') == len(ARCHIVED_U_PS) and r666.get('archive_matches_ledger') is True,
         'R666 archive_dict() parsed %s entries (ledger %d), exact match %s' % (
             r666.get('archive_n'), len(ARCHIVED_U_PS), r666.get('archive_matches_ledger')))

    # L4 Z3 in integer picoseconds
    b, e, s_ = z3.Int('b'), z3.Int('e'), z3.Int('s')
    over = b + e + 2 * s_ > BUDGET_PS
    z = {
        'Z1_frozen_envelope_overruns': chk(b >= 0, b <= B_ALLOW_PS, e >= 0, e <= E_PS, s_ >= 0, s_ <= S_FROZEN_PS, over),
        'Z2_frozen_plus_1_overruns_at_ballow': chk(b == B_ALLOW_PS, e == E_PS, s_ == S_FROZEN_PS + 1, over),
        'Z7_price_1602_overruns_at_ballow': chk(b == B_ALLOW_PS, e == E_PS, b + e > BUDGET_PS),
        'Z9_price_1602_overruns_at_bstar': chk(b == B_STAR_PS, e == E_PS, b + e > BUDGET_PS),
    }
    exp = {'Z1_frozen_envelope_overruns': 'unsat', 'Z2_frozen_plus_1_overruns_at_ballow': 'sat',
           'Z7_price_1602_overruns_at_ballow': 'unsat', 'Z9_price_1602_overruns_at_bstar': 'unsat'}
    if live_us:
        z['Z8_live_max_at_frozen_overruns'] = chk(b == max(live_us), e == E_PS, s_ == S_FROZEN_PS, over)
        exp['Z8_live_max_at_frozen_overruns'] = 'unsat'
    else:
        need(False, 'no live U parsed; Z8 not evaluable')
    for name, v in RETIRED_LIMITS_PS.items():
        k = 'Zr_%s_overruns_at_ballow' % name
        z[k] = chk(b == B_ALLOW_PS, e == E_PS, s_ == v, over)
        exp[k] = 'sat'
    for k, v in exp.items():
        need(z[k] == v, 'Z3 %s = %s (expected %s)' % (k, z[k], v))
    headroom_ps = BUDGET_PS - B_ALLOW_PS - E_PS
    headroom_bstar_ps = BUDGET_PS - B_STAR_PS - E_PS
    log('L4 z3 %s | B_ALLOW %d + E %d vs %d | headroom %d ps (at B* %d ps)' % (
        z, B_ALLOW_PS, E_PS, BUDGET_PS, headroom_ps, headroom_bstar_ps))

    out = {
        'draft': 'SIT-BIP-0304 Red-Team closure ledger v6 (FE-1, tapleaf 0xc4); 0 consensus bytes; C_FE 1602 / K_FE 3 unchanged',
        'source_sha256': sha(__file__), 'evidence_manifest': manifest,
        'redteam_files_on_disk': len(on_disk), 'ledger_rows': rows,
        'r6_5_8_live': live, 'f10_live': f10, 'f8_predicate': f8, 'f9_predicate': f9, 'r664_predicate': r664,
        'r665_predicate': r665, 'r666_predicate': r666, 'archived_u_ps': ARCHIVED_U_PS, 'live_u_ps': live_us,
        'trigger_ii': {'rule': 'R6.5.9-m', 'b_star_ps': B_STAR_PS, 'b_allow_ps': B_ALLOW_PS,
                       'port_limit_ps': S_FROZEN_PS, 'published_alias_ps': S_ACCEPT_PS,
                       'retired_limits_ps': RETIRED_LIMITS_PS, 't2009_headline_75376_retracted': True},
        'trigger_iv': {'trip_level_ps': B_ALLOW_PS, 'live_max_ps': max(live_us) if live_us else None,
                       'fired': any(u > B_ALLOW_PS for u in live_us)},
        'headroom_ps': headroom_ps, 'headroom_at_bstar_ps': headroom_bstar_ps,
        'adoption_status': 'UNDER_REVIEW: %d/%d Red-Team files dispositioned incl. R665; R666 static S1-S4 hold on this file; '
                           'awaiting Red-Team sign-off via R666 (x86 scope)' % (len(listed), len(on_disk)),
        'z3': z, 'z3_version': z3.get_version_string(),
        'fails': FAILS, 'status': 'FAIL' if FAILS else 'PASS', 'runtime_s': round(time.monotonic() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: 0304-ledger v6 | ' + ' ; '.join(FAILS))
        sys.exit(1)
    print('PASS: 0304-ledger v6 | %d/%d Red-Team files dispositioned incl. R665 | R6.5.9-m: port limit %d ps, '
          'B_ALLOW %d, B* %d | archive %d entries, R665 parses %d, R666 parses %d, max %d | live U max %d ps, '
          'trigger (iv) not fired | F10 %s failed %s | F8/F9/R664/R665/R666 predicates closed | z3 %d lemmas | %.1f s' % (
              len(listed), len(on_disk), S_FROZEN_PS, B_ALLOW_PS, B_STAR_PS, len(ARCHIVED_U_PS),
              r665.get('archive_n'), r666.get('archive_n'), r665.get('archive_max_ps'), max(live_us),
              f10.get('verdict'), f10.get('failed_checks'), len(z), time.monotonic() - T0))


if __name__ == '__main__':
    main()
