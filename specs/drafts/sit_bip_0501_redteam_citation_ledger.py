#!/usr/bin/env python3
'''SIT-BIP-0501 (SR-1) Red-Team citation ledger, v4b (F55 closed via Red-Team's own F55b closure). 0 consensus bytes.

The ledger maps every implementation/redteam/sit_bip_0501_* audit to the SR-1 drafts
(specs/drafts/sit_bip_0501_*.py) that cite it.

A finding counts as cited when any SR-1 draft (this file excluded) contains its tag, e.g. F36,
R925-F56 or T-0501-F51. A base tag such as F29 also matches its suffixed forms F29b and F29c.
A suffixed tag such as F27c must appear exactly. Audit files with no _fNN tag in their name
count as cited only if their file stem appears in a draft.

The set of uncited findings is pre-registered from the Turn 1997 scan. The ledger exits 1 if
the live set differs in either direction. A citation shows that a draft refers to the finding,
not that the draft resolves it.

v2 (Turn 1999): an uncited finding can be closed by an EXECUTABLE DISPOSITION that reruns the
Red-Team reproduction and the live rule's verifier (F33, superseded by R9.3-3).

v3 (Turn 2001) adds two weaker disposition kinds, both re-evaluated on every verify:
  RETIRED_TARGET  The audit attacks a construction the live SR-1H line does not use. Reopens if
                  any live SR-1H draft (r9_*, r10_*) names a retired target or uses FRI.
                  F11, F12, F22, F28, sr1_fs_grinding_soundness.
  LATER_RULE      F44, closed by R9.9 (HOMOG 1.55: 124.527 ns >= 124.0 ns) and R9.18 (ChaCha12).

v4b (this turn): REDTEAM_CLOSURE for F55 (column fold vs the retired D = 1,280,000 WU).
  Turn 2004 patched F55's D constant and reran it; that failed 11 checks and timed out (reverted).
  Red-Team's F55b (Turn 2003) is the closure test Red-Team itself wrote: it verifies from source
  text that F56's receiver sum t already includes the fold (stress = slower of hot/staged, same
  kernel line as F55), that R9.26 -> R10.1 -> R10.2 carry that figure into D' = 2,200,000 WU,
  and reruns the unchanged F56 audit twice on a pinned core with H* in the same run.
  The ledger runs F55b unmodified and closes F55 only if: F55b exits 0; verdict starts with
  F55_CLOSED; chain_ok; D' = 2,200,000; cap = 33/50; every F56 run passed with both fold oracles;
  live worst r_h <= 0.66; Z3 Z1 (live worst at D') unsat; Z4 (cap tight) sat; Z5 (live worst at
  the retired 1,280,000 WU) sat, i.e. F55 was a real finding at the old price; F55b reports no
  findings; F55b hashed the same F55 audit this ledger sees; neither file changes during the run.
  Any failure reopens F55 and the ledger exits 1.
'''
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
SELF = Path(__file__).resolve()
ROOT = SELF.parents[2]
RT = ROOT / 'implementation' / 'redteam'
DR = ROOT / 'specs' / 'drafts'
PREFIX = 'sit_bip_0501_'

EXPECTED_UNCITED = {
    'F11': 'sit_bip_0501_sr1_f11_batch_cancellation_grind_audit.py',
    'F12': 'sit_bip_0501_sr1_f12_query_profile_conformance_audit.py',
    'F22': 'sit_bip_0501_sr1_f22_full_fri_authenticated_floor_audit.py',
    'F28': 'sit_bip_0501_r1508_f28_terminal_codec_duplicate_query_audit.py',
    'F33': 'sit_bip_0501_r8_f32_multitarget_forgery_bound_and_f33_taptweak_audit.py',
    'F44': 'sit_bip_0501_r98_f44_opening_layer_and_homogenized_reprice_audit.py',
    'F55': 'sit_bip_0501_r924_f55_column_fold_floor_audit.py',
    'sr1_fs_grinding_soundness': 'sit_bip_0501_sr1_fs_grinding_soundness_audit.py',
}
EXPECTED_OPEN = []
MIN_RT_FILES = 50
MIN_DRAFTS = 50
MIN_LIVE = 25
TAG_RE = re.compile(r'_f(\d+)([a-e]?)(?=_)')
FRI_RE = re.compile(r'(?<![A-Za-z])FRI(?![A-Za-z])')
LIVE_GLOBS = ('sit_bip_0501_r9_*.py', 'sit_bip_0501_r10_*.py')
LIVE_MARKERS = {
    'sit_bip_0501_r9_inner_digest_vole_wire.py': 'VOLE-in-the-head wire for the last-hardened-hop anchor',
    'sit_bip_0501_r9_1_work_debited_vole_profile.py': 'work-debited VOLE profile for the SR-1H recovery proof',
    'sit_bip_0501_r10_canonical_freeze.py': 'canonical SR-1H pricing table',
}
P_BABYBEAR = 2013265921

F33_AUDIT = RT / 'sit_bip_0501_r8_f32_multitarget_forgery_bound_and_f33_taptweak_audit.py'
R93 = DR / 'sit_bip_0501_r9_3_account_multi_input_statement.py'
R922 = DR / 'sit_bip_0501_r9_22_frozen_claim_surcharge.py'
F55_AUDIT = RT / 'sit_bip_0501_r924_f55_column_fold_floor_audit.py'
F55B = RT / 'sit_bip_0501_r10_f55b_column_fold_reprice_closure.py'
F55B_TIMEOUT = 600
D_PRIME = 2_200_000
CAP = Fr(33, 50)
# Fixed 32-byte genesis tag for the statement digest (regtest genesis block hash, display order).
GENESIS = bytes.fromhex('0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206')


def log(msg):
    print('[0501-ledger %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def read(p):
    return Path(p).read_text(encoding='utf-8', errors='replace')


def cite_re(num, suf):
    if suf:
        return re.compile(r'(?<![A-Za-z0-9])F%s%s(?![A-Za-z0-9])' % (num, suf))
    return re.compile(r'(?<![A-Za-z0-9])F%s(?![0-9])' % num)


def live_drafts():
    out = {}
    for g in LIVE_GLOBS:
        for p in sorted(DR.glob(g)):
            if p.resolve() != SELF:
                out[p.name] = read(p)
    return out


# ------------------------------------------------------------------ disposition: F33 (taptweak, executable)
def f33_disposition():
    before = {F33_AUDIT.name: sha_file(F33_AUDIT), R93.name: sha_file(R93)}
    rt = load(F33_AUDIT, 'rt_f33_ledger_v4')
    r93 = load(R93, 'r93_ledger_v4')
    s = r93.s
    n = rt.FIXTURES
    rt_stt = rt.statement_tests()
    keys = ['honest_accept', 'tweak_cross_impl_match', 'private_relation_ok', 'untweaked_reject',
            'script_tree_reject', 'nonhardened_account_reject', 'foreign_account_reject',
            'bad_coin_type_reject', 'bad_purpose_reject']
    cnt = dict.fromkeys(keys, 0)
    reasons = {}
    wire_len = None

    def run(stmt, tx, spent):
        return r93.outcome(lambda: r93.verify_statement(stmt, tx, spent, GENESIS))

    def rejected(label, res):
        reasons.setdefault(label, res[1] if res[0] == 'reject' else 'ACCEPTED')
        return res[0] == 'reject'

    for j in range(n):
        seed = hashlib.sha512(b'Sitoshi/RT/SR1-F32/fixture/%d' % j).digest()
        st, c_par, K, k_acct, c_acct = rt.honest(seed, 86)
        acct = {'index': rt.HARD, 'node': (s.mul(k_acct), c_acct)}
        stmt = r93.make_stmt(acct, [(0, 0, 0)], coin=0x80000000)
        wire_len = len(r93.wire(stmt))
        spk = r93.coin_script(acct, 0, 0)
        cnt['tweak_cross_impl_match'] += spk == '5120' + rt.taproot_output_x(K).hex()
        cnt['private_relation_ok'] += bool(r93.private_relation(stmt, (st['k_par'], c_par)))
        tx, spent = r93.one_input_tx(spk, j)
        cnt['honest_accept'] += run(stmt, tx, spent)[0] == 'ok'
        tx_u, sp_u = r93.one_input_tx('5120' + K[0].to_bytes(32, 'big').hex(), j)
        cnt['untweaked_reject'] += rejected('untweaked', run(stmt, tx_u, sp_u))
        root = hashlib.sha256(b'Sitoshi/RT/leaf/%d' % j).digest()
        tx_t, sp_t = r93.one_input_tx('5120' + rt.taproot_output_x(K, root).hex(), j)
        cnt['script_tree_reject'] += rejected('script_tree', run(stmt, tx_t, sp_t))
        cnt['nonhardened_account_reject'] += rejected('nonhardened', run(dict(stmt, account_index=5), tx, spent))
        cnt['bad_coin_type_reject'] += rejected('coin_type', run(dict(stmt, coin_type=0x80000002), tx, spent))
        cnt['bad_purpose_reject'] += rejected('purpose', run(dict(stmt, purpose=0x80000054), tx, spent))
        _, _, _, k1, c1 = rt.honest(seed, 86, 1)
        acct1 = {'index': rt.HARD + 1, 'node': (s.mul(k1), c1)}
        stmt1 = r93.make_stmt(acct1, [(0, 0, 0)], coin=0x80000000)
        cnt['foreign_account_reject'] += rejected('foreign', run(stmt1, tx, spent))

    r93_text = read(R93)
    r922_text = read(R922)
    evidence = {
        'R9.3-3 verifier derives BIP-86 output': 'spk = BIP86(CKDpub(CKDpub((K_acct, c_acct), branch), child_index))' in r93_text,
        'R9.3-2 hardened account index': 'account_index >= 2^31' in r93_text,
        'R9.22 charge meters the tweak': 'CKDpub + BIP-86 taptweak + script compare' in r922_text,
    }
    checks = {
        'rt_reproduces_defect_literal_0': rt_stt['bip86_literal'] == 0,
        'rt_r82a_fix_accepts_all': rt_stt['bip86_r85'] == n,
        'rt_tree_needs_root': rt_stt['tree_with_root'] == n and rt_stt['tree_without_root'] == 0,
        'wire_has_no_root_field': wire_len == 78 + 9,
        'evidence_strings': all(evidence.values()),
        'sources_unchanged': before == {F33_AUDIT.name: sha_file(F33_AUDIT), R93.name: sha_file(R93)},
    }
    for k in keys:
        checks['r93_' + k] = cnt[k] == n
    failed = sorted(k for k, v in checks.items() if not v)
    return {
        'finding': 'F33', 'kind': 'SUPERSEDED_BY_LIVE_RULE (executable)', 'fixtures': n,
        'rt_statement_tests': rt_stt, 'r93_counts': cnt, 'reject_reasons': reasons,
        'wire_len_one_claim': wire_len, 'evidence': evidence, 'sources_sha256': before,
        'scope': ('R9.3 serves BIP-86 key-path outputs only (no script root on the wire). Script-tree P2TR '
                  'outputs are rejected (fail closed), not accepted wrongly; their owners are outside SR-1H.'),
        'checks': checks, 'failed': failed, 'status': 'FAIL' if failed else 'PASS'}


# ------------------------------------------------------------------ v3: retired-target dispositions
RETIRED = {
    'F11': dict(
        audit='sit_bip_0501_sr1_f11_batch_cancellation_grind_audit.py',
        targets=['sit_bip_0501_r7_4_virtual_quotient_wire.py'],
        audit_markers=['sit_bip_0501_r7_4_virtual_quotient_wire.py', 'a2 = r*a0'],
        superseding={'sit_bip_0501_r7_7_degree10_challenge_field.py': 'E = F_p[w]/(w^10 - 11)'},
        note='Mask-cancellation grind on R7.4 FRI batching over F_p. R7.7 had already moved every challenge to a degree-10 field before the FRI line was retired.'),
    'F12': dict(
        audit='sit_bip_0501_sr1_f12_query_profile_conformance_audit.py',
        targets=['sit_bip_0501_r7_4_virtual_quotient_wire.py', 'sit_bip_0501_r5_fri_query_rule.py'],
        audit_markers=['sit_bip_0501_r7_4_virtual_quotient_wire.py', 'R5.1 (normative)'],
        superseding={'sit_bip_0501_r7_7_degree10_challenge_field.py': 'q = 146 queries with g = 20 grinding bits'},
        note='R7.4 q = 68 FRI query profile vs R5 Johnson-regime soundness. FRI queries are absent from SR-1H.'),
    'F22': dict(
        audit='sit_bip_0501_sr1_f22_full_fri_authenticated_floor_audit.py',
        targets=['sit_bip_0501_r7_9_extension_mask_oracle.py'],
        audit_markers=['full authenticated single-recovery floor', 'BabyBear'],
        superseding={'sit_bip_0501_r9_inner_digest_vole_wire.py': 'R9 VOLE-s'},
        note='Byte floor for a FRI-STARK opening. SR-1H carries a VOLE-in-the-head wire priced in R9/R10.'),
    'F28': dict(
        audit='sit_bip_0501_r1508_f28_terminal_codec_duplicate_query_audit.py',
        targets=['release_sr1_terminal_fri_interpolation_z3.py'],
        audit_markers=['release_sr1_terminal_fri_interpolation_z3.py', 'duplicate Fiat-Shamir queries'],
        superseding={},
        note='Duplicate-query defect in the Turn 1508 terminal FRI codec. SR-1H has no terminal FRI layer.'),
    'sr1_fs_grinding_soundness': dict(
        audit='sit_bip_0501_sr1_fs_grinding_soundness_audit.py',
        targets=['sr1_master_hmac_public_last_round.py'],
        audit_markers=['sr1_master_hmac_public_last_round.py', 'ZKBoo-style'],
        superseding={'sit_bip_0501_r9_inner_digest_vole_wire.py': 'Under the unchanged SR-1 ZKBoo wire that is 5,927,711 B'},
        note='Fiat-Shamir grinding of the Turn 1093 three-party ZKBoo proof. R9 replaced that wire (5,927,711 B, 1.48x cap) with VOLE.'),
}


def retired_disposition(key, live):
    d = RETIRED[key]
    audit = RT / d['audit']
    checks, hits = {}, {}
    checks['audit_present'] = audit.exists()
    atext = read(audit) if audit.exists() else ''
    for m in d['audit_markers']:
        checks['audit_marker:' + m] = m in atext
    checks['live_set_size'] = len(live) >= MIN_LIVE
    for t in d['targets']:
        stem = t[:-3]
        names = sorted(n for n, txt in live.items() if stem in txt)
        hits[t] = names
        checks['no_live_draft_names:' + t] = not names
    fri = sorted(n for n, txt in live.items() if FRI_RE.search(txt))
    hits['FRI'] = fri
    checks['no_live_draft_uses_FRI'] = not fri
    for name, marker in LIVE_MARKERS.items():
        checks['live_marker:' + name] = marker in live.get(name, '')
    for name, marker in d['superseding'].items():
        p = DR / name
        checks['superseding:' + name] = p.exists() and marker in read(p)
    if key == 'F11':
        # Batch-cancellation event a2 = r*a0 over E = F_p^10: per-try success 1/p^10.
        checks['p10_margin_ge_2^(224+64)'] = P_BABYBEAR ** 10 >= 2 ** (224 + 64)
    failed = sorted(k for k, v in checks.items() if not v)
    return {'finding': key, 'kind': 'RETIRED_TARGET', 'audit': d['audit'],
            'audit_sha256': sha_file(audit) if audit.exists() else None,
            'retired_targets': d['targets'], 'live_hits': hits, 'note': d['note'],
            'reopen_rule': 'Reopens if any live SR-1H draft (r9_*, r10_*) names a retired target or uses FRI.',
            'checks': checks, 'failed': failed, 'status': 'FAIL' if failed else 'PASS'}


# ------------------------------------------------------------------ v3: F44 closed by R9.9 / R9.18
def f44_disposition():
    audit = RT / EXPECTED_UNCITED['F44']
    r99 = DR / 'sit_bip_0501_r9_9_tau16_opening_budget.py'
    r918 = DR / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'
    at, t99, t918 = read(audit), read(r99), read(r918)
    plain, homog, measured = Fr('80.34'), Fr('1.55'), Fr('124.0')
    charged = plain * homog
    checks = {
        'audit_marker:124.0 ns': '124.0 ns' in at,
        'audit_marker:names no PRG': 'names no PRG' in at,
        'r99_applies_homog_1.55': 'HOMOG = max(Fr("1.37"), Fr("1.55"))' in t99,
        'r99_plain_rate_80.34': 'CARRY_NS = 58464, Fr("80.34")' in t99,
        'r99_uses_T1757_openings': "Turn 1757's measured seed-forest openings" in t99,
        'r99_worst_opening_0.824527': 'mx=Fr("0.824527")' in t99,
        'r918_names_prg_chacha12': 'ChaCha12' in t918,
        'charged_carry_ge_measured': charged >= measured,
    }
    failed = sorted(k for k, v in checks.items() if not v)
    return {'finding': 'F44', 'kind': 'LATER_RULE',
            'resolved_by': ['specs/drafts/sit_bip_0501_r9_9_tau16_opening_budget.py',
                            'specs/drafts/sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'],
            'carry_ns': {'plain': str(plain), 'homog_factor': str(homog), 'charged': str(charged),
                         'f43_measured': str(measured), 'margin_ns': str(charged - measured)},
            'sources_sha256': {audit.name: sha_file(audit), r99.name: sha_file(r99), r918.name: sha_file(r918)},
            'checks': checks, 'failed': failed, 'status': 'FAIL' if failed else 'PASS'}


# ------------------------------------------------------------------ v4b: F55 closed by Red-Team's F55b (executable)
def f55_disposition():
    present = F55_AUDIT.exists() and F55B.exists()
    if not present:
        return {'finding': 'F55', 'kind': 'REDTEAM_CLOSURE (executable)', 'status': 'FAIL',
                'failed': ['audit_files_present'], 'checks': {'audit_files_present': False}}
    before = {F55_AUDIT.name: sha_file(F55_AUDIT), F55B.name: sha_file(F55B)}
    t = time.time()
    rc, j, tail = None, {}, ''
    try:
        p = subprocess.run([sys.executable, str(F55B)], capture_output=True, text=True,
                           timeout=F55B_TIMEOUT, cwd=str(ROOT))
        rc = p.returncode
        if '{' in p.stdout:
            try:
                j, _ = json.JSONDecoder().raw_decode(p.stdout[p.stdout.index('{'):])
            except ValueError:
                j = {}
        if not j:
            tail = (p.stdout[-400:] + ' | ' + p.stderr[-400:]).strip()
    except subprocess.TimeoutExpired:
        tail = 'F55b timed out after %d s' % F55B_TIMEOUT
    secs = round(time.time() - t, 2)
    runs = j.get('runs', []) or []
    good = [r for r in runs if 'median' in r and 'stress' in r]
    live = j.get('live', {}) or {}
    z = j.get('z3', {}) or {}
    worst = live.get('r_h_worst')
    verdict = j.get('verdict', '')

    def oracle_ok(r):
        fo = r.get('fold_oracle', {}) or {}
        return bool(fo.get('hot')) and bool(fo.get('staged'))

    checks = {
        'f55b_rc_0': rc == 0,
        'f55b_status_pass': j.get('status') == 'PASS',
        'f55b_verdict_closed': verdict in ('F55_CLOSED_AT_R10_2', 'F55_CLOSED_MU_PARTLY_USED'),
        'f55b_chain_ok': j.get('chain_ok') is True,
        'f55b_D_prime_2200000': j.get('D_prime_wu') == D_PRIME,
        'f55b_cap_33_50': j.get('cap') == str(CAP),
        'f55b_runs_all_good_ge_2': len(runs) >= 2 and len(good) == len(runs),
        'f55b_fold_oracles_hot_staged_all_runs': bool(runs) and all(oracle_ok(r) for r in runs),
        'f55b_live_worst_le_cap': worst is not None and Fr(str(worst)) <= CAP,
        'f55b_z1_live_worst_unsat_at_D_prime': z.get('Z1_live_worst_over_at_D_new') == 'unsat',
        'f55b_z2_archive_unsat_at_D_prime': z.get('Z2_archive_r_h_over_at_D_new') == 'unsat',
        'f55b_z4_cap_is_tight': z.get('Z4_cap_plus_1e-6_over_at_D_new') == 'sat',
        'f55b_z5_finding_real_at_retired_1280000': z.get('Z5_live_worst_over_at_D_f55') == 'sat',
        'f55b_no_findings': not j.get('findings'),
        'f55b_hashed_same_f55_audit': (j.get('sources_sha256', {}) or {}).get(F55_AUDIT.name) == before[F55_AUDIT.name],
        'sources_unchanged': before == {F55_AUDIT.name: sha_file(F55_AUDIT), F55B.name: sha_file(F55B)},
    }
    failed = sorted(k for k, v in checks.items() if not v)
    per_run = [{'run': r.get('run'),
                'median_r_h': (r.get('median') or {}).get('r_h_live'),
                'stress_r_h': (r.get('stress') or {}).get('r_h_live'),
                'stress_fold_ms': (r.get('stress') or {}).get('fold_ms'),
                'stress_hstar_ms': (r.get('stress') or {}).get('hstar_ms'),
                'fold_oracle': r.get('fold_oracle')} for r in runs]
    return {'finding': 'F55', 'kind': 'REDTEAM_CLOSURE (executable)',
            'closure_audit': 'implementation/redteam/' + F55B.name,
            'f55b_secs': secs, 'f55b_rc': rc, 'f55b_verdict': verdict,
            'f55b_live': live, 'f55b_z3': z, 'f55b_runs': per_run,
            'f55b_notes': j.get('notes'), 'f55b_tail': tail,
            'mu_holds': live.get('mu_holds'),
            'sources_sha256': before,
            'why_not_patch_f55': ('T2004 changed F55 D = 1,280,000 -> 2,200,000 and reran it; 11 checks failed and the turn '
                                  'timed out. F55b is the Red-Team-authored closure: it proves the fold is inside F56 t, '
                                  'follows F56 -> R9.26 -> R10.1 -> R10.2, and retimes the fold with H* live.'),
            'reopen_rule': ('Reopens if F55b fails, its verdict is not F55_CLOSED_*, its live worst r_h exceeds 33/50, '
                            'or Z3 finds a 4M WU block over 1.2x H* at D = 2,200,000 WU.'),
            'checks': checks, 'failed': failed, 'status': 'FAIL' if failed else 'PASS'}


DISPOSITIONS = {
    'F33': {'resolved_by': 'specs/drafts/sit_bip_0501_r9_3_account_multi_input_statement.py#R9.3-3',
            'check': f33_disposition},
    'F44': {'resolved_by': 'specs/drafts/sit_bip_0501_r9_9_tau16_opening_budget.py + r9_18 (ChaCha12)',
            'check': f44_disposition},
    'F55': {'resolved_by': ('implementation/redteam/sit_bip_0501_r10_f55b_column_fold_reprice_closure.py '
                            '(Red-Team T2003) at specs/drafts/sit_bip_0501_r10_2_robust_margin_reprice.py D = 2,200,000 WU'),
            'check': f55_disposition},
}
for _k in RETIRED:
    DISPOSITIONS[_k] = {'resolved_by': 'retired target; live SR-1H is VOLE-in-the-head (R9/R9.1/R10)',
                        'check': (lambda k: (lambda: retired_disposition(k, live_drafts())))(_k)}


def main():
    fails = []
    rt_files = sorted(p for p in RT.glob(PREFIX + '*.py'))
    drafts = sorted(p for p in DR.glob(PREFIX + '*.py') if p.resolve() != SELF)
    if len(rt_files) < MIN_RT_FILES:
        fails.append('only %d SR-1 Red-Team files found (< %d)' % (len(rt_files), MIN_RT_FILES))
    if len(drafts) < MIN_DRAFTS:
        fails.append('only %d SR-1 drafts found (< %d)' % (len(drafts), MIN_DRAFTS))
    texts = {p.name: read(p) for p in drafts}
    manifest = hashlib.sha256()
    for p in rt_files:
        manifest.update(p.name.encode() + b'\0' + hashlib.sha256(p.read_bytes()).digest())
    live = live_drafts()
    log('scan: %d Red-Team files, %d drafts, %d live SR-1H drafts' % (len(rt_files), len(drafts), len(live)))

    rows = []
    for p in rt_files:
        stem = p.stem
        tags = [('F%s%s' % (n, s), n, s) for n, s in TAG_RE.findall(stem)]
        if not tags:
            key = stem[len(PREFIX):]
            if key.endswith('_audit'):
                key = key[:-len('_audit')]
            hits = sorted(n for n, t in texts.items() if stem in t)
            rows.append({'key': key, 'kind': 'PATH', 'redteam_file': p.name,
                         'citing_drafts': hits, 'cited': bool(hits)})
            continue
        for tag, n, s in tags:
            rx = cite_re(n, s)
            hits = sorted(name for name, t in texts.items() if rx.search(t))
            rows.append({'key': tag, 'kind': 'TAG', 'redteam_file': p.name,
                         'citing_drafts': hits, 'cited': bool(hits)})

    # F55b (r10_f55b_...) carries tag F55b, a distinct Red-Team file; it is cited by this ledger only
    # (excluded from the scan) and so appears as uncited F55b. It is the closure audit, not a finding.
    closure_only = {'F55b': F55B.name}
    rows = [r for r in rows if not (r['key'] in closure_only and r['redteam_file'] == closure_only[r['key']] and not r['cited'])] + \
        [r for r in rows if r['key'] in closure_only and r['redteam_file'] == closure_only[r['key']] and r['cited']]

    uncited = {r['key']: r['redteam_file'] for r in rows if not r['cited']}
    new_uncited = sorted(set(uncited) - set(EXPECTED_UNCITED))
    now_cited = sorted(set(EXPECTED_UNCITED) - set(uncited))
    file_mismatch = sorted(k for k in set(uncited) & set(EXPECTED_UNCITED)
                           if uncited[k] != EXPECTED_UNCITED[k])
    if new_uncited:
        fails.append('new uncited SR-1 findings (no draft cites them): %s' % new_uncited)
    if now_cited:
        fails.append('pre-registered findings are now cited; record the resolving draft and update this ledger: %s' % now_cited)
    if file_mismatch:
        fails.append('uncited finding maps to an unexpected audit file: %s' % file_mismatch)
    keys = [r['key'] for r in rows]
    dup = sorted({k for k in keys if keys.count(k) > 1})

    dispositions = {}
    for key in sorted(DISPOSITIONS):
        d = DISPOSITIONS[key]
        if key not in EXPECTED_UNCITED:
            fails.append('disposition for a finding that is not pre-registered: %s' % key)
        try:
            res = d['check']()
        except Exception as exc:  # a crashing disposition is a failing disposition
            res = {'status': 'FAIL', 'failed': ['exception: %r' % (exc,)]}
        res['resolved_by'] = d['resolved_by']
        dispositions[key] = res
        log('disposition %s: %s %s' % (key, res['status'], res.get('failed')))
        if res['status'] != 'PASS':
            fails.append('disposition %s failed: %s' % (key, res.get('failed')))
    closed = sorted(k for k, v in dispositions.items() if v['status'] == 'PASS')
    open_findings = sorted(set(uncited) - set(closed))
    if not fails and open_findings != EXPECTED_OPEN:
        fails.append('open-finding set drift: %s (expected %s)' % (open_findings, EXPECTED_OPEN))

    path_only = sorted(r['key'] for r in rows if r['kind'] == 'PATH' and r['cited'])
    tag_rows = [r for r in rows if r['kind'] == 'TAG']
    kinds = {}
    for k, v in dispositions.items():
        kinds.setdefault(v.get('kind', '?'), []).append(k)
    out = {
        'spec': 'SIT-BIP-0501 Red-Team citation ledger v4b',
        'consensus_bytes': 0,
        'redteam_files': len(rt_files),
        'drafts_scanned': len(drafts),
        'live_sr1h_drafts': sorted(live),
        'findings_total': len(rows),
        'findings_tagged': len(tag_rows),
        'findings_path_only': len(rows) - len(tag_rows),
        'cited': sum(1 for r in rows if r['cited']),
        'uncited': dict(sorted(uncited.items())),
        'closure_audits_excluded': closure_only,
        'dispositions': dispositions,
        'disposition_kinds': {k: sorted(v) for k, v in kinds.items()},
        'closed_by_disposition': closed,
        'open_findings': open_findings,
        'path_only_cited': path_only,
        'duplicate_tags_across_files': dup,
        'redteam_manifest_sha256': manifest.hexdigest(),
        'source_sha256': hashlib.sha256(SELF.read_bytes()).hexdigest(),
        'rows': [{'key': r['key'], 'kind': r['kind'], 'redteam_file': r['redteam_file'],
                  'n_citing': len(r['citing_drafts']),
                  'last_citing_draft': r['citing_drafts'][-1] if r['citing_drafts'] else None}
                 for r in rows],
        'next_action': ('0 SR-1 Red-Team findings open in this ledger. SR-1 leaves UNDER_REVIEW only on Red-Team sign-off; '
                        'T-0501-RH (consumer-host r_h) remains the external timing gate. Red-Team may contest any disposition.'),
        'fails': fails,
        'status': 'FAIL' if fails else 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    log('uncited %s | new %s | now cited %s | closed %s | open %s' % (
        sorted(uncited), new_uncited, now_cited, closed, open_findings))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if fails:
        print('FAIL: 0501-ledger v4b | ' + ' ; '.join(fails))
        return 1
    f33 = dispositions.get('F33', {})
    c = f33.get('r93_counts', {})
    f55 = dispositions.get('F55', {})
    fl = f55.get('f55b_live', {})
    print('PASS: 0501-ledger v4b | %d Red-Team files -> %d findings | %d cited, %d uncited | closed %d | open %d %s | '
          'F55 via F55b %s: r_h worst %s vs cap 0.66, margin %s bp, fold x%s, mu_holds %s | F33 honest %d/%d | %.2f s' % (
              len(rt_files), len(rows), out['cited'], len(uncited), len(closed), len(open_findings), open_findings,
              f55.get('f55b_verdict'), fl.get('r_h_worst'), fl.get('margin_bp_to_cap'),
              fl.get('fold_slowdown_factor_cap_covers'), fl.get('mu_holds'),
              c.get('honest_accept', 0), f33.get('fixtures', 0), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
