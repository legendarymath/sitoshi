#!/usr/bin/env python3
'''SIT-BIP-0102 R5.7-g4o (v0.5 display): the logged lower-bound vsize counts only the device's own signatures.

Red-Team Turn 650: R5.7-g4 let d count co-signer signatures the device verified as non-DEFAULT, and let a txid
readback raise d later. A txid commits to no witness byte (Turn 652: identical txid, different wtxid), so a
co-signer can re-sign its inputs with DEFAULT and Core 28 may hold a copy 3 vB smaller than the one logged. In the
Turn 577 shape (Alice 3 inputs, Bob 10, W_est 3,204 WU) Alice logs 804 vB, Core holds 801 vB, and the display
shows 321,205 sat where Core needs 322,001.

R5.7-g4o removes both co-signer credits. This gate checks:
  O1  W_est = 3,204 WU reproduces Turn 577's four sizes (reused from the frozen g4 gate).
  O2  Turn 650 boundary: g4-as-written N = 321,205 < Core 322,001 <= g4o N.
  O3  Every view (role x own prior mode x co-signer mode verified x co-signer mode held x 4 replacement pairs):
      g4o v_lo <= held prior vsize; held sizes match Turn 577.
  O4  Z3 over all prior fees F and descendant fees D up to 21e6 BTC under 3 (incremental, floor) policies:
      g4o never quotes below Core (unsat on every view); the g4-as-written mutant does somewhere (sat).
  O5  The frozen g4 gate's 30,000-history grid (its logs are own-only, i.e. g4o) stays at 0 below Core.
  O6  Cost: g4o overquote against Core at 1..1,000 sat/vB, and the extra cost versus g4 with an honest co-signer.
Scope: arithmetic and Z3 over the R5.7 draft need_bound. No bitcoind; Core 28 behaviour is from Turns 600/620/650.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
SELF = Path(__file__).resolve()
G4_PATH = HERE / 'sit_bip_0102_r57_g4_display_freeze.py'
R57_PATH = HERE / 'sit_bip_0102_r57_release_log_screen.py'
VERIFY = 'python3 specs/drafts/sit_bip_0102_r57_g4o_own_signature_floor.py'
HT = ('DEFAULT', 'ALL')
ROLES = (('alice', 3, 10, 0), ('bob', 10, 3, 1))

RULE_TEXT = {
    'R5.7-g4o': ('Amends R5.7-g4 (display only). v_lo = ceil((W_est + d)/4), where d counts only Schnorr signatures '
                 'the device itself produced with a hash type other than DEFAULT. A co-signer input adds 0 to v_lo '
                 'whether or not its signature was verified, and 1 to V. The R5.7-g3 feerate term is unchanged: '
                 'ceil((floor(1000*fee/v_lo) + 1)*V/1000).'),
    'R5.7-g4-readback': ('Deleted. A txid commits to no witness byte, so a txid match cannot show which co-signer '
                         'witness Core holds; no readback may raise v_lo.'),
    'migration': ('g4 was never released. A log entry without the g4o size tag is treated as a missing log '
                  '(R5.7-g2 missing-log line: earlier copies unknown, no count).'),
    'unchanged': 'R5.7-h2 V, W, relay floor, R5.1 seal, R5.7-f, R5.7-i, consensus, R5 witness layout, R5.4 (v0.4).',
}


def fail(msg):
    print('FAIL SIT-BIP-0102 R5.7-g4o: ' + str(msg)[:4000])
    sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def main():
    t0 = time.time()
    for p in (G4_PATH, R57_PATH):
        if not p.exists():
            fail('missing %s' % p)
    g4 = load('sit_bip_0102_g4_for_g4o', G4_PATH)
    draft = g4.load('sit_bip_0102_r57_draft_for_g4o', R57_PATH)
    cdiv, U3 = g4.cdiv, g4.U3
    bad = []

    ws = g4.derive_w_est()
    if ws != [3204]:
        bad.append(['O1 W_est', ws])
    w = ws[0] if ws else 3204

    def vs(own_n, own_ht, co_n, co_ht):
        return cdiv(w + (own_n if own_ht == 'ALL' else 0) + (co_n if co_ht == 'ALL' else 0), 4)

    # O2: Turn 650 boundary (Alice DEFAULT, Bob verified ALL, Bob re-signs DEFAULT; replacement 805 vB)
    g4_log = vs(3, 'DEFAULT', 10, 'ALL')
    g4o_log = vs(3, 'DEFAULT', 10, 'DEFAULT')
    held = vs(3, 'DEFAULT', 10, 'DEFAULT')
    fee = 320400
    boundary = {
        'g4_logged_vb': g4_log, 'g4o_logged_vb': g4o_log, 'core_held_vb': held,
        'g4_n_sat': g4.device_need(draft, 805, 1000, 1000, [(U3, fee, g4_log, 0)]),
        'g4o_n_sat': g4.device_need(draft, 805, 1000, 1000, [(U3, fee, g4o_log, 0)]),
        'core_need_sat': g4.core_need(805, 1000, 1000, [(fee, held, 0)]),
    }
    if (g4_log, g4o_log, held) != (804, 801, 801):
        bad.append(['O2 sizes', boundary])
    if not (boundary['g4_n_sat'] < boundary['core_need_sat'] <= boundary['g4o_n_sat']):
        bad.append(['O2 boundary order', boundary])
    boundary['matches_redteam_t650'] = (boundary['g4_n_sat'], boundary['core_need_sat']) == (321205, 322001)

    # O3/O4: all views
    views = []
    for role, own_n, co_n, idx in ROLES:
        for own_p in HT:
            for co_ver in HT:
                for co_held in HT:
                    pair = [None, None]
                    pair[idx], pair[1 - idx] = own_p, co_held
                    h = vs(own_n, own_p, co_n, co_held)
                    if h != g4.T577_SIZES[tuple(pair)]:
                        bad.append(['O3 held size vs Turn 577', role, pair, h])
                    for own_r in HT:
                        for co_r in HT:
                            views.append({
                                'role': role, 'own_prior': own_p, 'co_verified': co_ver, 'co_held': co_held,
                                'own_rep': own_r, 'co_rep': co_r, 'held': h,
                                'g4o': vs(own_n, own_p, co_n, 'DEFAULT'),
                                'g4': vs(own_n, own_p, co_n, co_ver),
                                'V_q': vs(own_n, own_r, co_n, 'ALL'),
                                'V_real': vs(own_n, own_r, co_n, co_r)})
    for v in views:
        if not (v['g4o'] <= v['held'] and v['V_real'] <= v['V_q']):
            bad.append(['O3 size order', v])
    tally = {'g4o': {'sat': 0, 'unsat': 0, 'unknown': 0}, 'g4_as_written': {'sat': 0, 'unsat': 0, 'unknown': 0}}
    first_g4_gap = None
    for v in views:
        for r, m in g4.POLICIES:
            tally['g4o'][g4.z3_gap(v['g4o'], v['V_q'], v['held'], v['V_real'], r, m)] += 1
            res = g4.z3_gap(v['g4'], v['V_q'], v['held'], v['V_real'], r, m)
            tally['g4_as_written'][res] += 1
            if res == 'sat' and first_g4_gap is None:
                first_g4_gap = dict(v, policy=[r, m])
            if res == 'sat' and v['g4'] <= v['held']:
                bad.append(['O4 g4 gap without overstated log', v])
    total = len(views) * len(g4.POLICIES)
    if tally['g4o']['unsat'] != total:
        bad.append(['O4 g4o can quote below Core', tally['g4o']])
    if tally['g4_as_written']['sat'] == 0 or tally['g4_as_written']['unknown']:
        bad.append(['O4 g4-as-written mutant not detected', tally['g4_as_written']])

    # O5: frozen grid (own-only logs)
    grid = g4.history_grid(draft)
    if grid['threshold_mismatch'] or grid['below_core']['g4']:
        bad.append(['O5 grid', grid])

    # O6: cost
    cost = {'points': 0, 'below_core': 0, 'max_overquote_sat': 0, 'max_case': None,
            'max_at_400_sat_per_vb': 0, 'max_extra_vs_honest_g4_sat': 0}
    seen = set()
    for v in views:
        key = (v['role'], v['own_prior'], v['co_held'], v['own_rep'], v['co_rep'])
        if key in seen:
            continue
        seen.add(key)
        for rate in range(1, 1001):
            for k in (0, v['held'] // 2, v['held'] - 1):
                f = rate * v['held'] + k
                d = g4.device_need(draft, v['V_q'], 1000, 1000, [(U3, f, v['g4o'], 0)])
                honest = g4.device_need(draft, v['V_q'], 1000, 1000, [(U3, f, v['held'], 0)])
                n = g4.core_need(v['V_real'], 1000, 1000, [(f, v['held'], 0)])
                cost['points'] += 1
                if d < n:
                    cost['below_core'] += 1
                    continue
                if d - n > cost['max_overquote_sat']:
                    cost['max_overquote_sat'] = d - n
                    cost['max_case'] = dict(v, prior_fee_sat=f, device_n_sat=d, core_need_sat=n)
                if rate == 400 and k == 0 and v['co_held'] == 'ALL':
                    cost['max_at_400_sat_per_vb'] = max(cost['max_at_400_sat_per_vb'], d - n)
                cost['max_extra_vs_honest_g4_sat'] = max(cost['max_extra_vs_honest_g4_sat'], d - honest)
    if cost['below_core']:
        bad.append(['O6 g4o below Core', cost['below_core']])

    out = {
        'schema': 'sitoshi/sit-bip-0102-r57-g4o/1',
        'revision': 'R5.7-g4o (v0.5 display candidate; supersedes R5.7-g4 co-signer and readback clauses; R5.4 stays v0.4)',
        'rule_text': RULE_TEXT,
        'w_est_wu': w,
        'o2_boundary_turn650': boundary,
        'o4_z3': {'views': len(views), 'policies': [list(p) for p in g4.POLICIES], 'tally': tally,
                  'first_g4_as_written_gap': first_g4_gap},
        'o5_grid': dict(grid, seed=g4.GRID_SEED),
        'o6_cost_1000_1000': cost,
        'blockers_closed': ['Red-Team Turn 650 co-signer re-sign underquote'],
        'reopen_condition': 'a signing history where g4o quotes below the fee Core 28 first admits, or a g4o v_lo above the held copy',
        'handoff_note': 'v0.5 handoff R2 pins the g4 gate; it must be re-pointed to this gate before release.',
        'sources': {'g4_freeze_sha256': sha(G4_PATH), 'r57_draft_sha256': sha(R57_PATH)},
        'scope': 'Arithmetic and Z3 over the R5.7 draft need_bound; no bitcoind. Core evidence: Turns 600, 620, 650, 652.',
        'verify_cmd': VERIFY,
        'source_sha256': sha(SELF),
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if bad:
        fail(bad)
    print('PASS SIT-BIP-0102 R5.7-g4o: boundary g4 %d / g4o %d / Core %d sat (T650 match %s); Z3 %d views x %d policies '
          'g4o unsat %d/%d, g4-as-written sat %d; grid %d histories below Core 0; max overquote %d sat, at 400 sat/vB '
          'with co-signer ALL %d sat, extra vs honest g4 %d sat; %.1fs'
          % (boundary['g4_n_sat'], boundary['g4o_n_sat'], boundary['core_need_sat'], boundary['matches_redteam_t650'],
             len(views), len(g4.POLICIES), tally['g4o']['unsat'], total, tally['g4_as_written']['sat'], grid['cases'],
             cost['max_overquote_sat'], cost['max_at_400_sat_per_vb'], cost['max_extra_vs_honest_g4_sat'],
             time.time() - t0))


if __name__ == '__main__':
    main()
