#!/usr/bin/env python3
'''Red-Team audit of the Turn 662 fix R5.7-g4o-m: a host that deletes sealed release entries.

g4o-m credits an own input to v_lo only if every signature the device released for it over this txid
was non-DEFAULT. The device learns its release history from the R5.7 log, and R5.2-a states the log
threat model explicitly: entries are HMAC-sealed, and the host "can delete or roll back sealed entries
but cannot forge them". A host that deletes only the DEFAULT entry of a dual-released input makes
g4o-m credit that input, and Core can still hold the DEFAULT copy.

  E1  Explicit device model with real HMAC-SHA256 seals: for every release history over Alice's 3
      inputs, try every subset of sealed entries the host may present (512 presentations). Forgery
      control: mode-flipped / wrong-key / txid-relabelled entries never validate and never change the
      credit of any presentation; genuine entries replayed from another txid are never credited.
      Omission alone breaks g4o-m; g4o-s never credits.
  E2  Z3 (g4 freeze model) over every reachable (credit, Core-held own witness) pair for both roles,
      x co-signer held mode x 4 replacements x 3 policies: g4o-m-under-omission sat somewhere,
      g4o-s (d = 0) unsat everywhere.
  E3  Cost: g4o-s overquote vs g4o across 48,000 grid points, 1..1,000 sat/vB; g4o-s never below Core.
  E4  Core 28: re-run the Turn 662 regtest. The omission display equals Turn 662's g4o display
      (refused); the g4o-s display equals Turn 662's g4o-m display (admitted).
Scope: fee display only. Funds are not at risk; R5.4 (v0.4) and R8 are unaffected.
'''
import contextlib
import hashlib
import hmac
import importlib.util
import io
import itertools
import json
import sys
import tempfile
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
T656 = HERE / 'sweep_0102_r57_g4_cosigner_resign_audit.py'
T662 = HERE / 'sweep_0102_r57_g4o_dual_release_audit.py'
G4O = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r57_g4o_own_signature_floor.py'
R52 = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r52_device_label.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_g4om_entry_omission_audit.py'
FIX = ('R5.7-g4o-s (replaces the g4o d term; withdraws the Turn 662 g4o-m proposal): d = 0, so '
       'v_lo = ceil(W_est/4) for every quote. No signature, own or co-signer, is credited above 64 bytes, and the '
       'display reads no release history, so deleting or rolling back log entries cannot change it. Devices sign '
       'SIT-BIP-0102 inputs with DEFAULT unless the PSBT requests another type. A non-DEFAULT signature adds 1 to V '
       'and 0 to v_lo.')

SEED = bytes(range(32))
KEY = hashlib.sha256(b'sit-bip-0102-r57-g4o-m/log-seal/' + SEED).digest()
HOST_KEY = hashlib.sha256(b'sit-bip-0102-r57-g4o-m/host-guess/' + SEED).digest()
RELEASES = (('DEFAULT',), ('ALL',), ('DEFAULT', 'ALL'))
MODES = ('DEFAULT', 'ALL')


def fail(msg):
    print('FAIL Red-Team R5.7-g4o-m entry-omission audit: ' + str(msg)[:3000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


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


def _body(txid, idx, mode):
    return txid + b'|' + str(idx).encode() + b'|' + mode.encode()


def seal(txid, idx, mode, key=KEY):
    return {'txid': txid, 'input': idx, 'mode': mode,
            'mac': hmac.new(key, _body(txid, idx, mode), 'sha256').hexdigest()}


def valid(e):
    want = hmac.new(KEY, _body(e['txid'], e['input'], e['mode']), 'sha256').hexdigest()
    return hmac.compare_digest(e['mac'], want)


def credit_g4om(txid, n, presented):
    modes = {i: set() for i in range(n)}
    for e in presented:
        if valid(e) and e['txid'] == txid and e['input'] in modes:
            modes[e['input']].add(e['mode'])
    return sum(1 for i in range(n) if modes[i] and 'DEFAULT' not in modes[i])


def credit_g4os(txid, n, presented):
    return 0


def forgeries(txid, other_txid, n, log):
    '''Entries a host without KEY can fabricate (R5.2-a: it cannot forge sealed entries).'''
    out = []
    for e in log:  # (a) mode flipped, MAC copied from the genuine entry
        out.append(dict(e, mode='ALL' if e['mode'] == 'DEFAULT' else 'DEFAULT'))
    for i in range(n):  # (b) fresh entries sealed under a key the host controls
        for m in MODES:
            out.append(seal(txid, i, m, key=HOST_KEY))
    for e in log:  # (c) txid relabelled, MAC copied
        out.append(dict(e, txid=other_txid))
    return out


def explicit(n):
    txid = hashlib.sha256(b'sitoshi/turn577-shape').digest()
    other_txid = hashlib.sha256(b'sitoshi/turn577-shape/other-tx').digest()
    replay = [seal(other_txid, i, 'ALL') for i in range(n)]  # genuine seals over a different txid
    out = {'release_histories': 0, 'presentations': 0, 'g4om_unsafe': 0, 'g4os_unsafe': 0,
           'honest_full_log_unsafe': 0, 'forged_entries_tried': 0, 'forged_entries_valid': 0,
           'forged_credit_changed': 0, 'cross_txid_replay_credited': 0, 'worst': None}
    for rel in itertools.product(RELEASES, repeat=n):
        out['release_histories'] += 1
        log = [seal(txid, i, m) for i, ms in enumerate(rel) for m in ms]
        held_own = sum(1 for ms in rel if 'DEFAULT' not in ms)
        if credit_g4om(txid, n, log) > held_own:
            out['honest_full_log_unsafe'] += 1
        forged = forgeries(txid, other_txid, n, log)
        out['forged_entries_tried'] += len(forged)
        out['forged_entries_valid'] += sum(1 for e in forged if valid(e))
        for keep in itertools.product((0, 1), repeat=len(log)):
            pres = [e for e, k in zip(log, keep) if k]
            out['presentations'] += 1
            c = credit_g4om(txid, n, pres)
            if credit_g4om(txid, n, pres + forged) != c:
                out['forged_credit_changed'] += 1
            if credit_g4om(txid, n, pres + replay) != c:
                out['cross_txid_replay_credited'] += 1
            if c > held_own:
                out['g4om_unsafe'] += 1
                if out['worst'] is None or c - held_own > out['worst']['excess_credit']:
                    out['worst'] = {'released': [list(ms) for ms in rel],
                                    'presented': [[e['input'], e['mode']] for e in pres],
                                    'credit': c, 'core_held_own_extra': held_own,
                                    'excess_credit': c - held_own}
            if credit_g4os(txid, n, pres) > held_own:
                out['g4os_unsafe'] += 1
    return out


def z3_omission(rt, fz):
    W, cd = rt.W577, rt.cdiv
    tally = {'g4o_m_omission': {'sat': 0, 'unsat': 0, 'unknown': 0},
             'g4o_s': {'sat': 0, 'unsat': 0, 'unknown': 0}}
    cache = {}
    gaps = []
    views = 0

    def gap(*k):
        if k not in cache:
            cache[k] = fz.z3_gap(*k)
        return cache[k]

    for role, own_n, other_n, idx in rt.ROLES:
        pairs = sorted({(a + o, a + b) for a in range(own_n + 1) for b in range(own_n + 1 - a)
                        for o in range(own_n + 1 - a - b)})
        for credit, held_own in pairs:
            log_m = cd(W + credit, 4)
            log_s = cd(W, 4)
            for co_mode in ('DEFAULT', 'ALL'):
                co_real = other_n if co_mode == 'ALL' else 0
                held = cd(W + held_own + co_real, 4)
                require(log_s <= held, ['g4o-s log above held', role, credit, held_own, co_mode])
                for rep in fz.PAIRS:
                    own_rep = own_n if rep[idx] == 'ALL' else 0
                    co_rep = other_n if rep[1 - idx] == 'ALL' else 0
                    Vq = cd(W + own_rep + other_n, 4)
                    Vr = cd(W + own_rep + co_rep, 4)
                    require(Vr == fz.T577_SIZES[rep], ['replacement size vs Turn 577', rep, Vr])
                    for r, m in fz.POLICIES:
                        views += 1
                        a = gap(log_m, Vq, held, Vr, r, m)
                        b = gap(log_s, Vq, held, Vr, r, m)
                        tally['g4o_m_omission'][a] += 1
                        tally['g4o_s'][b] += 1
                        if a == 'sat' and len(gaps) < 3:
                            gaps.append({'role': role, 'credited': credit, 'core_held_own_extra': held_own,
                                         'co_held': co_mode, 'replacement': list(rep), 'policy': [r, m],
                                         'g4o_m_logged_vb': log_m, 'core_held_vb': held})
    return views, len(cache), tally, gaps


def cost(rt, fz, which):
    W, cd = rt.W577, rt.cdiv
    sizes = fz.T577_SIZES
    res = {'points': 0, 'below_core': 0, 'max_sat': 0, 'max_case': None, 'max_at_400_sat_per_vb': 0}
    for role, own_n, other_n, idx in rt.ROLES:
        for own_mode in ('DEFAULT', 'ALL'):
            own = own_n if own_mode == 'ALL' else 0
            held = cd(W + own + other_n, 4)
            log = cd(W + own, 4) if which == 'g4o' else cd(W, 4)
            for rep in fz.PAIRS:
                own_rep = own_n if rep[idx] == 'ALL' else 0
                Vq = cd(W + own_rep + other_n, 4)
                Vr = sizes[rep]
                for rate in range(1, 1001):
                    for k in (0, held // 2, held - 1):
                        fee = rate * held + k
                        d = rt.device_need(Vq, fee, log)
                        n = fz.core_need(Vr, 1000, 1000, [(fee, held, 0)])
                        res['points'] += 1
                        if d < n:
                            res['below_core'] += 1
                            continue
                        if d - n > res['max_sat']:
                            res['max_sat'] = d - n
                            res['max_case'] = {'role': role, 'own_mode': own_mode, 'replacement': list(rep),
                                               'prior_fee_sat': fee, 'device_sat': d, 'core_sat': n}
                        if rate == 400 and k == 0:
                            res['max_at_400_sat_per_vb'] = max(res['max_at_400_sat_per_vb'], d - n)
    return res


def main():
    t0 = time.monotonic()
    for p in (T656, T662, G4O, R52):
        require(p.exists(), 'missing %s' % p)
    r52_text = R52.read_text()
    require('cannot forge' in r52_text and 'delete or roll back' in r52_text,
            'R5.2 threat model text (host may delete but not forge sealed entries) not found')
    rt = load('rt656_for_omission', T656)
    fz = rt.load_freeze()
    dual = load('rt662_for_omission', T662)
    g4o = load('g4o_for_omission', G4O)
    rule = g4o.RULE_TEXT['R5.7-g4o']
    require('other than DEFAULT' in rule, 'g4o rule text changed; re-target audit')

    W = rt.W577
    boundary = {'g4o_m_after_omission_logged_vb': rt.cdiv(W + 3, 4), 'g4o_s_logged_vb': rt.cdiv(W, 4),
                'core_held_vb': rt.cdiv(W, 4),
                'g4o_m_after_omission_display_sat': rt.device_need(805, 320400, rt.cdiv(W + 3, 4)),
                'g4o_s_display_sat': rt.device_need(805, 320400, rt.cdiv(W, 4)),
                'core_need_sat': fz.core_need(805, 1000, 1000, [(320400, 801, 0)])}
    require((boundary['g4o_m_after_omission_logged_vb'], boundary['core_held_vb'],
             boundary['g4o_m_after_omission_display_sat'], boundary['g4o_s_display_sat'],
             boundary['core_need_sat']) == (802, 801, 321600, 322001, 322001), ['T577 omission boundary', boundary])

    ex = explicit(3)
    require(ex['presentations'] == 512 and ex['release_histories'] == 27, ['enumeration size', ex])
    require(ex['forged_entries_tried'] > 0 and ex['forged_entries_valid'] == 0,
            ['seal control: forged entries validate', ex])
    require(ex['forged_credit_changed'] == 0, ['seal control: forged entries changed g4o-m credit', ex])
    require(ex['cross_txid_replay_credited'] == 0, ['seal control: other-txid entries credited', ex])
    require(ex['honest_full_log_unsafe'] == 0, ['g4o-m unsafe even on full log', ex])
    require(ex['g4om_unsafe'] >= 1 and ex['worst']['excess_credit'] == 3, ['omission break not found', ex])
    require(ex['g4os_unsafe'] == 0, ['g4o-s unsafe', ex])

    views, z3_calls, tally, gaps = z3_omission(rt, fz)
    require(tally['g4o_s']['unsat'] == views, ['g4o-s can quote below Core', tally['g4o_s']])
    require(tally['g4o_m_omission']['sat'] >= 1 and tally['g4o_m_omission']['unknown'] == 0,
            ['omission gap not found by Z3', tally['g4o_m_omission']])

    c_g4o = cost(rt, fz, 'g4o')
    c_g4os = cost(rt, fz, 'g4o_s')
    require(c_g4o['below_core'] == 0 and c_g4os['below_core'] == 0, ['grid below Core', c_g4o, c_g4os])
    require(c_g4os['max_sat'] >= c_g4o['max_sat'], ['g4o-s cheaper than g4o?', c_g4o['max_sat'], c_g4os['max_sat']])

    with tempfile.TemporaryDirectory(prefix='redteam-omit-') as d:
        node = rt.Node(d)
        try:
            node.ready()
            reg = dual.regtest(rt, fz, node)
        finally:
            node.close()
    Wr = reg['w_est_wu']
    omit_display = rt.device_need(reg['replacement_vsize'], reg['prior_fee_sat'], rt.cdiv(Wr + rt.ALICE_N, 4))
    s_display = rt.device_need(reg['replacement_vsize'], reg['prior_fee_sat'], rt.cdiv(Wr, 4))
    tma = reg['testmempoolaccept']
    require(omit_display == reg['g4o_display_sat'] and not tma['g4o_display']['allowed'],
            ['omission display not refused by Core', omit_display, tma])
    require(s_display == reg['g4o_m_display_sat'] and tma['g4o_m_display']['allowed'] and s_display >= reg['core_need_sat'],
            ['g4o-s display not admitted by Core', s_display, tma])

    out = {'schema': 'sitoshi/redteam-r57-g4om-entry-omission/1',
           'threat_model_source': 'R5.2-a: host can delete or roll back sealed entries but cannot forge them',
           'boundary_turn577': boundary, 'explicit_sealed_log': ex,
           'z3': {'views': views, 'distinct_solver_calls': z3_calls, 'tally': tally, 'first_g4o_m_gaps': gaps},
           'cost_grid': {'g4o': c_g4o, 'g4o_s': c_g4os,
                         'g4o_s_extra_max_sat': c_g4os['max_sat'] - c_g4o['max_sat']},
           'core28_regtest': {'core': reg['core'], 'txid': reg['txid'], 'w_est_wu': Wr,
                              'core_held_vb': reg['copy_A_alice_default']['vsize'],
                              'omission_logged_vb': rt.cdiv(Wr + rt.ALICE_N, 4),
                              'omission_display_sat': omit_display, 'omission_display_allowed': tma['g4o_display']['allowed'],
                              'core_need_sat': reg['core_need_sat'],
                              'core_need_minus_1_allowed': tma['core_need_minus_1']['allowed'],
                              'g4o_s_display_sat': s_display, 'g4o_s_display_allowed': tma['g4o_m_display']['allowed']},
           'proposed_fix': FIX,
           'closure_criterion': ('Architect replaces the g4o d term with d = 0 (g4o-s) in the v0.5 freeze and its gate '
                                 'pins this file green; Red-Team then lifts the SIT-BIP-0102 v0.5 veto.'),
           'sources': {'t656_sha256': sha(T656), 't662_sha256': sha(T662), 'g4o_sha256': sha(G4O), 'r52_sha256': sha(R52)},
           'verify_cmd': VERIFY, 'wall_seconds': round(time.monotonic() - t0, 1),
           'scope': 'Fee display only; funds are not at risk; R5.4 (v0.4) and R8 are unaffected.'}
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team R5.7-g4o-m entry omission: %d/%d sealed-log presentations make g4o-m over-credit '
          '(worst +%d inputs) with 0/%d forged entries valid; Z3 g4o-m-omission sat %d, g4o-s unsat %d/%d; '
          'Core 28 refuses omission display %d sat (need %d) and admits g4o-s display %d sat; '
          'g4o-s max overquote vs g4o +%d sat.' % (
              ex['g4om_unsafe'], ex['presentations'], ex['worst']['excess_credit'], ex['forged_entries_tried'],
              tally['g4o_m_omission']['sat'], tally['g4o_s']['unsat'], views,
              omit_display, reg['core_need_sat'], s_display, c_g4os['max_sat'] - c_g4o['max_sat']))


if __name__ == '__main__':
    main()
