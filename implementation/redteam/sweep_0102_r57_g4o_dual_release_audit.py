#!/usr/bin/env python3
'''Red-Team audit of R5.7-g4o (Turn 654): a device that signs the same txid twice, DEFAULT then non-DEFAULT.

R5.7-g4o sets v_lo = ceil((W_est + d)/4), where d counts Schnorr signatures the device itself produced
with a hash type other than DEFAULT. The rule does not say what happens when the device has released
BOTH a DEFAULT and a non-DEFAULT signature for the same input over the same txid. The co-signer (or
coordinator) sets the PSBT sighash field, so it can request DEFAULT, then ALL, over one unsigned
transaction and broadcast the smaller copy. The g4o gate (Turn 654, O3) fixes one own mode per view,
so it never tests this history.

  D1  Arithmetic: Turn 577 shape, Alice released DEFAULT and ALL on all 3 inputs, Bob DEFAULT.
      g4o-as-written logs 802 vB, Core holds 801 vB; display 321,600 sat vs Core need 322,001.
  D2  Core 28 regtest: same txid, Core holds the 801 vB copy and refuses the 802 vB copy;
      testmempoolaccept refuses the g4o display and need-1, admits need and the g4o-m display.
  D3  Z3 over every release history (DEFAULT-only, or ALL with j = 0..n inputs also released as
      DEFAULT) x co-signer held mode x 4 replacements x 3 policies, both roles: g4o-as-written sat
      somewhere; g4o-m (per-input minimum over released modes) unsat everywhere, and identical to g4o
      whenever no input was released twice.
Scope: fee display only. Funds are not at risk; R5.4 (v0.4) has no display line.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import tempfile
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
T656 = HERE / 'sweep_0102_r57_g4_cosigner_resign_audit.py'
G4O = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r57_g4o_own_signature_floor.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_g4o_dual_release_audit.py'
FIX = ('R5.7-g4o-m (amends R5.7-g4o): an own input adds 1 to d only if every signature the device has '
       'released for that input over this txid used a hash type other than DEFAULT. The device appends '
       'each release (input, hash type) to the R5.7 log before export; an input with any DEFAULT release, '
       'or with a missing or rolled-back log entry, adds 0. Co-signer inputs still add 0 to v_lo and 1 to V.')


def fail(msg):
    print('FAIL Red-Team R5.7-g4o dual-release audit: ' + str(msg)[:3000])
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


def z3_histories(rt, fz):
    W = rt.W577
    cd = rt.cdiv
    tally = {'g4o_as_written': {'sat': 0, 'unsat': 0, 'unknown': 0},
             'g4o_m': {'sat': 0, 'unsat': 0, 'unknown': 0}}
    gaps = []
    checks = 0
    single_release_equal = 0
    for role, own_n, other_n, idx in rt.ROLES:
        hists = [('DEFAULT_only', 0, 0)] + [('ALL_dual_%d' % j, own_n, j) for j in range(own_n + 1)]
        for label, produced, dual in hists:
            g4o_log = cd(W + produced, 4)
            credit = produced - dual
            g4om_log = cd(W + credit, 4)
            if dual == 0:
                require(g4om_log == g4o_log, ['g4o-m differs on single release', role, label])
                single_release_equal += 1
            for co_mode in ('DEFAULT', 'ALL'):
                co_real = other_n if co_mode == 'ALL' else 0
                held = cd(W + credit + co_real, 4)
                require(g4om_log <= held, ['g4o-m log above held', role, label, co_mode])
                for rep in fz.PAIRS:
                    own_rep = own_n if rep[idx] == 'ALL' else 0
                    co_rep = other_n if rep[1 - idx] == 'ALL' else 0
                    Vq = cd(W + own_rep + other_n, 4)
                    Vr = cd(W + own_rep + co_rep, 4)
                    require(Vr == fz.T577_SIZES[rep], ['replacement size vs Turn 577', rep, Vr])
                    for r, m in fz.POLICIES:
                        checks += 1
                        a = fz.z3_gap(g4o_log, Vq, held, Vr, r, m)
                        b = fz.z3_gap(g4om_log, Vq, held, Vr, r, m)
                        tally['g4o_as_written'][a] += 1
                        tally['g4o_m'][b] += 1
                        if a == 'sat' and len(gaps) < 4:
                            gaps.append({'role': role, 'history': label, 'co_held': co_mode,
                                         'replacement': list(rep), 'policy': [r, m],
                                         'g4o_logged_vb': g4o_log, 'core_held_vb': held})
    return checks, tally, gaps, single_release_equal


def regtest(rt, fz, node):
    rpc = node.call
    cd = rt.cdiv
    A_N, B_N, COIN = rt.ALICE_N, rt.BOB_N, rt.COIN
    for w in ('miner', 'alice', 'bob'):
        rpc('createwallet', w)
    pay_to = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, pay_to)
    dests = {}
    for w, n in (('alice', A_N), ('bob', B_N)):
        for _ in range(n):
            dests[rpc('getnewaddress', '', 'bech32m', wallet=w)] = 1
    rpc('sendmany', '', dests, wallet='miner')
    rpc('generatetoaddress', 1, pay_to)
    utxos = []
    for w, n in (('alice', A_N), ('bob', B_N)):
        us = sorted(rpc('listunspent', 1, 9999999, wallet=w), key=lambda u: (u['txid'], u['vout']))
        require(len(us) == n and all(int(round(u['amount'] * COIN)) == COIN for u in us), ['utxos', w, len(us)])
        utxos += us
    ins = [{'txid': u['txid'], 'vout': u['vout']} for u in utxos]
    prev = [{'txid': u['txid'], 'vout': u['vout'], 'scriptPubKey': u['scriptPubKey'], 'amount': u['amount']}
            for u in utxos]
    total = len(utxos) * COIN

    def unsigned(fee):
        out = total - fee
        return rpc('createrawtransaction', ins, [{pay_to: '%d.%08d' % (out // COIN, out % COIN)}])

    def sign(hexstr, mode, wallet):
        return rpc('signrawtransactionwithwallet', hexstr, prev, mode, wallet=wallet)

    def finish(signed):
        require(signed['complete'], ['incomplete', signed.get('errors')])
        d = rpc('decoderawtransaction', signed['hex'])
        return {'hex': signed['hex'], 'txid': d['txid'], 'wtxid': d['hash'], 'weight': d['weight'],
                'vsize': d['vsize']}

    def pair(fee):
        base = unsigned(fee)
        pd = sign(base, 'DEFAULT', 'alice')
        pa = sign(base, 'ALL', 'alice')
        require(not pd['complete'] and not pa['complete'], 'alice alone completed the spend')
        return finish(sign(pd['hex'], 'DEFAULT', 'bob')), finish(sign(pa['hex'], 'DEFAULT', 'bob'))

    probe, _ = pair(100000)
    prior = 400 * probe['vsize']
    a, c = pair(prior)
    W = a['weight']
    require(a['vsize'] == probe['vsize'], ['size moved with fee', a['vsize'], probe['vsize']])
    require(a['txid'] == c['txid'] and a['wtxid'] != c['wtxid'], ['txid/wtxid', a['txid'], c['txid']])
    require(c['weight'] - W == A_N, ['own witness delta', c['weight'] - W])
    require(a['vsize'] == cd(W, 4) and c['vsize'] == cd(W + A_N, 4) and c['vsize'] > a['vsize'],
            ['vsizes', a['vsize'], c['vsize'], W])
    pre = {k: rpc('testmempoolaccept', [x['hex']])[0] for k, x in (('A', a), ('C', c))}
    require(all(r.get('allowed') is True for r in pre.values()), ['pre-broadcast', pre])
    require(rpc('sendrawtransaction', a['hex']) == a['txid'], 'broadcast A')
    after_c = rpc('testmempoolaccept', [c['hex']])[0]
    require(after_c.get('allowed') is not True, ['C admitted while A held', after_c])
    held = rpc('getrawtransaction', a['txid'], True)
    entry = rpc('getmempoolentry', a['txid'])
    require(held['hash'] == a['wtxid'] and entry['vsize'] == a['vsize'], ['held copy', held['hash'], entry['vsize']])

    def replacement(fee):
        p = sign(unsigned(fee), 'ALL', 'alice')
        return finish(sign(p['hex'], 'ALL', 'bob'))

    Vr = replacement(prior + 5000)['vsize']
    require(Vr == cd(W + A_N + B_N, 4), ['replacement vsize', Vr])
    need = fz.core_need(Vr, 1000, 1000, [(prior, a['vsize'], 0)])
    v_g4o = cd(W + A_N, 4)
    v_g4om = cd(W, 4)
    show_g4o = rt.device_need(Vr, prior, v_g4o)
    show_g4om = rt.device_need(Vr, prior, v_g4om)

    def verdict(fee):
        t = replacement(fee)
        require(t['vsize'] == Vr, ['replacement size drift', t['vsize']])
        r = rpc('testmempoolaccept', [t['hex']])[0]
        return {'fee_sat': fee, 'allowed': r.get('allowed') is True, 'reason': r.get('reject-reason', '')}

    core = {'g4o_display': verdict(show_g4o), 'core_need_minus_1': verdict(need - 1),
            'core_need': verdict(need), 'g4o_m_display': verdict(show_g4om)}
    require(show_g4o < need and not core['g4o_display']['allowed'], ['g4o display not refused', core, need])
    require(not core['core_need_minus_1']['allowed'] and core['core_need']['allowed'], ['threshold', core])
    require(show_g4om >= need and core['g4o_m_display']['allowed'], ['g4o-m display refused', core])
    return {'core': rpc('getnetworkinfo')['subversion'], 'w_est_wu': W, 'prior_fee_sat': prior, 'txid': a['txid'],
            'copy_A_alice_default': {'vsize': a['vsize'], 'wtxid': a['wtxid']},
            'copy_C_alice_all': {'vsize': c['vsize'], 'wtxid': c['wtxid']},
            'core_holds': 'A', 'C_after_A_testmempoolaccept': after_c.get('reject-reason', ''),
            'g4o_logged_vb': v_g4o, 'g4o_m_logged_vb': v_g4om, 'replacement_vsize': Vr,
            'g4o_display_sat': show_g4o, 'core_need_sat': need, 'g4o_m_display_sat': show_g4om,
            'underquote_sat': need - show_g4o, 'testmempoolaccept': core}


def main():
    t0 = time.monotonic()
    for p in (T656, G4O):
        require(p.exists(), 'missing %s' % p)
    rt = load('rt656_for_dual_release', T656)
    fz = rt.load_freeze()
    g4o = load('g4o_for_dual_release', G4O)
    rule = g4o.RULE_TEXT['R5.7-g4o']
    names_history = any(w in rule.lower() for w in ('every signature', 'released', 'minimum', 'each release'))
    boundary = {'g4o_display_sat': rt.device_need(805, 320400, 802),
                'g4o_m_display_sat': rt.device_need(805, 320400, 801),
                'core_need_sat': fz.core_need(805, 1000, 1000, [(320400, 801, 0)])}
    require((boundary['g4o_display_sat'], boundary['g4o_m_display_sat'], boundary['core_need_sat'])
            == (321600, 322001, 322001), ['T577 dual-release boundary', boundary])
    require(fz.z3_gap(802, 805, 801, 805, 1000, 1000) == 'sat', 'boundary view not sat under g4o')
    require(fz.z3_gap(801, 805, 801, 805, 1000, 1000) == 'unsat', 'boundary view not unsat under g4o-m')
    checks, tally, gaps, eq = z3_histories(rt, fz)
    require(tally['g4o_m']['unsat'] == checks, ['g4o-m can quote below Core', tally['g4o_m']])
    require(tally['g4o_as_written']['sat'] >= 1 and tally['g4o_as_written']['unknown'] == 0,
            ['g4o dual-release gap not found', tally['g4o_as_written']])
    with tempfile.TemporaryDirectory(prefix='redteam-dual-') as d:
        node = rt.Node(d)
        try:
            node.ready()
            reg = regtest(rt, fz, node)
        finally:
            node.close()
    out = {'schema': 'sitoshi/redteam-r57-g4o-dual-release/1', 'boundary_turn577': boundary,
           'g4o_rule_text_names_release_history': names_history,
           'z3_histories': {'checks_per_rule': checks, 'tally': tally, 'first_g4o_gaps': gaps,
                            'single_release_histories_identical': eq},
           'regtest': reg, 'proposed_fix': FIX,
           'closure_criterion': ('Architect adds g4o-m text and extends the g4o gate O3 views with dual-release '
                                 'histories; this file stays green.'),
           'sources': {'t656_sha256': sha(T656), 'g4o_sha256': sha(G4O)},
           'verify_cmd': VERIFY, 'wall_seconds': round(time.monotonic() - t0, 1),
           'scope': 'Fee display only; R5.4 (v0.4), R8 and consensus unaffected.'}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team R5.7-g4o dual release: same txid %s..., Core holds %d vB, g4o logs %d vB; replacement %d vB: '
          'g4o display %d refused, Core need %d admitted (need-1 refused), g4o-m %d admitted; Z3 %d histories: '
          'g4o sat %d, g4o-m unsat %d/%d; single-release identical %d' % (
              reg['txid'][:12], reg['copy_A_alice_default']['vsize'], reg['g4o_logged_vb'], reg['replacement_vsize'],
              reg['g4o_display_sat'], reg['core_need_sat'], reg['g4o_m_display_sat'], checks,
              tally['g4o_as_written']['sat'], tally['g4o_m']['unsat'], checks, eq))


if __name__ == '__main__':
    main()
