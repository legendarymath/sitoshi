"""Red-Team audit of the Turn 566 package-fee return guard for SIT-BIP-0102.

Turn 566 lets a signer approve a child that spends sweep change if the child
returns at least root_inputs - reviewed_recipients - package_cap. Its Z3 model
assumes the child's only input is that change outpoint. This audit adds a
second wallet input (and optionally a foreign output) and asks how much value
can leave the wallet beyond the owner's cap while the guard still passes.

Parts:
  1. Z3: the guard is sound with no extra input, leaks exactly the extra input's
     value otherwise, and a fixed guard (fee over all authenticated input
     amounts, every output to the reviewed return script) closes the leak while
     admitting every in-budget one-output package.
  2. Replays Turn 566's own solver checks unmodified (they must still pass).
  3. Bitcoin Core 28 regtest: rebuilds Turn 556's 13-input sweep and tests four
     children with testmempoolaccept at default maxfeerate and maxfeerate=0,
     plus Turn 563's ChildSigner.review.

The script fails only if the harness is unsound (Core disagrees with the
predicted fee or policy decision, or Turn 566's checks regress). The leak is
reported as a finding.
"""
import importlib.util
import json
import tempfile
from pathlib import Path

from z3 import And, Ints, Not, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
T563 = ROOT / 'implementation' / 'regtest' / 'sweep_change_child_owner_approval.py'
T566 = ROOT / 'implementation' / 'formal' / 'release_0102_change_child_package_fee_z3.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_child_extra_input_audit.py'

ROOT_INPUTS, RECIPIENTS, CHANGE, PARENT_FEE = 1_300_000, 1_000_000, 297_600, 2_400
CAP = 4_000
DEFAULT_MAXFEERATE_SAT_PER_KVB = 10_000_000  # Bitcoin Core default 0.10 BTC/kvB


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def guard_566(returned, cap):
    return returned >= ROOT_INPUTS - RECIPIENTS - cap


def guard_fixed(input_sats, outputs, return_script, cap, parent_fee=PARENT_FEE):
    if any(script != return_script for script, _ in outputs):
        return False, 'output not paying the reviewed return script'
    fee = sum(input_sats) - sum(v for _, v in outputs)
    if fee < 0:
        return False, 'negative fee'
    if parent_fee + fee > cap:
        return False, 'package fee exceeds owner cap'
    return True, None


def solve(name, expected, *constraints):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    check(result == expected, name + ': expected ' + str(expected) + ', got ' + str(result))
    return {'name': name, 'result': str(result)}


def prove():
    inputs, recipients, change, returned, cap, extra, foreign = Ints(
        'inputs recipients change returned cap extra foreign')
    parent_fee = inputs - recipients - change
    child_fee = change + extra - returned - foreign
    domain = And(recipients >= 0, change >= 0, returned >= 0, foreign >= 0,
                 extra >= 0, parent_fee >= 0, child_fee >= 0, cap >= 0)
    g566 = returned >= inputs - recipients - cap
    leaves = parent_fee + child_fee + foreign
    fixed = And(foreign == 0, returned >= change + extra - (cap - parent_fee))
    cases = [
        solve('566 guard sound in its own scope (no extra input, no foreign output)', unsat,
              domain, extra == 0, foreign == 0, g566, leaves > cap),
        solve('566 guard admits over-cap fee once the child adds one input', sat,
              domain, extra > 0, foreign == 0, g566, parent_fee + child_fee > cap),
        solve('566 guard admits a foreign payout funded by an extra input', sat,
              domain, extra > 0, foreign > 0, g566, leaves > cap),
        solve('loss beyond cap never exceeds the extra input value', unsat,
              domain, g566, leaves > cap + extra),
        solve('loss bound is tight (equals the extra input value)', sat,
              domain, g566, extra > 0, leaves == cap + extra),
        solve('fixed guard caps all value leaving the wallet', unsat,
              domain, fixed, leaves > cap),
        solve('fixed guard admits every in-budget one-output package', unsat,
              domain, foreign == 0, parent_fee + child_fee <= cap, Not(fixed)),
        solve('fixed guard equals 566 guard when there is no extra input', unsat,
              domain, extra == 0, foreign == 0, fixed != g566),
    ]
    spent, budget, cur, succ, e_k = Ints('spent budget cur succ e_k')
    inv = And(spent >= 0, budget >= 0, spent + budget == cap)
    fee_k = cur + e_k - succ
    step = And(e_k >= 0, succ >= 0, fee_k >= 0, fee_k <= budget)
    cases.append(solve('fixed guard budget is inductive over a change chain with extra inputs', unsat,
                       cap >= 0, inv, step,
                       Not(And(spent + fee_k >= 0, budget - fee_k >= 0,
                               (spent + fee_k) + (budget - fee_k) == cap))))
    acc_extra, total_fees = Ints('acc_extra total_fees')
    cases.append(solve('566 root floor over a chain admits fees above cap when extras accumulate', sat,
                       acc_extra > 0, cap >= 0, recipients >= 0,
                       total_fees == inputs - recipients + acc_extra - succ,
                       succ >= inputs - recipients - cap, succ >= 0, total_fees > cap))
    return cases


def replay_turn_566():
    m566 = load(T566, 'turn566_package_fee')
    own = m566.prove_change_rule()
    _, fixture = m566.replay_turn_556()
    return len(own) + len(fixture)


def exercise(core, m):
    rpc, sats, btc = core.rpc, m.sats, m.btc
    network = rpc('getnetworkinfo')['subversion']
    for name in ('miner', 'owner'):
        rpc('createwallet', name)

    def addr(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)

    def spk(wallet, a):
        return rpc('getaddressinfo', a, wallet=wallet)['scriptPubKey']

    miner = addr('miner')
    rpc('generatetoaddress', 101, miner)
    deposits = [addr('owner') for _ in range(13)]
    extra_small, extra_large = addr('owner'), addr('owner')
    amounts = {a: 100_000 for a in deposits}
    amounts[extra_small] = 100_000
    amounts[extra_large] = 2_000_000
    fid = rpc('sendmany', '', {a: btc(v) for a, v in amounts.items()}, wallet='miner')
    rpc('generatetoaddress', 1, miner)
    funding = rpc('decoderawtransaction', rpc('gettransaction', fid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o for o in funding['vout']}

    def prevout(a):
        out = by_spk[spk('owner', a)]
        check(sats(out['value']) == amounts[a], 'funding amount mismatch')
        return {'txid': fid, 'vout': out['n']}

    payee = addr('miner')
    change = rpc('getrawchangeaddress', 'bech32m', wallet='owner')
    back = rpc('getrawchangeaddress', 'bech32m', wallet='owner')
    raw = rpc('createrawtransaction', [prevout(a) for a in deposits],
              [{payee: btc(RECIPIENTS)}, {change: btc(CHANGE)}])
    signed = rpc('signrawtransactionwithwallet', raw, wallet='owner')
    check(signed['complete'], 'incomplete parent')
    parent = rpc('decoderawtransaction', signed['hex'])
    check(sats(parent['vout'][1]['value']) == CHANGE
          and parent['vout'][1]['scriptPubKey']['hex'] == spk('owner', change), 'parent change mismatch')
    check(rpc('sendrawtransaction', signed['hex']) == parent['txid'], 'parent broadcast mismatch')
    check(sats(rpc('getmempoolentry', parent['txid'])['fees']['base']) == PARENT_FEE, 'parent fee mismatch')
    receipt = m.ParentReceipt(parent['txid'], parent['hash'], PARENT_FEE, 1, CHANGE,
                              parent['vout'][1]['scriptPubKey']['hex'])
    return_script = spk('owner', back)
    signer = m.ChildSigner(core, receipt, return_script)
    seq = 4294967293
    change_in = {'txid': receipt.txid, 'vout': 1, 'sequence': seq}
    cases = [
        ('baseline Turn 556 child', [], [(back, 296_000)]),
        ('extra 100,000-sat input burned as fee', [extra_small], [(back, 296_000)]),
        ('extra 2,000,000-sat input burned as fee', [extra_large], [(back, 296_000)]),
        ('extra input pays 99,000 sat to a foreign address', [extra_small], [(back, 296_000), (payee, 99_000)]),
    ]
    rows = []
    for label, extras, outs in cases:
        vin = [change_in] + [dict(prevout(a), sequence=seq) for a in extras]
        raw = rpc('createrawtransaction', vin, [{a: btc(v)} for a, v in outs])
        signed = rpc('signrawtransactionwithwallet', raw, wallet='owner')
        check(signed['complete'], 'incomplete child: ' + label)
        tx = rpc('decoderawtransaction', signed['hex'])
        vsize = tx['vsize']
        input_sats = [CHANGE] + [amounts[a] for a in extras]
        out_pairs = [(o['scriptPubKey']['hex'], sats(o['value'])) for o in tx['vout']]
        returned = sum(v for s, v in out_pairs if s == return_script)
        foreign = sum(v for s, v in out_pairs if s != return_script)
        child_fee = sum(input_sats) - sum(v for _, v in out_pairs)
        extra_sat = sum(input_sats) - CHANGE
        g566 = guard_566(returned, CAP)
        fixed_ok, fixed_reason = guard_fixed(input_sats, out_pairs, return_script, CAP)
        try:
            signer.review(signed['hex'])
            t563 = 'screen produced'
        except m.Refusal as err:
            t563 = 'refused: ' + str(err)
        default = rpc('testmempoolaccept', [signed['hex']])[0]
        unlimited = rpc('testmempoolaccept', [signed['hex']], 0)[0]
        predicted_default = child_fee * 1000 <= DEFAULT_MAXFEERATE_SAT_PER_KVB * vsize
        check(bool(default.get('allowed')) == predicted_default,
              label + ': Core default-policy decision differs from maxfeerate prediction: ' + json.dumps(default, default=str))
        check(unlimited.get('allowed') is True, label + ': Core rejected with maxfeerate=0: ' + json.dumps(unlimited, default=str))
        check(sats(unlimited['fees']['base']) == child_fee, label + ': Core fee differs from computed fee')
        beyond_cap = max(0, PARENT_FEE + child_fee + foreign - CAP)
        check(g566 is True, label + ': fixture expected to clear the 566 guard')
        check(beyond_cap == extra_sat, label + ': loss expected to equal the extra input value')
        check(fixed_ok == (extra_sat == 0), label + ': fixed guard decision unexpected')
        check((t563 == 'screen produced') == (extra_sat == 0), label + ': Turn 563 shape check unexpected')
        rows.append({'case': label, 'inputs_sat': input_sats, 'returned_sat': returned,
                     'foreign_out_sat': foreign, 'child_fee_sat': child_fee, 'vsize': vsize,
                     'package_fee_sat': PARENT_FEE + child_fee,
                     'value_beyond_cap_sat': beyond_cap,
                     'turn566_guard_passes': g566, 'fixed_guard_passes': fixed_ok,
                     'fixed_guard_reason': fixed_reason, 'turn563_signer': t563,
                     'core_default_allowed': bool(default.get('allowed')),
                     'core_default_reason': default.get('reject-reason'),
                     'core_maxfeerate0_allowed': True})
    return network, receipt.txid, rows


def core_trials():
    m563 = load(T563, 'turn563_child_signer')
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt-child-extra-') as directory:
        core = m563.Core(directory)
        try:
            return exercise(core, m563)
        finally:
            core.close()


def main():
    z3_cases = prove()
    turn566_checks = replay_turn_566()
    network, parent_txid, rows = core_trials()
    leaks = [r for r in rows if r['turn566_guard_passes'] and r['value_beyond_cap_sat'] > 0]
    core_relays_leak = [r['case'] for r in leaks if r['core_default_allowed']]
    report = {
        'schema': 'sitoshi/redteam/sweep-0102-child-extra-input/1',
        'target': 'Turn 566 return guard (release_0102_change_child_package_fee_z3.py) and Turn 563 ChildSigner',
        'core': network, 'parent_txid': parent_txid,
        'root': {'inputs_sat': ROOT_INPUTS, 'recipients_sat': RECIPIENTS, 'change_sat': CHANGE,
                 'parent_fee_sat': PARENT_FEE, 'package_cap_sat': CAP,
                 'turn566_return_floor_sat': ROOT_INPUTS - RECIPIENTS - CAP},
        'turn566_own_checks_replayed': turn566_checks,
        'z3': z3_cases, 'children': rows,
        'verdict': ('LEAKS: Turn 566 guard passes ' + str(len(leaks)) + ' of ' + str(len(rows)) +
                    ' children that send an extra input past the owner cap; Core default policy accepts ' +
                    str(len(core_relays_leak)) + ' of them; Turn 563 shape check and the fixed guard refuse all'),
        'fix': ('Package-fee rule must compute fee from every BIP341-authenticated input amount and require every '
                'child output to pay the reviewed return script: parent_fee + (sum(inputs) - sum(outputs)) <= cap.'),
        'veto_status': {'v0_4': 'unaffected: R5.4 defines no child-package rule', 'v0_4_open_blockers': [],
                        'r55_package_rule_blockers': ['Return-only guard leaks the full value of any extra child input; adopt the all-input fixed guard or the Turn 563 one-input one-output shape as normative']},
        'scope': 'Standard Taproot regtest on Core 28; simulated signer; PQ script execution and physical display not measured.',
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 child extra-input audit: Z3 ' + str(len(z3_cases)) + ' checks, Turn 566 replay ' +
          str(turn566_checks) + ' checks, ' + str(len(rows)) + ' Core children; ' + report['verdict'])


if __name__ == '__main__':
    main()
