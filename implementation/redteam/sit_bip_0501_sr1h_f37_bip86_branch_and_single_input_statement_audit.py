#!/usr/bin/env python3
'''Red-Team SR1-F37 audit of the Turn 1713 SR-1H BIP-86 public payment statement.

The gate imports Turn 1713's own helpers (implementation/regtest/sr1h_bip86_funded_payment_binding.py)
and runs them on synthetic accounts without bitcoind. It checks:
  F37a  statement() takes the derived script from the caller, but always hashes branch 0.
        A branch-1 (change) coin therefore yields a digest labelled branch 0.
  F37b  A verifier that re-derives the script from the statement fields (branch 0, index i)
        never reproduces a change script, so change coins have no valid statement.
  F37c  Account index 0' is a hashed constant, so other hardened accounts cannot be stated.
  F37d  sighash() covers one input and one output and ignores any other inputs,
        so the digest cannot represent a multi-input sweep transaction.
  F37e  Per-block ceiling for single-input proofs at the best F36 projection
        (lower-bound verify time, so the true ceiling may be lower).
'''
import hashlib, inspect, json, sys, time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'regtest'))
import sr1h_bip86_funded_payment_binding as s  # noqa: E402

T0 = time.time()
ACCOUNTS = 16
BLOCK_CAP = 3998812
P_MS = Fraction('209.77')          # Turn 1712 honest stock block, SLH-DSA-128s, one core
FRONTIER_B = 30000                 # Turn 1703 wire target
FRONTIER_T = Fraction('4.168')     # Turn 1712 tau=13 projection at 24,000 witness bits (lower bound)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def account(seed):
    k = int.from_bytes(hashlib.sha256(b'f37-account' + bytes([seed])).digest(), 'big') % s.N
    chain = hashlib.sha256(b'f37-chain' + bytes([seed])).digest()
    return s.mul(k), chain


def fixture(script):
    prev = {'txid': '11' * 32, 'vout': 0, 'script': script, 'amount_sat': 50000}
    tx = {'txid': prev['txid'], 'vout': 0, 'sequence': 0xfffffffd, 'version': 2, 'locktime': 0,
          'pay_sat': 49000, 'pay_script': '0014' + '22' * 20}
    return prev, tx


def main():
    genesis = hashlib.sha256(b'f37-genesis').digest()
    mislabelled = rederived_ok = external_ok = 0
    for seed in range(ACCOUNTS):
        acct = account(seed)
        idx = seed
        ext_script, _ = s.output_for(s.child(acct, 0), idx)
        chg_script, _ = s.output_for(s.child(acct, 1), idx)
        require(ext_script != chg_script, 'branch collision')
        # Control: an external coin is stated and re-derives correctly.
        prev, tx = fixture(ext_script)
        s.statement(acct, idx, prev, tx, genesis, ext_script)
        external_ok += 1
        # F37a: a change coin with a caller-supplied script is accepted under a branch-0 label.
        prev, tx = fixture(chg_script)
        try:
            s.statement(acct, idx, prev, tx, genesis, chg_script)
            mislabelled += 1
        except ValueError:
            pass
        # F37b: re-deriving from the statement fields (branch 0, index idx).
        derived, _ = s.output_for(s.child(acct, 0), idx)
        if derived == chg_script:
            rederived_ok += 1

    src = inspect.getsource(s.statement)
    branch_const = 'be(0, 4)' in src
    account_const = 'be(ACCOUNT_INDEX, 4)' in src and s.ACCOUNT_INDEX == 0x80000000

    acct = account(0)
    script, _ = s.output_for(s.child(acct, 0), 0)
    prev, tx = fixture(script)
    base = s.sighash(tx, prev)
    two_in = dict(tx, extra_inputs=[{'txid': '33' * 32, 'vout': 1, 'amount_sat': 70000}])
    multi_ignored = s.sighash(two_in, prev) == base

    by_bytes = BLOCK_CAP // FRONTIER_B
    budget = Fraction(12, 10) * P_MS
    by_cpu = int(budget / FRONTIER_T)
    require(by_cpu * FRONTIER_T <= budget < (by_cpu + 1) * FRONTIER_T, 'cpu bound arithmetic')
    per_block = min(by_bytes, by_cpu)

    require(external_ok == ACCOUNTS, 'external control failed')
    findings = [
        f'SR1-F37a CONFIRMED: statement() accepted {mislabelled}/{ACCOUNTS} change coins and hashed them as branch 0 (caller-supplied script, constant branch field).',
        f'SR1-F37b CONFIRMED: re-deriving from the statement fields reproduced {rederived_ok}/{ACCOUNTS} change scripts; BIP-86 change outputs (m/86h/ch/ah/1/i) have no valid statement.',
        f'SR1-F37c {"CONFIRMED" if account_const else "NOT CONFIRMED"}: account index is the constant 0x80000000; wallets holding coins under account 1h or higher are excluded.',
        f'SR1-F37d {"CONFIRMED" if multi_ignored else "NOT CONFIRMED"}: sighash() ignores any other inputs, so one proof can authenticate only a 1-input, 1-output spend.',
        f'SR1-F37e projection: single-input proofs at B={FRONTIER_B}, t>={float(FRONTIER_T)} ms allow min({by_bytes} by bytes, {by_cpu} by CPU) = {per_block} per block, {per_block * 144} inputs/day. Projected from a lower-bound verify time.',
        'Fix R9.3 demand: (1) put branch in {0,1} and the hardened account index among the authenticated statement fields, derived inside the circuit rather than supplied by the caller; (2) commit to a full BIP-341 SIGHASH_DEFAULT digest over n inputs so one proof covers several sibling coins (compare the Turn 1709 shared-pad batch); (3) keep F31-F36.',
    ]
    out = {'audit': 'SIT-BIP-0501 SR-1H Turn 1713 statement coverage (SR1-F37)',
           'accounts': ACCOUNTS, 'external_control_ok': external_ok,
           'change_mislabelled': mislabelled, 'change_rederived_ok': rederived_ok,
           'branch_field_constant': branch_const, 'account_index_constant': account_const,
           'multi_input_ignored': multi_ignored,
           'per_block_projection': {'by_bytes': by_bytes, 'by_cpu': by_cpu, 'per_block': per_block,
                                    'per_day': per_block * 144, 'P_ms': float(P_MS)},
           'findings': findings, 'remaining_v09_blockers': [], 'vote': 'WORKING',
           'scope': 'Synthetic secp256k1 accounts; Turn 1713 helpers reused unchanged; no bitcoind. Throughput uses the Turn 1712 published P and a projected lower-bound verify time.',
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    require(mislabelled == ACCOUNTS and rederived_ok == 0 and branch_const, 'F37a/b expectation')
    print(json.dumps(out, indent=1))
    print(f'PASS: F37 change mislabelled {mislabelled}/{ACCOUNTS}, re-derived {rederived_ok}/{ACCOUNTS}; multi-input ignored={multi_ignored}; {per_block}/block projected')


if __name__ == '__main__':
    main()
