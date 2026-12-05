"""Measure local package admission and mining after a sweep exhausts its fee cap.

Run with python3 from the repository. Requires Bitcoin Core 28+ with wallets.
The holder, recipient and sponsor use separate descriptor wallets. The sponsor
pays from a confirmed input. The child returns the entire payment to the
recipient. Core validates ordinary Taproot spends. The fee ledger is a fixture.
"""
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_exhausted_cap_sponsorship.json'
SAT = 100_000_000
CAP = 10_280
PACKAGE_FEE = 4_000
DEPOSIT = 1_000_000
PAYMENT = 300_000
SPONSOR_INPUT = 200_000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def btc(satoshis):
    return format(Decimal(satoshis) / SAT, '.8f')


def sats(output):
    value = Decimal(str(output['value'])) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def binary(variable, name):
    path = os.environ.get(variable) or shutil.which(name)
    if not path:
        raise RuntimeError(f'Set {variable} to the path of {name}')
    return path


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.cli = [binary('BITCOIN_CLI', 'bitcoin-cli'), *options, '-rpcclienttimeout=90']
        self.process = subprocess.Popen([binary('BITCOIND', 'bitcoind'), *options,
            '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0',
            '-printtoconsole=0', '-fallbackfee=0.00020000'])

    def rpc(self, method, *args, wallet=None, wait=False):
        cmd = self.cli.copy()
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=45'])
        if wallet:
            cmd.append(f'-rpcwallet={wallet}')
        cmd.append(method)
        cmd.extend(arg if isinstance(arg, str) else json.dumps(arg) for arg in args)
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        raw = result.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw

    def close(self):
        try:
            if self.process.poll() is None:
                self.rpc('stop')
        finally:
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()

    def address(self, wallet):
        return self.rpc('getnewaddress', '', 'bech32m', wallet=wallet)

    def transactions(self, block_hash):
        return {tx['txid']: tx for tx in self.rpc('getblock', block_hash, 2)['tx']}


def coin(tx, address):
    matches = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == address]
    check(len(matches) == 1, 'expected one output at the requested address')
    out = matches[0]
    return {'txid': tx['txid'], 'vout': out['n'], 'scriptPubKey': out['scriptPubKey']['hex'],
            'amount': btc(sats(out))}


def signed(node, version, coins, outputs, wallets):
    inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 0xfffffffd} for c in coins]
    wire = node.rpc('createrawtransaction', inputs, [{a: btc(n)} for a, n in outputs])
    wire = version.to_bytes(4, 'little').hex() + wire[8:]
    for index, wallet in enumerate(wallets):
        result = node.rpc('signrawtransactionwithwallet', wire, coins, wallet=wallet)
        check(result['complete'] == (index == len(wallets) - 1), 'unexpected wallet signature coverage')
        wire = result['hex']
    tx = node.rpc('decoderawtransaction', wire)
    check(tx['version'] == version and len(tx['vin']) == len(coins), 'wrong transaction shape')
    check(all(len(vin.get('txinwitness', [])) == 1 for vin in tx['vin']), 'expected Taproot key spends')
    return wire, tx


def confirmed_fee(tx, parents):
    total = 0
    for vin in tx['vin']:
        total += sats(parents[vin['txid']]['vout'][vin['vout']])
    return total - sum(sats(out) for out in tx['vout'])


def trial(node, miner, funding, deposit_address, sponsor_address, version, parent_budget):
    def mine():
        return node.transactions(node.rpc('generatetoaddress', 1, miner)[0])

    check(node.rpc('getrawmempool') == [], 'trial requires an empty mempool')
    holder = node.address('holder')
    prior_cost = CAP - parent_budget
    remaining_value = DEPOSIT - prior_cost
    prior_wire, prior = signed(node, 2, [coin(funding, deposit_address)], [(holder, remaining_value)], ['holder'])
    node.rpc('sendrawtransaction', prior_wire)
    prior = mine()[prior['txid']]
    prior_fee = confirmed_fee(prior, {funding['txid']: funding})
    check(CAP - prior_fee == parent_budget, 'confirmed predecessor leaves wrong fee allowance')

    payment_address = node.address('recipient')
    change = node.address('holder')
    parent_wire, parent = signed(node, version, [coin(prior, holder)],
        [(payment_address, PAYMENT), (change, remaining_value - PAYMENT - parent_budget)], ['holder'])
    returned_payment = node.address('recipient')
    sponsor_change = node.address('sponsor')
    sponsor_cost = PACKAGE_FEE - parent_budget
    child_wire, child = signed(node, version, [coin(parent, payment_address), coin(funding, sponsor_address)],
        [(returned_payment, PAYMENT), (sponsor_change, SPONSOR_INPUT - sponsor_cost)], ['recipient', 'sponsor'])
    ids = [parent['txid'], child['txid']]
    wires = [parent_wire, child_wire]
    alone = node.rpc('testmempoolaccept', [parent_wire])[0]
    check(alone['txid'] == ids[0], 'standalone result refers to another transaction')
    if parent_budget:
        check(alone['allowed'], f'fee-paying parent control failed: {alone}')
    else:
        check(not alone['allowed'] and 'fee' in alone.get('reject-reason', '').lower(),
              f'expected a standalone fee refusal: {alone}')
    submission = node.rpc('submitpackage', wires)
    check('package_msg' in submission, 'missing package verdict')
    resident = set(node.rpc('getrawmempool'))
    check(resident <= set(ids), 'unexpected mempool transaction')
    if parent_budget:
        check(resident == set(ids), f'fee-paying package control failed: {submission}')
    check((submission['package_msg'] == 'success') == (resident == set(ids)),
          'package result disagrees with actual mempool contents')

    default_block = mine()
    selected = set(ids) & default_block.keys()
    check(selected == resident, 'ordinary mining and mempool contents disagree on an empty regtest')
    confirmed = dict(default_block)
    explicit = [i for i in range(2) if ids[i] not in selected]
    if explicit:
        # Validate any policy-refused bytes in a separate explicitly assembled block.
        block = node.rpc('generateblock', miner, [wires[i] for i in explicit])
        confirmed.update(node.transactions(block['hash']))
    p, c = (confirmed[txid] for txid in ids)
    check((p['hash'], c['hash']) == (parent['hash'], child['hash']), 'mined witness differs from signed fixture')
    check([p['version'], c['version']] == [version, version], 'mined version mismatch')
    parent_fee = confirmed_fee(p, {prior['txid']: prior})
    child_fee = confirmed_fee(c, {p['txid']: p, funding['txid']: funding})
    check(prior_fee + parent_fee == CAP and parent_fee == parent_budget, 'holder fee ledger mismatch')
    check(child_fee == sponsor_cost and parent_fee + child_fee == PACKAGE_FEE, 'package fee mismatch')
    check(coin(p, payment_address)['amount'] == coin(c, returned_payment)['amount'] == btc(PAYMENT),
          'recipient did not retain its payment')
    check(coin(c, sponsor_change)['amount'] == btc(SPONSOR_INPUT - child_fee), 'sponsor debit mismatch')
    check(coin(p, change)['amount'] == btc(DEPOSIT - CAP - PAYMENT), 'wrong final holder balance')
    labels = ['parent', 'child']
    return {'version': version, 'funding_txid': funding['txid'], 'predecessor_txid': prior['txid'],
            'predecessor_fee_sat': prior_fee, 'remaining_cap_before_parent_sat': CAP - prior_fee,
            'parent_fee_sat': parent_fee, 'child_fee_sat': child_fee, 'package_fee_sat': parent_fee + child_fee,
            'recipient_retained_sat': PAYMENT, 'standalone_parent': alone, 'submitpackage': submission,
            'in_mempool': [labels[i] for i in range(2) if ids[i] in resident],
            'ordinary_block': [labels[i] for i in range(2) if ids[i] in selected],
            'explicit_block_control': [labels[i] for i in explicit],
            'transactions': {label: {k: tx[k] for k in ('txid', 'hash', 'weight', 'vsize', 'version')}
                             for label, tx in zip(labels, (p, c))}}


def run(node):
    chain = node.rpc('getblockchaininfo', wait=True)
    check(chain['chain'] == 'regtest', 'expected isolated regtest')
    network = node.rpc('getnetworkinfo')
    check(network['version'] >= 280000, 'requires Core 28+ package policy')
    policy = node.rpc('getmempoolinfo')
    for wallet in ('miner', 'holder', 'recipient', 'sponsor'):
        node.rpc('createwallet', wallet)
    miner = node.address('miner')
    node.rpc('generatetoaddress', 101, miner)
    cases = []
    funding_outputs = {}
    for version in (2, 3):
        for budget in (0, 2000):
            deposit, sponsor = node.address('holder'), node.address('sponsor')
            funding_outputs[deposit] = btc(DEPOSIT)
            funding_outputs[sponsor] = btc(SPONSOR_INPUT)
            cases.append((deposit, sponsor, version, budget))
    txid = node.rpc('sendmany', '', funding_outputs, wallet='miner')
    funding = node.transactions(node.rpc('generatetoaddress', 1, miner)[0])[txid]
    rows = [trial(node, miner, funding, *case) for case in cases]
    return {'schema': 'sitoshi/sweep-exhausted-cap-sponsorship/1', 'core_version': network['version'],
            'core_subversion': network['subversion'], 'minrelay_btc_per_kvb': policy['minrelaytxfee'],
            'initial_mempool_min_btc_per_kvb': policy['mempoolminfee'], 'cap_sat': CAP, 'rows': rows,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Local submitpackage and ordinary regtest block selection. Explicit block controls establish consensus validity separately. This measures fee sponsorship using Taproot wallets. Peer propagation, R7 ML-DSA authorization and hardware recovery require separate evidence.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-sponsor-') as datadir:
        node = Node(datadir)
        try:
            data = run(node)
        finally:
            node.close()
    payload = json.dumps(data, default=str, sort_keys=True, indent=2) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        pending = Path(out.name)
        out.write(payload)
    try:
        pending.replace(DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'core_version': data['core_version'],
          'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'trials': [
          {k: row[k] for k in ('version', 'parent_fee_sat', 'child_fee_sat', 'ordinary_block', 'explicit_block_control')}
          for row in data['rows']]}))


if __name__ == '__main__':
    main()
