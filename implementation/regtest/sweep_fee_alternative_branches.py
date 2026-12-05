"""Mine both fee alternatives and replay the same later payment on each branch."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal


COIN = 100_000_000
CAP = 10_280


def check(condition, message):
    if not condition:
        raise ValueError(message)


def amount(sats):
    return f'{sats // COIN}.{sats % COIN:08d}'


def satoshis(value):
    exact = Decimal(value) * COIN
    check(exact == exact.to_integral_value(), 'fractional satoshi in Core output')
    return int(exact)


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        daemon = shutil.which('bitcoind')
        client = shutil.which('bitcoin-cli')
        check(daemon and client, 'bitcoind and bitcoin-cli must be on PATH')
        self.cli = [client, *common]
        self.process = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.00002000', '-printtoconsole=0'])

    def call(self, method, *args, wallet=False, wait=False):
        command = self.cli.copy()
        if wallet:
            command.append('-rpcwallet=branchfees')
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=45'])
        encoded = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        result = subprocess.run([*command, method, *encoded], capture_output=True, text=True, timeout=75)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        raw = result.stdout.strip()
        if raw.startswith(('{', '[', '"')) or raw in ('null', 'true', 'false'):
            return json.loads(raw, parse_float=Decimal)
        return raw

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def sign_payment(node, deposits, recipient, fee):
    coins = {(u['txid'], u['vout']): satoshis(u['amount']) for u in deposits}
    check(len(coins) == len(deposits), 'duplicate deposit')
    inputs = [{'txid': txid, 'vout': index, 'sequence': 4294967293} for txid, index in coins]
    raw = node.call('createrawtransaction', inputs, [{recipient: amount(sum(coins.values()) - fee)}])
    signed = node.call('signrawtransactionwithwallet', raw, wallet=True)
    check(signed['complete'], 'incomplete Taproot signature')
    tx = node.call('decoderawtransaction', signed['hex'])
    prevouts = [(i['txid'], i['vout']) for i in tx['vin']]
    check(len(prevouts) == len(coins) and set(prevouts) == set(coins), 'signed input set changed')
    check(all(len(i.get('txinwitness', [])) == 1 and len(i['txinwitness'][0]) == 128 for i in tx['vin']), 'expected Taproot DEFAULT key spends')
    check(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['address'] == recipient, 'recipient changed')
    actual = sum(coins.values()) - satoshis(tx['vout'][0]['value'])
    check(actual == fee, 'signed fee differs from request')
    return {'hex': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'], 'inputs': prevouts, 'fee_sat': actual, 'weight_wu': tx['weight']}


def mine(node, miner, parent, payments):
    block_id = node.call('generateblock', miner, [p['hex'] for p in payments])['hash']
    block = node.call('getblock', block_id, 2)
    check(block['previousblockhash'] == parent and node.call('getbestblockhash') == block_id, 'unexpected branch')
    included = block['tx'][1:]
    check(len(included) == len(payments), 'unexpected non-coinbase count')
    check({(t['txid'], t['hash']) for t in included} == {(p['txid'], p['wtxid']) for p in payments}, 'mined transaction or witness changed')
    stats = node.call('getblockstats', block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == block_id, 'height lookup resolved to a different block')
    check(stats['totalfee'] == sum(p['fee_sat'] for p in payments), 'Core fee differs from signed transaction fees')
    return {'block': block_id, 'parent': parent, 'height': block['height'], 'wtxids': [t['hash'] for t in included], 'totalfee_sat': stats['totalfee']}


def compatible_sets(payments):
    rows = []
    for count in range(len(payments) + 1):
        for names in itertools.combinations(payments, count):
            inputs = [i for name in names for i in payments[name]['inputs']]
            if len(inputs) == len(set(inputs)):
                rows.append({'payments': list(names), 'fee_sat': sum(payments[name]['fee_sat'] for name in names)})
    return rows


def exercise(node):
    chain = node.call('getblockchaininfo', wait=True)['chain']
    check(chain == 'regtest', 'expected an isolated regtest chain')
    node.call('createwallet', 'branchfees')
    def address():
        return node.call('getnewaddress', '', 'bech32m', wallet=True)
    miner, recipient = address(), address()
    node.call('generatetoaddress', 101, miner)
    addresses = [address() for _ in range(3)]
    funding = node.call('sendmany', '', {a: amount(100_000) for a in addresses}, wallet=True)
    fork = node.call('generatetoaddress', 1, miner)[0]
    coins = node.call('listunspent', 1, 9999999, addresses, wallet=True)
    by_address = {u['address']: u for u in coins}
    check(len(coins) == 3 and set(by_address) == set(addresses), 'funding outputs missing')
    check(all(u['txid'] == funding and satoshis(u['amount']) == 100_000 for u in coins), 'unexpected funding transaction')
    a, b, c = [by_address[x] for x in addresses]
    payments = {
        'a': sign_payment(node, [a], recipient, 2000),
        'b': sign_payment(node, [b], recipient, 3000),
        'ab': sign_payment(node, [a, b], recipient, 8280),
    }
    low = mine(node, miner, fork, [payments['a'], payments['b']])
    payments['later'] = sign_payment(node, [c], recipient, 2000)
    low_tip = mine(node, miner, low['block'], [payments['later']])
    node.call('invalidateblock', low['block'])
    check(node.call('getbestblockhash') == fork, 'disconnect did not restore the funding tip')
    for u in (a, b, c):
        restored = node.call('gettxout', u['txid'], u['vout'], False)
        check(restored is not None and satoshis(restored['value']) == satoshis(u['amount']), 'funding output missing after disconnect')
    high = mine(node, miner, fork, [payments['ab'], payments['later']])
    check(node.call('getblockheader', low_tip['block'])['confirmations'] == -1, 'first branch still active')
    check(payments['later']['wtxid'] in low_tip['wtxids'] and payments['later']['wtxid'] in high['wtxids'], 'later witness changed across branches')
    sets = compatible_sets(payments)
    maximum = max(row['fee_sat'] for row in sets)
    check(low['totalfee_sat'] + low_tip['totalfee_sat'] == 7000, 'separate branch total')
    check(high['totalfee_sat'] == maximum == CAP, 'combined branch did not attain the fixture cap')
    return {
        'schema': 'sitoshi/0103/alternative-fee-branches/1', 'chain': chain,
        'core': node.call('getnetworkinfo')['subversion'], 'fixture_cap_sat': CAP,
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'funding_txid': funding, 'fork_block': fork,
        'payments': {name: {k: v for k, v in p.items() if k != 'hex'} for name, p in payments.items()},
        'input_disjoint_subsets': sets, 'max_compatible_fee_sat': maximum,
        'separate_branch': [low, low_tip], 'combined_branch': [high],
        'separate_branch_fee_sat': low['totalfee_sat'] + low_tip['totalfee_sat'], 'combined_branch_fee_sat': high['totalfee_sat'],
        'scope': 'Explicit Bitcoin Core regtest mining of wallet-signed Taproot spends after manual branch invalidation. The fee maximum covers the four issued transactions on independent confirmed deposits. Signer admission, ML-DSA enforcement, relay and physical wallet recovery require separate evidence.'
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-fee-branches-') as directory:
        node = Node(directory)
        try:
            report = exercise(node)
        finally:
            node.close()
    data = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            temporary = Path(tmp.name)
            try:
                tmp.write(data)
                tmp.flush()
                os.fsync(tmp.fileno())
            except BaseException:
                temporary.unlink(missing_ok=True)
                raise
        try:
            os.replace(temporary, args.output)
        finally:
            temporary.unlink(missing_ok=True)
    print(data, end='')


if __name__ == '__main__':
    main()
