"""Measure recipient-paid CPFP after the owner wallet unloads, on private regtest."""

import argparse
import base64
from contextlib import contextmanager
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, ProxyHandler, build_opener


COIN = 100_000_000
VALUE = 1_000_000
LOW_FEE = 200
MINE_RATE = 5
TARGET_RATE = 6
CASES = ('direct', 'child_paid', 'control')
VERIFY = ('python3 implementation/regtest/dormant_recovery_recipient_child_fee.py '
          '--output benchmarks/dormant_recovery_recipient_child_fee.json')


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def btc(sats):
    return format(Decimal(sats) / COIN, '.8f')


def sat(btc_value):
    value = Decimal(str(btc_value)) * COIN
    check(value == value.to_integral_value(), 'fractional satoshi in RPC response')
    return int(value)


class RPC:
    def __init__(self, port, cookie):
        self.base = f'http://127.0.0.1:{port}'
        self.cookie = cookie
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, params=(), wallet=None):
        path = '/' if wallet is None else '/wallet/' + quote(wallet, safe='')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        data = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = Request(self.base + path, data=data, headers={
            'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            response = self.http.open(request, timeout=120)
        except HTTPError as exc:
            response = exc
        with response:
            result = json.load(response, parse_float=Decimal)
        if result['error'] is not None:
            raise RuntimeError(f'{method} failed: {result["error"]}')
        return result['result']


@contextmanager
def private_node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        binary = next((str(p) for p in (Path('/opt/bitcoin/bin/bitcoind'),
                      Path('/workspace/bitcoin-28.0/bin/bitcoind')) if p.is_file()), None)
    check(binary, 'bitcoind unavailable; set BITCOIND to the Core executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-recipient-fee-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        root = Path(tmp)
        rpc = RPC(port, root / 'regtest' / '.cookie')
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-listenonion=0', '-printtoconsole=0', f'-datadir={root}', f'-rpcport={port}',
                f'-blockmintxfee={btc(1000 * MINE_RATE)}', '-minrelaytxfee=0.00001000',
                '-fallbackfee=0.00010000']
        with (root / 'startup.log').open('wb') as log:
            proc = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 90
                while True:
                    if proc.poll() is not None:
                        raise RuntimeError('bitcoind exited: ' + (root / 'startup.log').read_text(errors='replace')[-2000:])
                    try:
                        info = rpc.call('getblockchaininfo')
                        break
                    except (FileNotFoundError, URLError, RuntimeError) as exc:
                        if time.monotonic() >= deadline:
                            raise RuntimeError('regtest RPC startup timed out') from exc
                        time.sleep(0.2)
                check(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
                yield rpc.call
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def signed_payment(call, wallet, coin, destination, fee):
    check(0 < fee < coin['sat'], 'invalid fixture fee')
    txin = {'txid': coin['txid'], 'vout': coin['vout']}
    raw = call('createrawtransaction', [[txin], [{destination: btc(coin['sat'] - fee)}]])
    prev = dict(txin, scriptPubKey=coin['script'], amount=btc(coin['sat']))
    signed = call('signrawtransactionwithwallet', [raw, [prev]], wallet)
    check(signed['complete'], f'{wallet} could not sign {txin}')
    tx = call('decoderawtransaction', [signed['hex']])
    check(len(tx['vin']) == len(tx['vout']) == 1, 'expected one input and one output')
    check(all(tx['vin'][0][key] == value for key, value in txin.items()), 'signed wrong outpoint')
    witness = tx['vin'][0]['txinwitness']
    check(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'expected default key-path signature')
    out = tx['vout'][0]
    check(out['scriptPubKey']['address'] == destination and coin['sat'] - sat(out['value']) == fee,
          'signed destination or fee mismatch')
    return {'txid': tx['txid'], 'vsize': tx['vsize'], 'weight': tx['weight'], 'fee_sat': fee,
            'hex': signed['hex'], 'output': {'txid': tx['txid'], 'vout': 0,
            'script': out['scriptPubKey']['hex'], 'sat': sat(out['value'])}}


def locate_funding(call, block, txid, scripts):
    decoded = call('getblock', [block, 2])
    matches = [tx for tx in decoded['tx'] if tx['txid'] == txid]
    check(len(matches) == 1, f'funding tx {txid} missing from block {block}')
    coins = {}
    for case, script in scripts.items():
        outputs = [o for o in matches[0]['vout'] if o['scriptPubKey']['hex'] == script]
        check(len(outputs) == 1, f'{case} matched {len(outputs)} funding outputs')
        out = outputs[0]
        utxo = call('gettxout', [txid, out['n'], False])
        check(utxo is not None and utxo['scriptPubKey']['hex'] == script and
              sat(utxo['value']) == sat(out['value']) == VALUE, f'{case} funding coin mismatch')
        coins[case] = {'txid': txid, 'vout': out['n'], 'script': script, 'sat': VALUE}
    check(len({c['vout'] for c in coins.values()}) == len(CASES), 'reused funding outpoint')
    return coins


def run(call):
    for wallet in ('miner', 'owner', 'recipient'):
        call('createwallet', [wallet])
    miner = call('getnewaddress', ['', 'bech32'], 'miner')
    call('generatetoaddress', [101, miner])
    addresses = {k: call('getnewaddress', [k, 'bech32m'], 'owner') for k in CASES}
    scripts = {k: call('getaddressinfo', [addr], 'owner')['scriptPubKey'] for k, addr in addresses.items()}
    check(len(set(scripts.values())) == len(CASES), 'funding scripts must be distinct')
    funding = call('sendmany', {'dummy': '', 'amounts': {a: btc(VALUE) for a in addresses.values()},
                                'fee_rate': 12}, 'miner')
    funding_block = call('generatetoaddress', [1, miner])[0]
    coins = locate_funding(call, funding_block, funding, scripts)
    receive = call('getnewaddress', ['', 'bech32m'], 'recipient')
    change = call('getnewaddress', ['', 'bech32m'], 'recipient')
    parents = {k: signed_payment(call, 'owner', coins[k], receive, LOW_FEE) for k in CASES}
    direct_fee = TARGET_RATE * parents['direct']['vsize']
    parents['direct'] = signed_payment(call, 'owner', coins['direct'], receive, direct_fee)
    direct, parent, control = (parents[k] for k in CASES)
    check(len({t['vsize'] for t in parents.values()}) == 1 and direct_fee == TARGET_RATE * direct['vsize'],
          'unmatched parent sizes or direct feerate')
    check(LOW_FEE < MINE_RATE * parent['vsize'], 'low parent clears mining floor')
    call('unloadwallet', ['owner'])
    check('owner' not in call('listwallets'), 'owner still loaded')
    for t in parents.values():
        check(call('sendrawtransaction', [t['hex']]) == t['txid'], 'parent broadcast mismatch')
        entry = call('getmempoolentry', [t['txid']])
        check(sat(entry['fees']['base']) == t['fee_sat'] and entry['vsize'] == t['vsize'], 'parent accounting')

    def mine():
        blockhash = call('generatetoaddress', [1, miner])[0]
        b = call('getblock', [blockhash, 1])
        return {'hash': blockhash, 'height': b['height'], 'transactions': b['tx'][1:]}

    first = mine()
    check(first['transactions'] == [direct['txid']], f'unexpected first selection: {first}')
    check(set(call('getrawmempool')) == {parent['txid'], control['txid']}, 'unassisted payments left mempool')
    probe = signed_payment(call, 'recipient', parent['output'], change, LOW_FEE)
    package_fee = TARGET_RATE * (parent['vsize'] + probe['vsize'])
    child = signed_payment(call, 'recipient', parent['output'], change, package_fee - LOW_FEE)
    check(call('sendrawtransaction', [child['hex']]) == child['txid'], 'child broadcast mismatch')
    entry = call('getmempoolentry', [child['txid']])
    check(set(entry['depends']) == {parent['txid']} and entry['ancestorcount'] == 2, 'wrong package membership')
    package_vsize = entry['ancestorsize']
    check(package_vsize == parent['vsize'] + child['vsize'] and
          sat(entry['fees']['ancestor']) == package_fee == TARGET_RATE * package_vsize,
          'Core ancestor fee or size disagrees with signed target')
    second = mine()
    check(second['transactions'] == [parent['txid'], child['txid']], f'unexpected second selection: {second}')
    check(call('getrawmempool') == [control['txid']], 'unassisted control did not stay pending')
    check(call('gettxout', [control['txid'], 0, False]) is None, 'control unexpectedly confirmed')
    check(call('gettxout', [parent['txid'], 0, False]) is None, 'child did not consume parent payout')
    balances = {}
    for case, t in [('direct', direct), ('child_paid', child)]:
        utxo = call('gettxout', [t['txid'], 0, False])
        check(utxo is not None and utxo['scriptPubKey']['hex'] == t['output']['script'], 'missing terminal output')
        balances[case] = sat(utxo['value'])
    extra = balances['direct'] - balances['child_paid']
    check(balances['direct'] == VALUE - direct_fee and balances['child_paid'] == VALUE - package_fee
          and extra == TARGET_RATE * child['vsize'], 'recipient balance reconciliation failed')
    txs = {**parents, 'recipient_child': child}
    return {'result': 'PASS', 'schema': 'sitoshi/recipient-child-fee/1',
            'core': call('getnetworkinfo')['subversion'], 'funding_block': funding_block, 'funding_coins': coins,
            'owner_unloaded_before_broadcast': True, 'mining_floor_sat_vB': MINE_RATE,
            'target_sat_vB': TARGET_RATE, 'first_block': first, 'second_block': second,
            'transactions': {k: {field: t[field] for field in ('txid', 'weight', 'vsize', 'fee_sat')}
                             for k, t in txs.items()}, 'package_vsize': package_vsize, 'package_fee_sat': package_fee,
            'control_pending_txid': control['txid'], 'confirmed_recipient_sat': balances,
            'extra_recipient_cost_sat': extra, 'verify_cmd': VERIFY,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Local Core regtest admission and mining with Taproot key-path outputs. Both low-fee parents enter the mempool individually. PQ recipient signing, CR-F opening validity, package-only relay and network propagation require separate tests.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with private_node() as call:
        report = run(call)
    data = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            tmp.write(data)
        os.replace(tmp.name, args.output)
    print(data, end='')


if __name__ == '__main__':
    main()
