"""Measure Bitcoin Core 28 maxfeerate precision against a signed sweep's absolute fee."""
import base64
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_absolute_cap_rpc_precision.json'
VERIFY = 'python3 implementation/regtest/sweep_absolute_cap_rpc_precision.py'
SAT = 100_000_000
RATES = range(4990, 5021)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def btc(satoshis):
    return format(Decimal(satoshis) / SAT, '.8f')


def sats(value):
    amount = Decimal(value) * SAT
    require(amount == amount.to_integral_value(), f'fractional satoshi: {value}')
    return int(amount)


class RpcError(RuntimeError):
    pass


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = shutil.which('bitcoind')
        require(binary, 'bitcoind must be on PATH')
        self.proc = subprocess.Popen([binary, '-regtest', f'-datadir={directory}',
            f'-rpcport={self.port}', '-rpcbind=127.0.0.1', '-server=1', '-listen=0',
            '-connect=0', '-persistmempool=0', '-fallbackfee=0.00002000', '-printtoconsole=0'])

    def call(self, method, params=(), wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        headers = {'Authorization': 'Basic ' + base64.b64encode(cookie).decode(),
                   'Content-Type': 'application/json'}
        body = json.dumps({'id': 'cap', 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            conn.request('POST', '/wallet/bench' if wallet else '/', body, headers)
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply.get('error'):
            raise RpcError(f'{method}: {reply["error"]}')
        return reply['result']

    def start(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            require(self.proc.poll() is None, f'bitcoind exited with {self.proc.returncode}')
            try:
                info = self.call('getnetworkinfo')
                require(280000 <= info['version'] < 290000, f'expected Core 28, got {info["subversion"]}')
                require(self.call('getblockchaininfo')['chain'] == 'regtest', 'expected private regtest')
                return info['subversion']
            except (OSError, RpcError, http.client.HTTPException):
                time.sleep(0.1)
        raise TimeoutError('regtest RPC startup timed out')

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def funding(node):
    node.call('createwallet', ['bench'])
    def address():
        return node.call('getnewaddress', ['', 'bech32m'], wallet=True)
    miner = address()
    node.call('generatetoaddress', [101, miner])
    addresses = [address() for _ in range(42)]
    parent = node.call('sendmany', ['', {a: btc(1_000_000) for a in addresses}], wallet=True)
    node.call('generatetoaddress', [1, miner])
    coins = node.call('listunspent', [1, 9999999, addresses], wallet=True)
    require(len(coins) == 42 and all(c['txid'] == parent for c in coins), 'incomplete funding fixture')
    require(all(sats(c['amount']) == 1_000_000 and c['scriptPubKey'].startswith('5120')
                and len(c['scriptPubKey']) == 68 for c in coins), 'unexpected funding amount or script')
    return sorted(coins, key=lambda c: c['vout']), address()


def sign(node, coins, destination, fee):
    inputs = [{'txid': c['txid'], 'vout': c['vout']} for c in coins]
    amount = sum(sats(c['amount']) for c in coins) - fee
    raw = node.call('createrawtransaction', [inputs, {destination: btc(amount)}])
    signed = node.call('signrawtransactionwithwallet', [raw], wallet=True)
    require(signed['complete'], 'wallet did not finish signing')
    return signed['hex']


def inspect_signed(node, raw, expected_inputs, destination):
    tx = node.call('decoderawtransaction', [raw])
    outpoints = [(v['txid'], v['vout']) for v in tx['vin']]
    require(len(set(outpoints)) == len(outpoints) and set(outpoints) == expected_inputs,
            'signed transaction does not spend the selected coins exactly once')
    require(all(len(v.get('txinwitness', [])) == 1 and len(v['txinwitness'][0]) == 128
                and v['scriptSig']['hex'] == '' for v in tx['vin']), 'expected Taproot key-path signatures')
    require(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey'].get('address') == destination,
            'unexpected signed destination')
    total = 0
    for txid, vout in outpoints:
        prev = node.call('gettxout', [txid, vout, False])
        require(prev is not None and prev['confirmations'] > 0, 'confirmed prevout unavailable')
        total += sats(prev['value'])
    fee = total - sum(sats(v['value']) for v in tx['vout'])
    require(fee >= 0, 'negative transaction fee')
    return tx, fee


def preflight(node, raw, rate=None):
    args = [[raw]] if rate is None else [[raw], btc(rate)]
    row, = node.call('testmempoolaccept', args)
    require(type(row.get('allowed')) is bool, f'missing admission decision: {row}')
    if not row['allowed']:
        reason = row.get('reject-reason', '')
        require('fee' in reason.lower() and 'max' in reason.lower(), f'unexpected rejection: {row}')
    return row


def submit_with_cap(node, raw, inputs, destination, cap):
    tx, fee = inspect_signed(node, raw, inputs, destination)
    if fee > cap:
        return {'decision': 'withheld', 'fee_sat': fee}
    txid = node.call('sendrawtransaction', [raw])
    require(txid == tx['txid'], 'broadcast returned a different transaction ID')
    entry = node.call('getmempoolentry', [txid])
    require(sats(entry['fees']['base']) == fee, 'broadcast fee differs from signed fee')
    return {'decision': 'broadcast', 'fee_sat': fee, 'mempool_base_fee_sat': fee, 'txid': txid}


def measure(node, coins, destination):
    inputs = {(c['txid'], c['vout']) for c in coins}
    probe, _ = inspect_signed(node, sign(node, coins, destination, 10000), inputs, destination)
    size = probe['vsize']
    cap = 5 * size + 1
    rows, candidates = [], {}
    for offset in (-1, 0, 1):
        raw = sign(node, coins, destination, cap + offset)
        tx, fee = inspect_signed(node, raw, inputs, destination)
        require(fee == cap + offset and tx['vsize'] == size, 'fee or signed size drifted')
        control = preflight(node, raw)
        require(control['allowed'] and sats(control['fees']['base']) == fee
                and control['vsize'] == size, f'baseline admission mismatch: {control}')
        rows.append({'offset_sat': offset, 'txid': tx['txid'], 'signed_fee_sat': fee,
                     'core_base_fee_sat': sats(control['fees']['base']), 'weight_wu': tx['weight'],
                     'wallet_allows': fee <= cap, 'core_allows_by_rate': []})
        candidates[offset] = raw
        for rate in RATES:
            rows[-1]['core_allows_by_rate'].append(preflight(node, raw, rate)['allowed'])
    separators = []
    model_mismatches = {'floor_rate_times_vsize': 0, 'ceil_rate_times_vsize': 0}
    for index, rate in enumerate(RATES):
        decisions = [row['core_allows_by_rate'][index] for row in rows]
        if decisions == [True, True, False]:
            separators.append(rate)
        for row, allowed in zip(rows, decisions):
            product = rate * size
            fee = row['signed_fee_sat']
            model_mismatches['floor_rate_times_vsize'] += int((fee <= product // 1000) != allowed)
            model_mismatches['ceil_rate_times_vsize'] += int((fee <= (product + 999) // 1000) != allowed)
    for row in rows:
        decisions = row['core_allows_by_rate']
        require(decisions == sorted(decisions) and not decisions[0] and decisions[-1],
                f'expected a bracketed transition for {row["signed_fee_sat"]} sat: {decisions}')
        row['first_accepted_rate_sat_per_kvb'] = RATES[decisions.index(True)]
    before = set(node.call('getrawmempool'))
    withheld = submit_with_cap(node, candidates[1], inputs, destination, cap)
    require(withheld['decision'] == 'withheld' and set(node.call('getrawmempool')) == before,
            'over-cap wallet submission changed the mempool')
    sent = submit_with_cap(node, candidates[0], inputs, destination, cap)
    require(sent['decision'] == 'broadcast' and set(node.call('getrawmempool')) == before | {sent['txid']},
            'exact-cap submission missing from local mempool')
    return {'input_count': len(coins), 'signed_vsize': size, 'approved_cap_sat': cap,
            'rates_matching_wallet_decisions_sat_per_kvb': separators,
            'model_mismatches_in_tested_grid': model_mismatches, 'rows': rows,
            'wallet_submission': [withheld, sent]}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-cap-') as directory:
        node = Node(directory)
        try:
            core = node.start()
            coins, destination = funding(node)
            cases = [measure(node, part, destination) for part in (coins[:2], coins[2:])]
        finally:
            node.close()
    result = {'schema': 'sitoshi/sweep-absolute-cap-rpc-precision/1', 'result': 'PASS',
              'core': core, 'verify_cmd': VERIFY, 'rate_unit': 'sat/kvB',
              'rates_sat_per_kvb': list(RATES), 'cases': cases,
              'scope': 'Single receiving Core 28 regtest node with confirmed Taproot inputs. Rate decisions come from testmempoolaccept. The wallet separately gates sendrawtransaction on the absolute fee using its local node as the prevout source. These measurements cover the specified grid and signed fixtures.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        tmp = Path(out.name)
        json.dump(result, out, indent=2)
        out.write('\n')
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset readback failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': core, 'dataset': str(DATASET.relative_to(ROOT)),
        'cases': [{'inputs': c['input_count'], 'vsize': c['signed_vsize'], 'cap_sat': c['approved_cap_sat'],
                   'first_accepted_rates_sat_per_kvb': [r['first_accepted_rate_sat_per_kvb'] for r in c['rows']],
                   'rates_matching_cap_sat_per_kvb': c['rates_matching_wallet_decisions_sat_per_kvb'],
                   'model_mismatches': c['model_mismatches_in_tested_grid'],
                   'wallet_submission': c['wallet_submission']} for c in cases]}))


if __name__ == '__main__':
    main()
