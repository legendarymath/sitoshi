"""Measure sharing the receiver's tip and sequence reads across pending sweeps.

Each review reads its own parent entry and verbose descendant set. Only the
outer snapshot reads are shared. Byte counts cover actual HTTP response bodies.
"""
import base64
from collections import Counter
from contextlib import contextmanager
from decimal import Decimal
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_grouped_receiver_reads.json'
VERIFY = 'python3 implementation/regtest/sweep_grouped_receiver_reads.py'
SAT = Decimal(100_000_000)
DEPOSIT = 1_000_000
PARENT_FEE = 2_000
CHILD_FEE = 1_000
REPLACEMENT_FEE = 6_000


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(value):
    amount = Decimal(value) * SAT
    require(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(amount):
    return format(Decimal(amount) / SAT, '.8f')


class Node:
    def __init__(self, port, directory):
        self.port = port
        self.cookie = directory / 'regtest' / '.cookie'

    def call(self, method, *params, wallet=False, meter=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            conn.request('POST', '/wallet/review' if wallet else '/', body,
                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = conn.getresponse()
            raw = reply.read()
            data = json.loads(raw, parse_float=Decimal)
            if reply.status != 200 or data.get('error'):
                raise RuntimeError(f'{method} returned HTTP {reply.status}: {data.get("error")}')
            if meter is not None:
                meter['calls'][method] += 1
                meter['bytes'][method] += len(raw)
            return data['result']
        finally:
            conn.close()


@contextmanager
def isolated_node():
    binary = shutil.which('bitcoind') or '/opt/bitcoin-28.0/bin/bitcoind'
    with tempfile.TemporaryDirectory(prefix='sitoshi-group-review-') as tmp:
        directory = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(port, directory)
        with (directory / 'startup.log').open('wb') as log:
            process = subprocess.Popen([binary, '-regtest', f'-datadir={directory}',
                f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
                '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                '-listenonion=0', '-fallbackfee=0.0002', '-persistmempool=0',
                '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)
            try:
                deadline = time.monotonic() + 60
                while True:
                    if process.poll() is not None:
                        raise RuntimeError((directory / 'startup.log').read_text(errors='replace')[-2500:])
                    try:
                        node.call('getblockchaininfo')
                        break
                    except (OSError, RuntimeError, http.client.HTTPException):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.1)
                yield node
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def address(node):
    return node.call('getnewaddress', '', 'bech32m', wallet=True)


def sign_spend(node, txid, index, value, destination):
    inputs = [{'txid': txid, 'vout': index, 'sequence': 4294967293}]
    unsigned = node.call('createrawtransaction', inputs, [{destination: btc(value)}])
    signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'wallet did not sign all inputs')
    tx = node.call('decoderawtransaction', signed['hex'])
    require(len(tx['vin']) == len(tx['vout']) == 1, 'unexpected transaction shape')
    require(sats(tx['vout'][0]['value']) == value, 'unexpected signed payment value')
    return {'hex': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'], 'vsize': tx['vsize']}


def relay(node, tx):
    require(node.call('sendrawtransaction', tx['hex']) == tx['txid'], 'relay txid mismatch')


def fund_reviews(node):
    node.call('createwallet', 'review')
    miner = address(node)
    node.call('generatetoaddress', 101, miner)
    deposits = [address(node) for _ in range(9)]
    funding = node.call('sendmany', '', {a: btc(DEPOSIT) for a in deposits}, wallet=True)
    node.call('generatetoaddress', 1, miner)
    tx = node.call('decoderawtransaction', node.call('gettransaction', funding, wallet=True)['hex'])
    coins = {out['scriptPubKey'].get('address'): out['n'] for out in tx['vout']
             if sats(out['value']) == DEPOSIT}
    require(set(deposits) <= coins.keys(), 'missing confirmed funding output')
    reviews = []
    for deposit in deposits[:-1]:
        payee = address(node)
        parent = sign_spend(node, funding, coins[deposit], DEPOSIT - PARENT_FEE, payee)
        replacement = sign_spend(node, funding, coins[deposit], DEPOSIT - REPLACEMENT_FEE, payee)
        relay(node, parent)
        child = sign_spend(node, parent['txid'], 0, DEPOSIT - PARENT_FEE - CHILD_FEE, address(node))
        relay(node, child)
        reviews.append((parent, child, replacement))
    unrelated = sign_spend(node, funding, coins[deposits[-1]], DEPOSIT - PARENT_FEE, address(node))
    require(node.call('getmempoolinfo')['size'] == 16, 'expected eight disjoint parent-child pairs')
    return reviews, unrelated


def meter():
    return {'calls': Counter(), 'bytes': Counter()}


def measured(m):
    return {'rpc_calls': sum(m['calls'].values()), 'response_body_bytes': sum(m['bytes'].values()),
            'calls_by_method': dict(m['calls']), 'response_body_bytes_by_method': dict(m['bytes'])}


def package(node, review, m):
    parent, child, _ = review
    entry = node.call('getmempoolentry', parent['txid'], meter=m)
    descendants = node.call('getmempooldescendants', parent['txid'], True, meter=m)
    require(set(descendants) == {child['txid']}, 'receiver child differs from journal')
    for record, item, fee in ((parent, entry, PARENT_FEE), (child, descendants[child['txid']], CHILD_FEE)):
        require((item['wtxid'], item['vsize']) == (record['wtxid'], record['vsize']), 'signed record mismatch')
        require(sats(item['fees']['base']) == sats(item['fees']['modified']) == fee, 'entry fee mismatch')
    total_fee = sats(entry['fees']['descendant'])
    require(total_fee == PARENT_FEE + CHILD_FEE, 'package fee mismatch')
    require(entry['descendantcount'] == 2, 'package count mismatch')
    require(entry['descendantsize'] == parent['vsize'] + child['vsize'], 'package vsize mismatch')
    return (parent['txid'], child['txid'], total_fee, entry['descendantsize'])


def snapshot(node, reviews, m, midway=None):
    tip_open = node.call('getbestblockhash', meter=m)
    seq_open = node.call('getrawmempool', False, True, meter=m)['mempool_sequence']
    pending = []
    for index, review in enumerate(reviews, 1):
        pending.append(package(node, review, m))
        if midway is not None and index == len(reviews) // 2:
            midway()
    seq_close = node.call('getrawmempool', False, True, meter=m)['mempool_sequence']
    tip_close = node.call('getbestblockhash', meter=m)
    stable = (tip_open, seq_open) == (tip_close, seq_close)
    return {'open_sequence': seq_open, 'close_sequence': seq_close, 'same_tip': tip_open == tip_close,
            'stable': stable, 'records': pending if stable else []}


def experiment(node):
    version = node.call('getnetworkinfo')
    require(version['version'] == 280000, 'requires Bitcoin Core 28.0')
    reviews, unrelated = fund_reviews(node)
    rows = []
    for count in (1, 4, 8):
        chosen = reviews[:count]
        single_meter, group_meter = meter(), meter()
        individual = [snapshot(node, [review], single_meter) for review in chosen]
        shared = snapshot(node, chosen, group_meter)
        require(shared['stable'] and all(r['stable'] for r in individual), 'unexpected mempool or tip change')
        require(all(r['open_sequence'] == shared['open_sequence'] for r in individual), 'different receiver states')
        require(shared['records'] == [r['records'][0] for r in individual], 'package readback differs')
        single, grouped = measured(single_meter), measured(group_meter)
        require(single['rpc_calls'] == 6 * count and grouped['rpc_calls'] == 2 * count + 4, 'RPC accounting')
        for method in ('getmempoolentry', 'getmempooldescendants'):
            require(single['calls_by_method'][method] == grouped['calls_by_method'][method] == count,
                    'a package read was skipped')
        saved = single['response_body_bytes'] - grouped['response_body_bytes']
        require(saved > 0 if count > 1 else saved == 0, 'unexpected response-body comparison')
        rows.append({'sweeps': count, 'matching_package_records': len(shared['records']),
                     'individual': single, 'grouped': grouped, 'response_body_bytes_saved': saved})
    baseline = shared['records']
    drift_meter, retry_meter = meter(), meter()
    drift = snapshot(node, reviews, drift_meter, lambda: relay(node, unrelated))
    require(drift['same_tip'] and drift['close_sequence'] > drift['open_sequence'], 'missing sequence change')
    require(not drift['stable'] and not drift['records'], 'mixed snapshot escaped')
    retry = snapshot(node, reviews, retry_meter)
    require(retry['stable'] and retry['open_sequence'] == drift['close_sequence'], 'retry was unstable')
    require(retry['records'] == baseline, 'unrelated payment changed a reviewed package')
    admitted_fees = []
    for _, _, replacement in reviews:
        result, = node.call('testmempoolaccept', [replacement['hex']])
        require(result['allowed'] and result['wtxid'] == replacement['wtxid'], 'replacement preflight failed')
        admitted_fees.append(sats(result['fees']['base']))
    require(admitted_fees == [REPLACEMENT_FEE] * len(reviews), 'replacement fee mismatch')
    return {'result': 'PASS', 'core': version['subversion'], 'verify_cmd': VERIFY, 'comparisons': rows,
            'retry_control': {'intervening_txid': unrelated['txid'], 'same_tip': drift['same_tip'],
                'sequence_before': drift['open_sequence'], 'sequence_after': drift['close_sequence'],
                'records_released_on_change': len(drift['records']), 'records_recovered': len(retry['records']),
                'discarded_read': measured(drift_meter), 'retry_read': measured(retry_meter)},
            'preflight_replacement_base_fees_sat': admitted_fees,
            'scope': 'Single trusted Core 28 regtest receiver. Taproot transactions exercise wallet readback. Byte counts include JSON-RPC response bodies for the measured reads only. Preflight observes admission at the time of its call. The experiment does not execute an ML-DSA spend or grant fee approval.'}


def main():
    with isolated_node() as node:
        report = experiment(node)
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    temp_name = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                         prefix=DATASET.stem + '-', delete=False) as output:
            temp_name = output.name
            json.dump(report, output, indent=2, sort_keys=True)
            output.write('\n')
        os.replace(temp_name, DATASET)
    finally:
        if temp_name is not None:
            Path(temp_name).unlink(missing_ok=True)
    print(json.dumps(report, separators=(',', ':')))


if __name__ == '__main__':
    main()
