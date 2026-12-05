"""Measure Core 28 RPC response bodies for the RB7R receiver stability check."""

import base64
import http.client
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_receiver_sequence_read_bytes.json'
VERIFY = 'python3 implementation/regtest/sweep_receiver_sequence_read_bytes.py'
LEVELS = (0, 8, 32, 64)
SAT = 100_000_000
DEPOSIT = 1_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Receiver:
    def __init__(self, port, datadir):
        self.port = port
        self.cookie = datadir / 'regtest' / '.cookie'

    def read(self, method, *params, wallet=False):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json',
                   'Accept-Encoding': 'identity'}
        request = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/wallet/bench' if wallet else '/', request, headers)
            response = conn.getresponse()
            raw = response.read()
            require(response.getheader('Content-Encoding', 'identity') == 'identity',
                    'unexpected content encoding')
            reply = json.loads(raw, parse_float=Decimal)
            if response.status != 200 or reply.get('error') is not None:
                raise RuntimeError(f'{method}: HTTP {response.status}, {reply.get("error")}')
            return reply['result'], len(raw)
        finally:
            conn.close()

    def call(self, method, *params, wallet=False):
        return self.read(method, *params, wallet=wallet)[0]


def sign_spend(node, prev_txid, index, destination, output_sat):
    inputs = [{'txid': prev_txid, 'vout': index, 'sequence': 0xfffffffd}]
    amount = format(Decimal(output_sat) / SAT, '.8f')
    unsigned = node.call('createrawtransaction', inputs, {destination: amount})
    signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'wallet could not sign the single-input spend')
    return signed['hex']


def measure(node, unrelated, pool_ids, tip, parent, child, child_wtxid, replacement):
    tip_before, tip_bytes_before = node.read('getbestblockhash')
    before, opening_bytes = node.read('getrawmempool', False, True)
    entry, parent_bytes = node.read('getmempoolentry', parent)
    descendants, descendant_bytes = node.read('getmempooldescendants', parent, True)
    after, closing_bytes = node.read('getrawmempool', False, True)
    tip_after, tip_bytes_after = node.read('getbestblockhash')
    require(tip_before == tip_after == tip, 'chain tip moved')
    require(before['mempool_sequence'] == after['mempool_sequence'], 'mempool changed during read')
    for result in (before, after):
        require(len(result['txids']) == len(pool_ids) and set(result['txids']) == pool_ids,
                'receiver membership differs from broadcast receipts')
    require(len(pool_ids) == unrelated + 2, 'unexpected fixture size')
    require(set(descendants) == {child} and entry['descendantcount'] == 2,
            'selected package membership changed')
    require(descendants[child]['wtxid'] == child_wtxid, 'selected child witness changed')
    require(entry['fees']['base'] * SAT == 2000 and descendants[child]['fees']['base'] * SAT == 2000,
            'selected package fees changed')
    probe = node.call('testmempoolaccept', [replacement])[0]
    require(probe['allowed'] and probe['fees']['base'] * SAT == 10000,
            f'fixed replacement failed its admission control: {probe}')
    return {'unrelated_payments': unrelated, 'mempool_transactions': len(pool_ids),
            'sequence': before['mempool_sequence'], 'replacement_allowed': probe['allowed'],
            'replacement_fee_sat': int(probe['fees']['base'] * SAT),
            'response_body_bytes': {'sequence_open': opening_bytes, 'sequence_close': closing_bytes,
                                    'sequence_pair': opening_bytes + closing_bytes,
                                    'parent_entry': parent_bytes, 'verbose_descendants': descendant_bytes,
                                    'tip_open': tip_bytes_before, 'tip_close': tip_bytes_after}}


def run_fixture(node):
    info = node.call('getnetworkinfo')
    require(info['version'] // 10000 == 28, f'expected Core 28, got {info["subversion"]}')
    require(node.call('getblockchaininfo')['chain'] == 'regtest', 'expected regtest')
    node.call('createwallet', 'bench')

    def address():
        return node.call('getnewaddress', '', 'bech32m', wallet=True)

    miner = address()
    node.call('generatetoaddress', 101, miner)
    deposits = [address() for _ in range(1 + max(LEVELS))]
    funding = node.call('sendmany', '', {a: '0.01000000' for a in deposits}, wallet=True)
    tip = node.call('generatetoaddress', 1, miner)[0]
    raw = node.call('gettransaction', funding, wallet=True)['hex']
    outputs = node.call('decoderawtransaction', raw)['vout']
    indices = {out['scriptPubKey'].get('address'): out['n'] for out in outputs
               if out['value'] * SAT == DEPOSIT}
    require(set(deposits).issubset(indices), 'missing confirmed deposit')
    destination = address()
    first = indices[deposits[0]]
    parent_hex = sign_spend(node, funding, first, destination, DEPOSIT - 2000)
    replacement = sign_spend(node, funding, first, destination, DEPOSIT - 10000)
    replacement_id = node.call('decoderawtransaction', replacement)['hash']
    parent = node.call('sendrawtransaction', parent_hex)
    child_hex = sign_spend(node, parent, 0, destination, DEPOSIT - 4000)
    child_wtxid = node.call('decoderawtransaction', child_hex)['hash']
    child = node.call('sendrawtransaction', child_hex)
    pool_ids = {parent, child}
    rows = []
    for count in LEVELS:
        for i in range(len(pool_ids) - 2, count):
            payment = sign_spend(node, funding, indices[deposits[i + 1]], destination, DEPOSIT - 2000)
            pool_ids.add(node.call('sendrawtransaction', payment))
        rows.append(measure(node, count, pool_ids, tip, parent, child, child_wtxid, replacement))
    lengths = [row['response_body_bytes']['sequence_pair'] for row in rows]
    require(all(a < b for a, b in zip(lengths, lengths[1:])),
            f'paired sequence response bytes did not increase at each measured level: {lengths}')
    return {'result': 'PASS', 'core': info['subversion'], 'chain': 'regtest', 'tip': tip,
            'parent_txid': parent, 'child_txid': child, 'child_wtxid': child_wtxid,
            'replacement_wtxid': replacement_id, 'rows': rows, 'verify_cmd': VERIFY,
            'scope': 'Loopback JSON-RPC 1.0 response bodies, fixed request ID, identity encoding. Counts exclude requests, HTTP headers, transport overhead and the independent admission control. Each sequence read returns the full transaction ID list. Measurements cover these four pool sizes.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind is required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-sequence-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Receiver(port, datadir)
        args = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-listen=0',
                '-connect=0', '-dnsseed=0', '-server=1', '-persistmempool=0', '-printtoconsole=0',
                '-fallbackfee=0.0002']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 45
            while True:
                require(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    node.call('getblockcount')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            report = run_fixture(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        staged = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == report, 'dataset round-trip failed')
        staged.replace(DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'rows': report['rows']}, separators=(',', ':')))


if __name__ == '__main__':
    main()
