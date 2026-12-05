"""Check the descendant-free prerequisite for SIT-BIP-0102 on a single Core 28 peer."""
import base64
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_descendant_quote_gate.json'
VERIFY = 'python3 implementation/regtest/sweep_descendant_quote_gate.py'
SAT = Decimal(100_000_000)


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def satoshis(amount):
    scaled = Decimal(amount) * SAT
    require(scaled == scaled.to_integral_value(), 'Nonintegral satoshi amount')
    return int(scaled)


def find_bitcoind():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if binary:
        return binary
    for base in (Path('/workspace/sitoshi'), Path('/opt'), Path('/workspace')):
        for path in sorted(base.glob('bitcoin*/bin/bitcoind')):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError('Set BITCOIND to the Bitcoin Core 28 executable')


@contextmanager
def isolated_node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-descendant-gate-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(directory) / 'regtest' / '.cookie'
        process = subprocess.Popen([find_bitcoind(), '-regtest', f'-datadir={directory}',
                                    '-listen=0', '-connect=0', '-dnsseed=0', '-server=1',
                                    '-rpcbind=127.0.0.1', f'-rpcport={port}', '-printtoconsole=0'])

        def rpc(method, *params, wallet=False):
            endpoint = f'http://127.0.0.1:{port}' + ('/wallet/bench' if wallet else '/')
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
            req = Request(endpoint, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=30) as response:
                    result = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                with exc:
                    result = json.load(exc, parse_float=Decimal)
            if result.get('error'):
                raise RpcError(result['error'])
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f'bitcoind exited with status {process.returncode}')
                try:
                    rpc('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RpcError) as exc:
                    if time.monotonic() >= deadline:
                        raise RuntimeError('Core startup timed out') from exc
                    time.sleep(0.1)
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def coinbase_output(rpc, block_hash, script):
    coinbase = rpc('getblock', block_hash, 2)['tx'][0]
    payment, = [out for out in coinbase['vout'] if out['scriptPubKey']['hex'] == script]
    return coinbase['txid'], payment['n'], satoshis(payment['value'])


def signed_payment(rpc, coins, fee, outputs=1):
    available = sum(value for _, _, value in coins) - fee
    each, remainder = divmod(available, outputs)
    require(each > 0, 'Insufficient fixture funds')
    destinations = []
    for index in range(outputs):
        address = rpc('getnewaddress', '', 'bech32m', wallet=True)
        value = each + (remainder if index == 0 else 0)
        destinations.append({address: format(Decimal(value) / SAT, '.8f')})
    inputs = [{'txid': txid, 'vout': vout} for txid, vout, _ in coins]
    raw = rpc('createrawtransaction', inputs, destinations)
    signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'Wallet could not sign fixture payment')
    decoded = rpc('decoderawtransaction', signed['hex'])
    txid = decoded['txid']
    created = [(txid, out['n'], satoshis(out['value'])) for out in decoded['vout']]
    paid = sum(value for _, _, value in coins) - sum(value for _, _, value in created)
    require(paid == fee, 'Serialized payment fee differs from fixture')
    return {'txid': txid, 'hex': signed['hex'], 'outputs': created, 'fee': paid, 'vsize': decoded['vsize']}


def broadcast(rpc, payment):
    require(rpc('sendrawtransaction', payment['hex']) == payment['txid'], 'Broadcast txid mismatch')


def read_gate(rpc, txid):
    try:
        entry = rpc('getmempoolentry', txid)
    except RpcError as exc:
        if exc.code != -5:
            raise
        return {'decision': 'withhold_original_absent', 'rpc_error_code': exc.code}
    count = entry['descendantcount']
    require(type(count) is int and count >= 1, 'Invalid inclusive descendant count')
    return {'decision': 'descendant_check_passed' if count == 1 else 'withhold_descendants_present',
            'inclusive_count': count, 'inclusive_vsize': entry['descendantsize'],
            'inclusive_modified_fee_sat': satoshis(entry['fees']['descendant'])}


def run(rpc):
    version = rpc('getnetworkinfo')
    require(280000 <= version['version'] < 290000, 'This fixture requires Core 28.x')
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'Expected regtest')
    rpc('createwallet', 'bench')
    mining = rpc('getnewaddress', '', 'bech32m', wallet=True)
    script = rpc('getaddressinfo', mining, wallet=True)['scriptPubKey']
    blocks = rpc('generatetoaddress', 103, mining)
    parent = signed_payment(rpc, [coinbase_output(rpc, blocks[0], script)], 850, outputs=2)
    unrelated = signed_payment(rpc, [coinbase_output(rpc, blocks[1], script)], 721)
    rows = []

    def observe(stage, family, expected_pool):
        # The wallet decision uses only read_gate. The other calls are independent test oracles.
        row = read_gate(rpc, parent['txid'])
        pool = set(rpc('getrawmempool'))
        require(pool == {tx['txid'] for tx in expected_pool}, f'{stage}: unexpected mempool contents')
        if family:
            descendants = set(rpc('getmempooldescendants', parent['txid']))
            expected_ids = {tx['txid'] for tx in family}
            require(descendants == expected_ids - {parent['txid']}, f'{stage}: descendant set differs')
            require(row.get('inclusive_count') == len(expected_ids), f'{stage}: wrong count')
            require(row['inclusive_vsize'] == sum(tx['vsize'] for tx in family), f'{stage}: wrong size')
            require(row['inclusive_modified_fee_sat'] == sum(tx['fee'] for tx in family), f'{stage}: wrong fee')
            expected = 'descendant_check_passed' if len(family) == 1 else 'withhold_descendants_present'
        else:
            expected = 'withhold_original_absent'
        require(row['decision'] == expected, f'{stage}: wrong wallet decision')
        rows.append({'stage': stage, 'mempool_count': len(pool), 'family_txids': sorted(tx['txid'] for tx in family), **row})

    observe('before_broadcast', [], [])
    broadcast(rpc, parent)
    observe('parent_only', [parent], [parent])
    broadcast(rpc, unrelated)
    observe('unrelated_payment_added', [parent], [parent, unrelated])
    left = signed_payment(rpc, [parent['outputs'][0]], 531)
    broadcast(rpc, left)
    observe('one_child', [parent, left], [parent, left, unrelated])
    right = signed_payment(rpc, [parent['outputs'][1]], 643)
    broadcast(rpc, right)
    family = [parent, left, right]
    observe('two_children', family, family + [unrelated])
    joint = signed_payment(rpc, [left['outputs'][0], right['outputs'][0]], 967)
    broadcast(rpc, joint)
    family.append(joint)
    observe('shared_grandchild', family, family + [unrelated])
    block_hash, = rpc('generatetoaddress', 1, mining)
    mined = set(rpc('getblock', block_hash, 1)['tx'][1:])
    require(mined == {tx['txid'] for tx in family + [unrelated]}, 'Settlement block differs from fixture')
    observe('after_confirmation', [], [])
    return {'result': 'PASS', 'core': version['subversion'], 'core_version': version['version'],
            'proposal': 'sit-bip-0102-tree-opened-mldsa-sweep', 'verify_cmd': VERIFY,
            'scope': 'One isolated peer, Taproot key-path payments, no fee deltas. Checks original presence and descendants at read time. Fee calculation and replacement admission are outside this test.',
            'original_txid': parent['txid'], 'confirmation_block': block_hash, 'snapshots': rows,
            'payments': {name: {k: tx[k] for k in ('txid', 'vsize', 'fee')} for name, tx in
                         [('original', parent), ('unrelated', unrelated), ('left', left), ('right', right), ('joint', joint)]},
            'units': {'fee': 'sat', 'vsize': 'vB'}}


def main():
    with isolated_node() as rpc:
        result = run(rpc)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as tmp:
        json.dump(result, tmp, indent=2, sort_keys=True)
        tmp.write('\n')
    os.replace(tmp.name, DATASET)
    print(json.dumps({'result': result['result'], 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'snapshots': [{k: row[k] for k in ('stage', 'decision')} for row in result['snapshots']]}))


if __name__ == '__main__':
    main()
