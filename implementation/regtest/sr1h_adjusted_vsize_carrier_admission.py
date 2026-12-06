"""Measure how Bitcoin Core admits signed payments under SR-1H-equivalent pricing.

Run from the repository with Python 3 and bitcoind on PATH. All coins and keys
are generated on a disposable regtest chain. No recovery proof is required to
measure the ancestor and descendant policy applied to an adjusted virtual size.
"""

import base64
import hashlib
import json
import os
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


TARGET_VB = 120193
BYTES_PER_SIGOP = 4 * TARGET_VB
FEE_SAT = 300000
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1h_adjusted_vsize_carrier_admission.json'
ORDER = ('carrier_parent', 'ordinary_child', 'ordinary_parent', 'carrier_child')
PARENT = {'ordinary_child': 'carrier_parent', 'carrier_child': 'ordinary_parent'}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(str(error))
        self.error = error


class Rpc:
    def __init__(self, port, directory):
        self.base = f'http://127.0.0.1:{port}'
        self.cookie = directory / 'regtest' / '.cookie'
        self.opener = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        url = self.base + ('/wallet/carrier' if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': list(params)}).encode()
        request = Request(url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with self.opener.open(request, timeout=20) as response:
                raw = response.read()
        except HTTPError as exc:
            raw = exc.read()
            try:
                error = json.loads(raw)['error']
            except (ValueError, KeyError, TypeError):
                raise RuntimeError(f'HTTP {exc.code} calling {method}') from exc
            if not isinstance(error, dict):
                raise
            raise RpcError(error) from exc
        reply = json.loads(raw, parse_float=Decimal)
        if reply['error'] is not None:
            raise RpcError(reply['error'])
        return reply['result']


@contextmanager
def node(executable, directory, options):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    rpc = Rpc(port, directory)
    args = [executable, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1', '-listen=0', '-dnsseed=0', '-discover=0', '-persistmempool=0', '-walletbroadcast=0', '-acceptnonstdtxn=0', '-printtoconsole=0', *options]
    with tempfile.TemporaryFile() as log:
        process = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        ready = False
        try:
            deadline = time.monotonic() + 35
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    log.seek(0)
                    raise RuntimeError('bitcoind startup failed ' + log.read().decode(errors='replace')[-3000:])
                try:
                    info = rpc.call('getblockchaininfo')
                except (FileNotFoundError, URLError, OSError, RpcError):
                    time.sleep(0.1)
                    continue
                require(info['chain'] == 'regtest', 'unexpected chain')
                ready = True
                break
            require(ready, 'regtest startup timed out')
            require(rpc.call('getrawmempool') == [], 'profile did not start with an empty mempool')
            yield rpc
        finally:
            if process.poll() is None:
                try:
                    if ready:
                        rpc.call('stop')
                    else:
                        process.terminate()
                finally:
                    try:
                        process.wait(timeout=12)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def receive(rpc, kind):
    address = rpc.call('getnewaddress', '', kind, wallet=True)
    script = rpc.call('getaddressinfo', address, wallet=True)['scriptPubKey']
    return address, script


def coinbase(rpc, destination):
    address, script = destination
    block_hash = rpc.call('generatetoaddress', 1, address)[0]
    tx = rpc.call('getblock', block_hash, 2)['tx'][0]
    outputs = [out for out in tx['vout'] if out['scriptPubKey']['hex'] == script]
    require(len(outputs) == 1, 'missing unique coinbase destination')
    out = outputs[0]
    return {'txid': tx['txid'], 'vout': out['n'], 'scriptPubKey': script, 'sat': int(out['value'] * 100000000)}


def bitcoin(sat):
    return format(Decimal(sat).scaleb(-8), '.8f')


def payment(rpc, prev, destination):
    address, script = destination
    amount = prev['sat'] - FEE_SAT
    outpoint = {'txid': prev['txid'], 'vout': prev['vout']}
    raw = rpc.call('createrawtransaction', [outpoint], [{address: bitcoin(amount)}])
    prevtx = dict(outpoint, scriptPubKey=prev['scriptPubKey'], amount=bitcoin(prev['sat']))
    signed = rpc.call('signrawtransactionwithwallet', raw, [prevtx], wallet=True)
    require(signed['complete'], f'incomplete wallet signature for {outpoint}')
    tx = rpc.call('decoderawtransaction', signed['hex'])
    require(len(tx['vin']) == len(tx['vout']) == 1 and tx['version'] == 2, 'unexpected payment shape')
    require(tx['vout'][0]['scriptPubKey']['hex'] == script, 'destination mismatch')
    fixture = {'hex': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'], 'weight': tx['weight'], 'wire_vsize': tx['vsize'], 'fee_sat': FEE_SAT, 'prevout': prev}
    return fixture, {'txid': tx['txid'], 'vout': 0, 'scriptPubKey': script, 'sat': amount}


def build_fixtures(rpc):
    rpc.call('createwallet', 'carrier')
    # Only spends of the P2WPKH output contribute a witness sigop to the pricing control.
    first = coinbase(rpc, receive(rpc, 'bech32'))
    second = coinbase(rpc, receive(rpc, 'bech32m'))
    rpc.call('generatetoaddress', 100, receive(rpc, 'bech32m')[0])
    txs = {}
    txs['carrier_parent'], link_a = payment(rpc, first, receive(rpc, 'bech32m'))
    txs['ordinary_child'], _ = payment(rpc, link_a, receive(rpc, 'bech32m'))
    txs['ordinary_parent'], link_b = payment(rpc, second, receive(rpc, 'bech32'))
    txs['carrier_child'], _ = payment(rpc, link_b, receive(rpc, 'bech32m'))
    require(len({tx['txid'] for tx in txs.values()}) == 4, 'fixture collision')
    return txs


def entry(rpc, txid):
    result = rpc.call('getmempoolentry', txid)
    return {key: result[key] for key in ('vsize', 'weight', 'depends', 'spentby', 'ancestorsize', 'descendantsize')}


def exercise(rpc, txs):
    rows = {}
    for name in ORDER:
        parent = PARENT.get(name)
        if parent and not rows[parent]['allowed']:
            rows[name] = {'allowed': None, 'skipped': 'parent was refused', 'parent': parent}
            continue
        tx = txs[name]
        dry = rpc.call('testmempoolaccept', [tx['hex']], 0)[0]
        require(dry['txid'] == tx['txid'] and type(dry.get('allowed')) is bool, f'incomplete preflight for {name}')
        row = {'allowed': dry['allowed'], 'testmempoolaccept': dry}
        try:
            txid = rpc.call('sendrawtransaction', tx['hex'], 0)
        except RpcError as exc:
            require(exc.error['code'] == -26 and not dry['allowed'], f'unexpected submission failure for {name}: {exc}')
            row['send_error'] = exc.error
            require(tx['txid'] not in rpc.call('getrawmempool'), 'refused payment entered mempool')
        else:
            require(dry['allowed'] and txid == tx['txid'], 'send and preflight disagree')
            row['entry_at_admission'] = entry(rpc, txid)
        rows[name] = row
    present = {txs[name]['txid'] for name in ORDER if rows[name]['allowed']}
    require(set(rpc.call('getrawmempool')) == present, 'final mempool membership mismatch')
    for name in ORDER:
        if rows[name]['allowed']:
            final = entry(rpc, txs[name]['txid'])
            parent = PARENT.get(name)
            expected_parents = [txs[parent]['txid']] if parent else []
            require(final['depends'] == expected_parents, f'wrong dependency for {name}')
            rows[name]['final_entry'] = final
    return rows


def validate(profiles, txs):
    for label in ('stock', 'priced_relaxed'):
        rows = profiles[label]['payments']
        require(all(rows[name]['allowed'] is True for name in ORDER), f'{label} positive control failed: {rows}')
    for label, profile in profiles.items():
        rows = profile['payments']
        require(rows['ordinary_parent']['allowed'], f'{label} ordinary parent failed')
        for name in ORDER:
            if rows[name]['allowed']:
                measured = rows[name]['final_entry']
                expected = TARGET_VB if label != 'stock' and name.startswith('carrier_') else txs[name]['wire_vsize']
                require(measured['vsize'] == expected, f'{label}/{name} expected {expected} vB, measured {measured}')
                require(measured['weight'] == txs[name]['weight'], 'serialized weight changed')
        for child, parent in PARENT.items():
            if rows[child]['allowed']:
                a, b = rows[parent]['final_entry'], rows[child]['final_entry']
                require(a['spentby'] == [txs[child]['txid']], 'wrong descendant')
                require(a['descendantsize'] == b['ancestorsize'] == a['vsize'] + b['vsize'], 'chain size accounting mismatch')


def main():
    executable = shutil.which('bitcoind')
    require(executable, 'bitcoind missing from PATH')
    configs = {
        'stock': ['-limitancestorsize=101', '-limitdescendantsize=101'],
        'priced': [f'-bytespersigop={BYTES_PER_SIGOP}', '-limitancestorsize=101', '-limitdescendantsize=101'],
        'priced_relaxed': [f'-bytespersigop={BYTES_PER_SIGOP}', '-limitancestorsize=300', '-limitdescendantsize=300'],
    }
    profiles = {}
    with tempfile.TemporaryDirectory(prefix='sr1h_admission_') as tmp:
        for label, options in configs.items():
            with node(executable, Path(tmp), options) as rpc:
                if label == 'stock':
                    txs = build_fixtures(rpc)
                    tip = rpc.call('getbestblockhash')
                require(rpc.call('getbestblockhash') == tip, 'chain tip changed across profiles')
                profiles[label] = {'options': options, 'core': rpc.call('getnetworkinfo')['subversion'], 'payments': exercise(rpc, txs)}
    validate(profiles, txs)
    rows = profiles['priced']['payments']
    observation = {name: rows[name]['allowed'] for name in ORDER}
    dataset = {'status': 'PASS', 'target_vb': TARGET_VB, 'funded_chain_tip': tip, 'fixtures': txs, 'profiles': profiles, 'priced_admission': observation, 'solo_prediction_matched': observation == {'carrier_parent': True, 'ordinary_child': False, 'ordinary_parent': True, 'carrier_child': False}, 'scope': 'Sequential local Bitcoin Core mempool admission using a sigop-priced P2WPKH carrier surrogate. A null observation means the parent was refused. No package RPC, peer propagation, R9.16 policy implementation or recovery proof was tested.'}
    payload = (json.dumps(dataset, indent=2, sort_keys=True, default=str) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as staged:
        staged.write(payload)
        temporary = Path(staged.name)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    require(DATASET.read_bytes() == payload, 'dataset readback failed')
    print(json.dumps({'status': 'PASS', 'core': profiles['stock']['core'], 'priced_admission': observation, 'solo_prediction_matched': dataset['solo_prediction_matched'], 'reject_reasons': {k: v['send_error']['message'] for k, v in rows.items() if 'send_error' in v}, 'relaxed_carrier_vb': [profiles['priced_relaxed']['payments'][k]['final_entry']['vsize'] for k in ('carrier_parent', 'carrier_child')], 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest()}))


if __name__ == '__main__':
    main()
