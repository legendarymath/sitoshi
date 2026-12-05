"""Recover address activity from a late height range using a local Core node."""
import base64
from collections import Counter
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/hybrid_filter_assisted_spend_recovery.json'
VERIFY = 'python3 implementation/regtest/hybrid_filter_assisted_spend_recovery.py'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class Client:
    def __init__(self, url, cookie):
        self.url = url
        self.cookie = cookie

    def call(self, method, *params, wallet=False, meter=None):
        credentials = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/fixture' if wallet else '/'), data=payload,
                      headers={'Authorization': 'Basic ' + credentials, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=60) as response:
                raw = response.read()
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode(errors="replace")}') from exc
        reply = json.loads(raw)
        if reply['error'] is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        if meter is not None:
            meter['calls'][method] += 1
            meter['response_bytes'][method] += len(raw)
        return reply['result']


@contextmanager
def private_node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        binary = next((str(p) for p in (Path('/opt/bitcoin/bin/bitcoind'),
                      Path('/workspace/sitoshi/bitcoin-28.0/bin/bitcoind'),
                      Path('/usr/local/bin/bitcoind')) if p.is_file()), None)
    require(binary, 'Bitcoin Core 28 bitcoind required (PATH or BITCOIND)')
    with tempfile.TemporaryDirectory(prefix='sitoshi-filter-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-listenonion=0', '-connect=0',
                '-discover=0', '-dnsseed=0', '-txindex=0', '-prune=0', '-blockfilterindex=basic',
                '-fallbackfee=0.0002', f'-datadir={directory}', f'-rpcport={port}']
        rpc = Client(f'http://127.0.0.1:{port}', Path(directory) / 'regtest/.cookie')
        with tempfile.TemporaryFile() as log:
            process = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 60
                while True:
                    if process.poll() is not None:
                        log.seek(0)
                        raise RuntimeError(log.read().decode(errors='replace')[-4000:])
                    try:
                        rpc.call('getblockcount')
                        break
                    except (OSError, URLError, RuntimeError):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.1)
                yield rpc
            finally:
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        process.kill()
                        process.wait()


def submit_one(rpc, outpoint, destination):
    raw = rpc.call('createrawtransaction', [outpoint], [{destination: '0.99990000'}])
    signed = rpc.call('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'incomplete fixture signature')
    tx = rpc.call('decoderawtransaction', signed['hex'])
    require(rpc.call('sendrawtransaction', signed['hex']) == tx['txid'], 'submission mismatch')
    return tx


def make_fixture(rpc):
    rpc.call('createwallet', 'fixture')
    def address():
        return rpc.call('getnewaddress', '', 'bech32m', wallet=True)
    miner, deposit, decoy, later_source = [address() for _ in range(4)]
    def mine(n):
        return rpc.call('generatetoaddress', n, miner)
    mine(101)
    fund = rpc.call('sendmany', '', {deposit: 1, decoy: 1, later_source: 1}, wallet=True)
    outputs = rpc.call('getrawtransaction', fund, True)['vout']
    def point(addr):
        matches = [v['n'] for v in outputs if v['scriptPubKey'].get('address') == addr and v['value'] == 1]
        require(len(matches) == 1, 'fixture funding output ambiguous')
        return {'txid': fund, 'vout': matches[0]}
    mine(1)
    first = rpc.call('getblockcount') + 1
    mine(3)
    outgoing = submit_one(rpc, point(deposit), address())
    unrelated = submit_one(rpc, point(decoy), address())
    spending_block = mine(1)[0]
    block_txids = rpc.call('getblock', spending_block, 1)['tx']
    require({outgoing['txid'], unrelated['txid']} <= set(block_txids), 'missing same-block control')
    mine(5)
    incoming = submit_one(rpc, point(later_source), deposit)
    receiving_block = mine(1)[0]
    mine(6)
    return deposit, first, rpc.call('getblockcount'), {
        'outgoing': outgoing, 'incoming': incoming, 'unrelated': unrelated,
        'deposit_outpoint': point(deposit), 'spending_block': spending_block,
        'receiving_block': receiving_block}


def recover(rpc, address, first, last, filtered):
    meter = {'calls': Counter(), 'response_bytes': Counter()}
    def read(method, *params):
        return rpc.call(method, *params, meter=meter)
    script = read('validateaddress', address)['scriptPubKey']
    if filtered:
        scan = read('scanblocks', 'start', [f'addr({address})'], first, last, 'basic')
        require(scan['completed'] and (scan['from_height'], scan['to_height']) == (first, last),
                'filter scan did not cover requested interval')
        hashes = scan['relevant_blocks']
    else:
        hashes = [read('getblockhash', height) for height in range(first, last + 1)]
    require(len(set(hashes)) == len(hashes), 'duplicate block returned')
    events = []
    for block_hash in hashes:
        block = read('getblock', block_hash, 3)
        require(first <= block['height'] <= last, 'block outside scan range')
        for tx in block['tx']:
            inputs = [vin for vin in tx['vin'] if 'coinbase' not in vin]
            spent = []
            for vin in inputs:
                require('prevout' in vin, 'spent-output undo data unavailable')
                if vin['prevout']['scriptPubKey']['hex'] == script:
                    spent.append({'txid': vin['txid'], 'vout': vin['vout']})
            received = [out['n'] for out in tx['vout'] if out['scriptPubKey']['hex'] == script]
            if spent or received:
                events.append({'height': block['height'], 'block': block_hash, 'txid': tx['txid'],
                               'wtxid': tx['hash'], 'spent': spent, 'received': received})
    return {'blocks_fetched': len(hashes), 'rpc_calls': dict(meter['calls']),
            'rpc_response_bytes': dict(meter['response_bytes']),
            'total_response_bytes': sum(meter['response_bytes'].values()),
            'events': sorted(events, key=lambda e: (e['height'], e['txid']))}


def subject(wtxid):
    return b'Sitoshi/filter-recovery/fixture/v1\x00' + bytes.fromhex(wtxid)


def benchmark(rpc):
    version = rpc.call('getnetworkinfo')
    require(version['version'] // 10000 == 28, 'requires Core 28')
    address, first, last, truth = make_fixture(rpc)
    require(last - first + 1 == 16, 'scan fixture length changed')
    require(not rpc.call('getblockchaininfo')['pruned'], 'fixture requires retained blocks')
    deadline = time.monotonic() + 60
    while True:
        indexes = rpc.call('getindexinfo')
        require('txindex' not in indexes, 'transaction index enabled')
        index = indexes.get('basic block filter index', {})
        if index.get('synced') and index.get('best_block_height') == last:
            break
        require(time.monotonic() < deadline, f'filter index did not catch up: {indexes}')
        time.sleep(0.1)
    tip = rpc.call('getbestblockhash')
    with oqs.Signature('ML-DSA-44') as signer:
        pubkey = signer.generate_keypair()
        signature = signer.sign(subject(truth['outgoing']['hash']))
    full = recover(rpc, address, first, last, False)
    filtered = recover(rpc, address, first, last, True)
    require(rpc.call('getbestblockhash') == tip, 'chain changed during comparison')
    require(filtered['events'] == full['events'], 'filtered and full scans disagree')
    events = filtered['events']
    require(len(events) == 2, 'expected one outgoing spend and one later receipt')
    outgoing, incoming = events
    require(outgoing['txid'] == truth['outgoing']['txid'] and outgoing['wtxid'] == truth['outgoing']['hash']
            and outgoing['spent'] == [truth['deposit_outpoint']] and outgoing['received'] == []
            and outgoing['block'] == truth['spending_block'], 'outgoing identification failed')
    require(incoming['txid'] == truth['incoming']['txid'] and incoming['wtxid'] == truth['incoming']['hash']
            and incoming['spent'] == [] and incoming['received'] == [0]
            and incoming['block'] == truth['receiving_block'], 'receive-only identification failed')
    require(all(e['txid'] != truth['unrelated']['txid'] for e in events), 'same-block decoy reported')
    with oqs.Signature('ML-DSA-44') as verifier:
        checks = [bool(verifier.verify(subject(e['wtxid']), signature, pubkey)) for e in events]
    require(checks == [True, False], 'detached approval control failed')
    return {'schema': 'sitoshi/filter-assisted-spend-recovery/1', 'result': 'PASS',
            'core': version['subversion'], 'verify_cmd': VERIFY, 'scan_start': first, 'scan_stop': last,
            'tip': tip, 'txindex': False, 'pruned': False, 'filter_index': index,
            'full_scan': full, 'filter_scan': filtered, 'same_block_decoy_txid': truth['unrelated']['txid'],
            'approval_verified_in_event_order': checks, 'approval_bytes': len(signature),
            'candidate_blocks_without_activity': filtered['blocks_fetched'] - len({e['block'] for e in events}),
            'response_bytes_saved': full['total_response_bytes'] - filtered['total_response_bytes'],
            'scope': 'Address history from a trusted local node with a synced basic filter index and retained undo data. The scanner receives only the address and height range. Counts cover JSON-RPC response bodies during recovery. Index construction, HTTP headers, requests and fixture validation are excluded. This benchmark reads chain history and does not import it into a wallet.'}


def main():
    with private_node() as rpc:
        result = benchmark(rpc)
    report = json.dumps(result, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as f:
        temporary = Path(f.name)
        try:
            f.write(report)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
