"""Measure the provenance of R13 fee and relay evidence on a private regtest."""

import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import ExitStack
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener
from base64 import b64encode


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks' / 'hourglass_r13_relay_evidence.json'
SAT = Decimal(100_000_000)
THRESHOLD = 3
HTTP = build_opener(ProxyHandler({}))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def wait_for(description, predicate, timeout=90):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.1)
    raise TimeoutError(description)


def available_ports(count):
    with ExitStack() as held:
        sockets = [held.enter_context(socket.socket()) for _ in range(count)]
        for sock in sockets:
            sock.bind(('127.0.0.1', 0))
        return [sock.getsockname()[1] for sock in sockets]


class Node:
    def __init__(self, directory, rpc_port, p2p_port=None):
        directory.mkdir()
        self.cookie = directory / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{rpc_port}'
        self.log = directory / 'console.log'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            raise FileNotFoundError('Set BITCOIND or put bitcoind on PATH')
        args = [binary, '-regtest', '-server=1', '-daemon=0', '-connect=0',
                '-dnsseed=0', '-discover=0', '-listenonion=0', '-prune=0',
                '-fallbackfee=0.0002', f'-datadir={directory}', f'-rpcport={rpc_port}']
        if p2p_port is None:
            args.append('-listen=0')
        else:
            args.extend(['-listen=1', f'-port={p2p_port}', f'-bind=127.0.0.1:{p2p_port}'])
        with self.log.open('wb') as out:
            self.process = subprocess.Popen(args, stdout=out, stderr=subprocess.STDOUT)

    def rpc(self, method, params=(), wallet=False):
        auth = b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        data = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        url = self.url + ('/wallet/bench' if wallet else '/')
        request = Request(url, data=data, headers={'Authorization': 'Basic ' + auth,
                                                   'Content-Type': 'application/json'})
        try:
            with HTTP.open(request, timeout=60) as response:
                payload = json.load(response, parse_float=Decimal)
        except HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode()}') from error
        if payload['error'] is not None:
            raise RuntimeError(f'{method}: {payload["error"]}')
        return payload['result']

    def ready(self):
        if self.process.poll() is not None:
            raise RuntimeError(self.log.read_text(errors='replace')[-3000:])
        try:
            return self.rpc('getblockchaininfo')['chain'] == 'regtest'
        except (FileNotFoundError, URLError, RuntimeError):
            return False

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def satoshis(value):
    amount = Decimal(value) * SAT
    require(amount == amount.to_integral_value(), 'fractional satoshi in RPC result')
    return int(amount)


def chain_evidence(node, block_hash, txid):
    block = node.rpc('getblock', [block_hash, 3])
    require(len(block['tx']) == 2 and block['tx'][1]['txid'] == txid,
            'expected exactly the coinbase and the ordinary payment')
    tx = block['tx'][1]
    prevouts = [vin['prevout'] for vin in tx['vin']]
    heights = [prev['height'] for prev in prevouts]
    require(heights and max(heights) < block['height'], 'payment has an in-block input')
    fee = sum(satoshis(prev['value']) for prev in prevouts) - sum(satoshis(out['value']) for out in tx['vout'])
    require(fee == satoshis(tx['fee']) and fee > 0, 'fee reconstruction failed')
    return {'block_hash': block_hash, 'height': block['height'], 'txid': txid,
            'input_heights': heights, 'fee_sat': fee, 'vbytes': tx['vsize'],
            'at_or_below_threshold': fee <= THRESHOLD * tx['vsize']}


def measure(directory):
    miner_rpc, live_rpc, archive_rpc, miner_p2p = available_ports(4)
    with ExitStack() as cleanup:
        nodes = []
        for label, rpc_port, listen in [('miner', miner_rpc, miner_p2p), ('live', live_rpc, None),
                                        ('archive', archive_rpc, None)]:
            node = Node(directory / label, rpc_port, listen)
            cleanup.callback(node.close)
            nodes.append(node)
            wait_for(f'{label} RPC startup', node.ready)
        miner, live, archive = nodes
        miner.rpc('createwallet', ['bench'])
        mine_to = miner.rpc('getnewaddress', wallet=True)
        pay_to = miner.rpc('getnewaddress', wallet=True)
        common_tip = miner.rpc('generatetoaddress', [101, mine_to])[-1]
        for peer in (live, archive):
            peer.rpc('addnode', [f'127.0.0.1:{miner_p2p}', 'onetry'])
            wait_for('observer funding-chain sync', lambda: peer.rpc('getbestblockhash') == common_tip)
        archive.rpc('setnetworkactive', [False])
        wait_for('archive peer disconnect', lambda: archive.rpc('getconnectioncount') == 0)
        require(live.rpc('getconnectioncount') == 1, 'live observer expected one miner peer')
        require(all(node.rpc('getrawmempool') == [] for node in nodes), 'fixture mempools must start empty')

        txid = miner.rpc('sendtoaddress', {'address': pay_to, 'amount': '1.00000000', 'fee_rate': 2}, wallet=True)
        wait_for('payment received over P2P', lambda: txid in live.rpc('getrawmempool'))
        entry = live.rpc('getmempoolentry', [txid])
        require(entry['depends'] == [], 'unconfirmed payment parent')
        before = {label: txid in node.rpc('getrawmempool') for label, node in [('live', live), ('archive', archive)]}
        require(before == {'live': True, 'archive': False}, 'unexpected pre-mining observation')
        require(all(node.rpc('getbestblockhash') == common_tip for node in nodes), 'observer tips changed before mining')

        block_hash = miner.rpc('generatetoaddress', [1, mine_to])[0]
        wait_for('live observer block sync', lambda: live.rpc('getbestblockhash') == block_hash)
        raw = live.rpc('getblock', [block_hash, 0])
        require(archive.rpc('getbestblockhash') == common_tip, 'archive received block before replay')
        require(archive.rpc('submitblock', [raw]) is None, 'archive rejected the replay block')
        require(archive.rpc('getbestblockhash') == block_hash, 'replay block did not become active')
        require(archive.rpc('getblock', [block_hash, 0]) == raw, 'serialized blocks differ')
        evidence = {label: chain_evidence(node, block_hash, txid) for label, node in [('live', live), ('archive', archive)]}
        require(evidence['live'] == evidence['archive'], 'observers reconstructed different payment facts')
        facts = evidence['live']
        require(facts['at_or_below_threshold'], 'fixture missed its feerate threshold')
        require((facts['fee_sat'], facts['vbytes']) == (satoshis(entry['fees']['base']), entry['vsize']),
                'block and pre-mining mempool fee records disagree')
        return {'bitcoin_core': miner.rpc('getnetworkinfo')['subversion'], 'common_tip': common_tip,
                'comparison_threshold_sat_per_vbyte': THRESHOLD, 'requested_fee_sat_per_vbyte': 2,
                'pre_mining_mempool_membership': before, 'pre_mining_live_peer_count': 1,
                'block_sha256': hashlib.sha256(bytes.fromhex(raw)).hexdigest(), 'block_bytes': len(raw) // 2,
                'chain_evidence': evidence, 'archive_delivery': 'RPC submitblock after mining',
                'scope': 'One ordinary payment, one observed P2P hop, two copies of the same active block. Network-wide propagation, miner readiness and canary pickup are unmeasured.'}


def main():
    with tempfile.TemporaryDirectory(prefix='r13-relay-') as work:
        result = measure(Path(work))
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=RECEIPT.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            json.dump(result, out, indent=2, sort_keys=True, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text()) == result, 'receipt round-trip failed')
        os.replace(temp, RECEIPT)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))
    print('PASS', RECEIPT.relative_to(ROOT))


if __name__ == '__main__':
    main()
