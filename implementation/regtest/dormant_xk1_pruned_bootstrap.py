"""Measure which Taproot output first-exposure heights survive Core pruning."""
import argparse
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.parse import quote


CHECKPOINT = 768
TIP = 1100
LABELS = ('spent_early', 'live_early', 'spent_then_reused', 'first_seen_late')
SCRIPT = 'implementation/regtest/dormant_xk1_pruned_bootstrap.py'
OUTPUT = 'benchmarks/dormant_xk1_pruned_bootstrap.json'
VERIFY = f'python3 {SCRIPT} --output {OUTPUT}'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identifier(script):
    key = bytes.fromhex(script)[2:]
    return hashlib.new('ripemd160', hashlib.sha256(key).digest()).hexdigest()


class RpcError(RuntimeError):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.process = None
        self.cookie = directory / 'regtest' / '.cookie'

    def batch(self, method, argument_rows, wallet=False):
        if not argument_rows:
            return []
        calls = [{'jsonrpc': '1.0', 'id': i, 'method': method, 'params': args}
                 for i, args in enumerate(argument_rows)]
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            connection.request('POST', '/wallet/' + quote('bench') if wallet else '/',
                               json.dumps(calls), {'Authorization': 'Basic ' + auth,
                               'Content-Type': 'application/json'})
            response = connection.getresponse()
            payload = response.read()
            require(response.status == 200, f'{method}: HTTP {response.status}: {payload[:250]!r}')
        finally:
            connection.close()
        replies = json.loads(payload)
        indexed = {item['id']: item for item in replies}
        require(len(replies) == len(calls) and set(indexed) == set(range(len(calls))),
                f'{method}: incomplete batch')
        results = []
        for i in range(len(calls)):
            reply = indexed[i]
            if reply['error'] is not None:
                raise RpcError(reply['error'])
            results.append(reply['result'])
        return results

    def rpc(self, method, *args, wallet=False):
        return self.batch(method, [list(args)], wallet)[0]

    def start(self):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind must be on PATH or set in BITCOIND')
        self.process = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0',
            '-connect=0', '-dnsseed=0', '-discover=0', '-prune=1', '-fastprune=1',
            '-printtoconsole=0', f'-datadir={self.directory}', f'-rpcport={self.port}'],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'private regtest node exited during startup')
            try:
                self.rpc('getblockcount')
                return
            except (OSError, RpcError, http.client.HTTPException):
                time.sleep(0.1)
        raise RuntimeError('private regtest startup timed out')

    def stop(self):
        if self.process is None or self.process.poll() is not None:
            return
        try:
            self.rpc('stop')
            self.process.wait(timeout=45)
        finally:
            if self.process.poll() is None:
                self.process.kill()
                self.process.wait()


def replay(node, first, last, initial=None):
    heights = dict(initial or {})
    blocks_read = 0
    for start in range(first, last + 1, 32):
        span = range(start, min(start + 32, last + 1))
        hashes = node.batch('getblockhash', [[h] for h in span])
        blocks = node.batch('getblock', [[value, 2] for value in hashes])
        for height, block_hash, block in zip(span, hashes, blocks):
            require((block['height'], block['hash']) == (height, block_hash), 'wrong replay block')
            blocks_read += 1
            for tx in block['tx']:
                for out in tx['vout']:
                    script = out['scriptPubKey']['hex']
                    if len(script) == 68 and script.startswith('5120'):
                        heights.setdefault(identifier(script), height)
    return heights, blocks_read


def prepare(node):
    node.rpc('createwallet', 'bench')
    addresses = {name: node.rpc('getnewaddress', name, 'bech32m', wallet=True) for name in LABELS}
    scripts = {name: node.rpc('getaddressinfo', addr, wallet=True)['scriptPubKey']
               for name, addr in addresses.items()}
    require(len(set(scripts.values())) == len(LABELS), 'duplicate fixture keys')
    filler = node.rpc('getnewaddress', 'filler', 'bech32', wallet=True)
    early_hashes = {}
    for name in LABELS[:3]:
        early_hashes[name] = node.rpc('generatetoaddress', 1, addresses[name])[0]
    node.rpc('generatetoaddress', 100, filler)
    inputs = []
    for name in ('spent_early', 'spent_then_reused'):
        coinbase = node.rpc('getblock', early_hashes[name], 2)['tx'][0]
        matches = [out for out in coinbase['vout'] if out['scriptPubKey']['hex'] == scripts[name]]
        require(len(matches) == 1 and matches[0]['value'] == 50, 'unexpected coinbase payment')
        inputs.append({'txid': coinbase['txid'], 'vout': matches[0]['n']})
    raw = node.rpc('createrawtransaction', inputs, [{filler: '99.99990000'}])
    signed = node.rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'wallet could not sign the two matured coinbase inputs')
    txid = node.rpc('sendrawtransaction', signed['hex'])
    spend_block = node.rpc('generatetoaddress', 1, filler)[0]
    require(txid in node.rpc('getblock', spend_block, 1)['tx'], 'early spend missing from block')
    node.rpc('generatetoaddress', 900 - node.rpc('getblockcount'), filler)
    node.rpc('generatetoaddress', 1, addresses['spent_then_reused'])
    node.rpc('generatetoaddress', 1, addresses['first_seen_late'])
    node.rpc('generatetoaddress', TIP - node.rpc('getblockcount'), filler)
    return addresses, {name: identifier(script) for name, script in scripts.items()}, early_hashes


def labelled(index, keys):
    return {name: index.get(key) for name, key in keys.items()}


def run(directory):
    node = Node(directory)
    try:
        node.start()
        version = node.rpc('getnetworkinfo')['subversion']
        addresses, keys, early_hashes = prepare(node)
        tip_hash = node.rpc('getbestblockhash')
        full, full_reads = replay(node, 1, TIP)
        expected = dict(zip(LABELS, (1, 2, 3, 902)))
        require(labelled(full, keys) == expected and len(full) == len(keys), 'full replay disagrees with mined fixture')
        prefix, prefix_reads = replay(node, 1, CHECKPOINT)
        checkpoint = {'height': CHECKPOINT, 'hash': node.rpc('getblockhash', CHECKPOINT), 'first': prefix}
        path = directory / 'local-exposure-checkpoint.json'
        path.write_text(json.dumps(checkpoint, sort_keys=True), encoding='utf-8')
        node.rpc('pruneblockchain', CHECKPOINT)
        node.stop()
        node.start()
        info = node.rpc('getblockchaininfo')
        floor = info['pruneheight']
        require(info['pruned'] and info['blocks'] == TIP and info['bestblockhash'] == tip_hash, 'chain changed across restart')
        require(3 < floor <= CHECKPOINT + 1, f'unexpected retained block range starting at {floor}')
        try:
            node.rpc('getblock', early_hashes['spent_early'], 2)
        except RpcError as exc:
            require('prun' in str(exc).lower(), f'unexpected old-block failure: {exc}')
            old_block_error = {'code': exc.code, 'message': str(exc)}
        else:
            raise RuntimeError('pruned early exposure block is still readable')
        cold, cold_reads = replay(node, floor, TIP)
        restored = json.loads(path.read_text(encoding='utf-8'))
        require(restored['height'] == CHECKPOINT and restored['hash'] == node.rpc('getblockhash', CHECKPOINT), 'checkpoint anchor mismatch')
        warm, warm_reads = replay(node, restored['height'] + 1, TIP, restored['first'])
        scan = node.rpc('scantxoutset', 'start', [f'addr({addr})' for addr in addresses.values()])
        require(scan['success'] and scan['bestblock'] == tip_hash, 'UTXO scan incomplete or on wrong tip')
        unspent = {}
        for out in scan['unspents']:
            key = identifier(out['scriptPubKey'])
            unspent[key] = min(unspent.get(key, out['height']), out['height'])
        require(labelled(cold, keys) == dict(zip(LABELS, (None, None, 901, 902))), 'retained-block history mismatch')
        require(labelled(unspent, keys) == dict(zip(LABELS, (None, 2, 901, 902))), 'UTXO history mismatch')
        require(warm == full, 'checkpoint replay disagrees with full historical replay')
        methods = {'full_blocks': full, 'retained_blocks': cold, 'current_utxos': unspent, 'checkpoint_plus_blocks': warm}
        rows = {method: labelled(index, keys) for method, index in methods.items()}
        return {'schema': 'sitoshi/xk1-pruned-bootstrap/1', 'result': 'PASS', 'core': version,
                'tip_height': TIP, 'tip_hash': tip_hash, 'first_retained_height': floor,
                'checkpoint_height': CHECKPOINT, 'checkpoint_hash': restored['hash'],
                'pruned_block_rpc_error': old_block_error, 'reported_heights': rows,
                'exact_first_heights': {method: sum(row[name] == expected[name] for name in LABELS) for method, row in rows.items()},
                'blocks_read': {'full': full_reads, 'checkpoint_build': prefix_reads, 'retained': cold_reads, 'after_checkpoint': warm_reads},
                'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY,
                'scope': 'One isolated manual-prune regtest with small block files. The index covers x-only keys published in Taproot outputs. The UTXO scan receives all four addresses in advance. The checkpoint is built locally from validated blocks before pruning. Its block hash checks branch identity. Authenticating index contents from an external provider would require separate evidence.'}
    finally:
        node.stop()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-xk1-prune-') as temp:
        result = run(Path(temp))
    report = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as stage:
            stage.write(report)
        os.replace(stage.name, args.output)
    print(report, end='')


if __name__ == '__main__':
    main()
