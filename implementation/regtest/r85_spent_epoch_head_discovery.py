"""Measure the Bitcoin Core discovery stage of SIT-BIP-0413 R8.5 recovery.

Core wallet Taproot addresses stand in for already-derived R8.5 scripts. The
filter and UTXO RPCs see the scriptPubKeys. This fixture does not implement the
OTS signer, epoch KDF, recovery leaf, or replacement-signer safety model.
"""
import base64
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


HEADS = 4
GAP = 20
STRIDE = 32
ROUNDS = 5
DATASET = Path('benchmarks/r85_spent_epoch_head_discovery.json')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Node:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.url = 'http://127.0.0.1:' + str(port)

    def call(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        url = self.url + ('/wallet/' + wallet if wallet else '/')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'r85', 'method': method, 'params': params}).encode()
        req = Request(url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=45) as response:
                reply = json.load(response)
        except HTTPError as err:
            raise RuntimeError(f'{method}: {err.read().decode()}') from err
        require(reply['error'] is None, f'{method}: {reply.get("error")}')
        return reply['result']


def start_node(directory):
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind missing from PATH')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    node = Node(directory, port)
    # The fresh chain has no fee samples when the miner funds the first head.
    proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
                             '-blockfilterindex=basic', '-fallbackfee=0.0001', '-printtoconsole=0',
                             f'-datadir={directory}', f'-rpcport={port}'])
    try:
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            require(proc.poll() is None, 'private regtest node exited during startup')
            try:
                node.call('getblockcount')
                return node, proc
            except (OSError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('private regtest startup timed out')
    except BaseException:
        if proc.poll() is None:
            proc.terminate()
        proc.wait(timeout=15)
        raise


def build_fixture(node):
    rpc = node.call
    for name in ('miner', 'owner'):
        rpc('createwallet', name)
    mining_address = rpc('getnewaddress', '', 'bech32', wallet='miner')

    def mine(count=1):
        return rpc('generatetoaddress', count, mining_address)[-1]

    mine(101)
    backup = rpc('getblockcount')
    descriptors = rpc('listdescriptors', wallet='owner')['descriptors']
    external = [d['desc'] for d in descriptors if d['active'] and not d.get('internal', False) and d['desc'].startswith('tr(')]
    require(len(external) == 1, 'expected one active external Taproot descriptor')
    # The flat index only assigns unique wallet-owned scripts to fixture slots.
    addresses = rpc('deriveaddresses', external[0], [0, 16 * STRIDE - 1])

    def address(height, index):
        return addresses[(height - backup - 1) * STRIDE + index]

    def fund(height, index):
        dest = address(height, index)
        txid = rpc('sendtoaddress', dest, 0.5, wallet='miner')
        block = rpc('getblock', mine(), 2)
        tx = next(tx for tx in block['tx'] if tx['txid'] == txid)
        outputs = [v['n'] for v in tx['vout'] if v['scriptPubKey'].get('address') == dest]
        require(len(outputs) == 1, 'funding output ambiguous')
        return txid, outputs[0]

    mine(2)
    retired = rpc('getblockcount')
    mine()
    spent = fund(retired, 0)
    # A separate transaction in a separate block creates the surviving tail.
    old_tail = fund(retired, 17)
    sink = rpc('getnewaddress', '', 'bech32', wallet='miner')
    raw = rpc('createrawtransaction', [{'txid': spent[0], 'vout': spent[1]}], [{sink: 0.4999}])
    signed = rpc('signrawtransactionwithwallet', raw, wallet='owner')
    require(signed['complete'], 'owner could not sign fixture head spend')
    rpc('sendrawtransaction', signed['hex'])
    mine()
    mine(2)
    active = rpc('getblockcount')
    mine()
    live_head = fund(active, 0)
    live_tail = fund(active, 7)
    mine(2)
    tip = rpc('getblockcount')
    require(tip - backup <= 16, 'candidate range exceeds derived addresses')
    require(rpc('gettxout', *spent) is None, 'head still unspent')
    expected = {old_tail, live_head, live_tail}
    for point in expected:
        require(rpc('gettxout', *point) is not None, 'funded survivor missing')
    candidates = {h: [address(h, i) for i in range(STRIDE)] for h in range(backup + 1, tip + 1)}
    return backup, tip, retired, active, candidates, expected, old_tail


def wait_for_index(node, tip):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        entries = node.call('getindexinfo').values()
        if any(v['synced'] and v['best_block_height'] == tip for v in entries):
            # Confirm the historical filter itself is available at the fixed tip.
            node.call('getblockfilter', node.call('getblockhash', tip), 'basic')
            return
        time.sleep(0.1)
    raise RuntimeError('basic filter index did not reach fixture tip')


def descriptors(addresses):
    return [f'addr({a})' for a in addresses]


def scan_utxos(node, addresses, best):
    answer = node.call('scantxoutset', 'start', descriptors(addresses))
    require(answer['success'] and answer['bestblock'] == best, 'UTXO scan incomplete or tip changed')
    return answer['unspents']


def run(node):
    backup, tip, retired, active, candidates, expected, old_tail = build_fixture(node)
    wait_for_index(node, tip)
    best = node.call('getbestblockhash')
    heads = {a: h for h, group in candidates.items() for a in group[:HEADS]}
    # scantxoutset returns script hex. Resolve those scripts outside timing.
    by_script = {node.call('validateaddress', a)['scriptPubKey']: h for a, h in heads.items()}
    require(len(by_script) == len(heads), 'fixture head scripts collide')

    def discover(mode):
        begin = time.perf_counter_ns()
        blocks_read = 0
        if mode == 'utxo_heads':
            epochs = {by_script[u['scriptPubKey']] for u in scan_utxos(node, heads, best)}
        else:
            hits = node.call('scanblocks', 'start', descriptors(heads), backup + 1, tip, 'basic')
            require(hits['completed'] and hits['from_height'] == backup + 1 and hits['to_height'] == tip,
                    'historical scan did not cover requested interval')
            epochs = set()
            for blockhash in hits['relevant_blocks']:
                block = node.call('getblock', blockhash, 2)
                blocks_read += 1
                for tx in block['tx']:
                    for output in tx['vout']:
                        h = by_script.get(output['scriptPubKey']['hex'])
                        if h is not None and block['height'] > h:
                            epochs.add(h)
        found = time.perf_counter_ns()
        # Both funded epochs have an index-0 receipt. Looking ahead through
        # index 20 covers this fixture's gap, including indices 7 and 17.
        tail_addresses = [a for h in sorted(epochs) for a in candidates[h][:GAP + 1]]
        coins = scan_utxos(node, tail_addresses, best) if tail_addresses else []
        points = {(u['txid'], u['vout']) for u in coins}
        end = time.perf_counter_ns()
        return epochs, points, {'mode': mode, 'head_scan_ms': (found - begin) / 1e6,
                                'full_scan_ms': (end - begin) / 1e6, 'candidate_blocks_read': blocks_read,
                                'epochs_found': sorted(epochs), 'unspent_outpoints_found': len(points),
                                'index_17_found': old_tail in points}

    rows = []
    for i in range(ROUNDS):
        order = ('utxo_heads', 'historical_heads')
        for mode in (order if i % 2 == 0 else order[::-1]):
            epochs, points, row = discover(mode)
            historical = mode == 'historical_heads'
            require(epochs == ({active, retired} if historical else {active}), f'{mode}: incorrect epoch set')
            require(points == (expected if historical else expected - {old_tail}), f'{mode}: incorrect outpoints')
            rows.append(dict(row, round=i + 1))
    require(node.call('getbestblockhash') == best, 'tip moved during timings')
    medians = {mode: statistics.median(r['full_scan_ms'] for r in rows if r['mode'] == mode)
               for mode in ('utxo_heads', 'historical_heads')}
    return {'status': 'PASS', 'proposal': 'SIT-BIP-0413 R8.5', 'core': node.call('getnetworkinfo')['subversion'],
            'machine': platform.machine(), 'backup_height': backup, 'tip_height': tip, 'tip_hash': best,
            'candidate_epochs': len(candidates), 'candidate_head_scripts': len(heads), 'head_count': HEADS,
            'gap': GAP, 'spent_head_epoch': retired, 'live_head_epoch': active,
            'expected_surviving_outpoints': sorted(expected), 'index_17_outpoint': old_tail,
            'median_full_scan_ms': medians, 'samples': rows,
            'scope': 'Warm local regtest, basic filters and full blocks available. Wall time includes loopback RPC, exact block inspection and UTXO lookup. Address derivation is outside timing. Both funded epochs have a historical index-0 receipt. No signer, seed derivation, or recovery-leaf spend is tested.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-r85-discovery-') as directory:
        node, proc = start_node(Path(directory))
        try:
            result = run(node)
        finally:
            if proc.poll() is None:
                try:
                    node.call('stop')
                finally:
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        json.dump(result, output, indent=2, sort_keys=True, allow_nan=False)
        output.write('\n')
    os.replace(output.name, DATASET)
    print(json.dumps({'status': result['status'], 'dataset': str(DATASET), 'core': result['core'],
                      'median_full_scan_ms': result['median_full_scan_ms'], 'first_pair': result['samples'][:2]}))


if __name__ == '__main__':
    main()
