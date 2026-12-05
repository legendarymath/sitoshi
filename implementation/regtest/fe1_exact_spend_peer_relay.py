"""Measure stock Core relay of the honest SIT-BIP-0304 R3-A transaction."""
import base64
import contextlib
import hashlib
import json
import os
import re
import runpy
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / 'specs/drafts/sit_bip_0304_r3a_core_fe1_spend.py'
DATASET = ROOT / 'benchmarks/fe1_exact_spend_peer_relay.json'
MAGIC = bytes.fromhex('fabfb5da')
POST = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def bitcoin_hash(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


def capture_fixture(directory):
    # Give each fixture daemon its own retained Core block archive. The fixture
    # still controls all transactions, consensus settings and PASS assertions.
    real_popen = subprocess.Popen
    archives = {}

    class ArchivedDaemon(real_popen):
        def __init__(self, args, *pargs, **kwargs):
            if isinstance(args, (list, tuple)) and args and Path(args[0]).name == 'bitcoind':
                argv = list(map(str, args))
                if not any(v in argv for v in ('-version', '--version', '-help')):
                    key = next((v for v in argv if v.startswith('-datadir=')), 'default')
                    if key not in archives:
                        archives[key] = directory / str(len(archives))
                        archives[key].mkdir()
                    args = [*argv, '-blocksdir=' + str(archives[key]), '-blocksxor=0']
            super().__init__(args, *pargs, **kwargs)

    sys.argv = [str(FIXTURE)]
    sys.path.insert(0, str(FIXTURE.parent))
    with patch.object(subprocess, 'Popen', ArchivedDaemon):
        runpy.run_path(str(FIXTURE), run_name='__main__')


def honest_chain(work):
    archive = work / 'archive'
    archive.mkdir()
    run = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--capture', str(archive)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    check(run.returncode == 0 and 'PASS: SIT-BIP-0304 R3-A' in run.stdout, 'R3-A fixture failed: ' + run.stdout[-1800:])
    match = re.search(r'A2: honest disclosure\+reference mined in ([0-9a-f]{12,64})', run.stdout)
    check(match, 'Missing honest A2 block identifier in fixture receipt')
    blocks = {}
    for file in sorted(archive.rglob('blk*.dat')):
        with file.open('rb') as stream:
            while True:
                prefix = stream.read(8)
                if not prefix or prefix == bytes(8):
                    break
                check(len(prefix) == 8 and prefix[:4] == MAGIC, 'Unexpected regtest block archive framing')
                size = struct.unpack('<I', prefix[4:])[0]
                check(80 < size <= 4_000_000, 'Invalid serialized block length')
                raw = stream.read(size)
                check(len(raw) == size, 'Truncated fixture archive')
                blocks[bitcoin_hash(raw[:80])] = raw
    matches = [h for h in blocks if h.startswith(match.group(1))]
    check(len(matches) == 1, 'Cannot uniquely identify A2 in retained archive')
    chain = []
    tip = matches[0]
    while tip in blocks:
        raw = blocks.pop(tip)
        chain.append((tip, raw))
        tip = raw[4:36][::-1].hex()
    return list(reversed(chain))


def wait_for(test, label, seconds=45):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        if test():
            return
        time.sleep(0.1)
    raise RuntimeError('Timed out waiting for ' + label)


class Node:
    def __init__(self, directory, p2p, rpcport):
        self.directory = directory
        self.p2p = p2p
        self.url = f'http://127.0.0.1:{rpcport}/'
        self.cookie = directory / 'regtest/.cookie'

    def rpc(self, method, *args):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        payload = json.dumps({'id': 1, 'method': method, 'params': args}).encode()
        request = urllib.request.Request(self.url, payload, {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            response = POST.open(request, timeout=30)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            result = json.load(response)
        if result.get('error'):
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def import_chain(self, chain):
        tip = self.rpc('getbestblockhash')
        for expected, raw in chain:
            if expected == tip:
                continue
            check(raw[4:36][::-1].hex() == tip, 'Fixture does not extend replay tip')
            check(self.rpc('submitblock', raw.hex()) is None, 'Core rejected fixture block ' + expected)
            tip = expected
        check(self.rpc('getbestblockhash') == tip, 'Fixture replay tip mismatch')


@contextlib.contextmanager
def running_node(work, name, accept_nonstandard, ports):
    directory = work / name
    directory.mkdir()
    p2p, rpcport = ports
    node = Node(directory, p2p, rpcport)
    args = [shutil.which('bitcoind') or 'bitcoind', '-regtest', '-server', '-listen=1', '-connect=0', '-dnsseed=0', '-fixedseeds=0', '-discover=0', '-listenonion=0', '-bind=127.0.0.1', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-persistmempool=0', '-fallbackfee=0.0002', '-printtoconsole=0', f'-port={p2p}', f'-rpcport={rpcport}', f'-datadir={directory}', f'-acceptnonstdtxn={int(accept_nonstandard)}']
    with (directory / 'startup.log').open('wb') as log:
        process = subprocess.Popen(args, stdout=log, stderr=log)
        try:
            def ready():
                if process.poll() is not None:
                    raise RuntimeError(name + ' exited: ' + (directory / 'startup.log').read_text(errors='replace')[-1500:])
                try:
                    return node.rpc('getblockchaininfo')['chain'] == 'regtest'
                except (OSError, ValueError, RuntimeError):
                    return False
            wait_for(ready, name + ' RPC')
            yield node
        finally:
            if process.poll() is None:
                try:
                    node.rpc('stop')
                except (OSError, ValueError, RuntimeError):
                    process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def ports_for_nodes(count):
    with contextlib.ExitStack() as stack:
        ports = []
        for _ in range(2 * count):
            sock = stack.enter_context(socket.socket())
            sock.bind(('127.0.0.1', 0))
            ports.append(sock.getsockname()[1])
        return list(zip(ports[::2], ports[1::2]))


def exact_a2(reader, chain):
    reader.import_chain(chain)
    block_id = chain[-1][0]
    candidates = []
    for tx in reader.rpc('getblock', block_id, 2)['tx']:
        stacks = [v.get('txinwitness', []) for v in tx['vin']]
        if len(stacks) != 2 or any(len(s) != 4 for s in stacks):
            continue
        first, second = stacks
        if not first[1] or second[1] or first[2:] != second[2:]:
            continue
        script, control = map(bytes.fromhex, first[2:])
        if len(script) == 34 and script[:1] == b'\x20' and script[-1:] == b'\xac' and len(control) == 33 and control[0] & 0xfe == 0xc4 and all(len(bytes.fromhex(s[0])) == 666 for s in stacks):
            candidates.append(tx)
    check(len(candidates) == 1, 'Expected exactly one FE-1 disclosure/reference pair in honest A2 block')
    tx = candidates[0]
    raw = reader.rpc('getrawtransaction', tx['txid'], False, block_id)
    check(bitcoin_hash(bytes.fromhex(raw)) == tx['hash'], 'Archived witness hash mismatch')
    return tx, raw


def receipt(node, txid, raw, wtxid):
    entry = node.rpc('getmempoolentry', txid)
    received = node.rpc('getrawtransaction', txid)
    check(entry['wtxid'] == wtxid and received == raw, 'Peer returned different witness bytes')
    return {'observed': True, 'wtxid': entry['wtxid'], 'serialized_bytes': len(received) // 2}


def experiment(work):
    chain = honest_chain(work)
    check(len(chain) >= 2, 'Missing funding chain')
    ports = ports_for_nodes(4)
    with running_node(work, 'reader', False, ports[0]) as reader:
        tx, raw = exact_a2(reader, chain)
    parent = chain[-2][0]
    with contextlib.ExitStack() as stack:
        policies = {'source': True, 'standard_peer': False, 'permissive_peer': True}
        nodes = {name: stack.enter_context(running_node(work, name, policy, pair)) for (name, policy), pair in zip(policies.items(), ports[1:])}
        source = nodes['source']
        for node in nodes.values():
            node.import_chain(chain[:-1])
            check(node.rpc('getbestblockhash') == parent, 'Nodes must have identical parent tips')
            for vin in tx['vin']:
                check(node.rpc('gettxout', vin['txid'], vin['vout']) is not None, 'Missing unspent funding output')
        peers = {k: v for k, v in nodes.items() if k != 'source'}
        for peer in peers.values():
            source.rpc('addnode', f'127.0.0.1:{peer.p2p}', 'onetry')
        wait_for(lambda: len([p for p in source.rpc('getpeerinfo') if p['version'] and p['relaytxes']]) == 2, 'two negotiated transaction-relay peers')
        preflight = {name: node.rpc('testmempoolaccept', [raw])[0] for name, node in nodes.items()}
        for name, row in preflight.items():
            check(row.get('txid') == tx['txid'] and row.get('wtxid') == tx['hash'], 'Preflight transaction mismatch on ' + name)
            if not row['allowed']:
                reason = (row.get('reject-reason', '') + ' ' + row.get('reject-details', '')).lower()
                check(any(s in reason for s in ('soft-fork', 'taproot', 'discourage', 'nonstandard', 'non-standard')), 'Unclassified rejection on ' + name + ': ' + reason)
        receipts = {name: {'observed': False, 'source_announced': False} for name in peers}
        if preflight['source']['allowed']:
            check(source.rpc('sendrawtransaction', raw) == tx['txid'], 'Unexpected source txid')
            for name, peer in peers.items():
                receipts[name]['source_announced'] = None  # Per-transaction inv messages are not instrumented.
                if preflight[name]['allowed']:
                    wait_for(lambda: tx['txid'] in peer.rpc('getrawmempool'), name + ' witness')
                    receipts[name] = receipt(peer, tx['txid'], raw, tx['hash'])
            # Record one final pre-mining snapshot even for a peer that declined preflight.
            for name, peer in peers.items():
                if tx['txid'] in peer.rpc('getrawmempool'):
                    receipts[name] = receipt(peer, tx['txid'], raw, tx['hash'])
        # Exercise these same links with a standard transaction after freezing the FE-1 observations.
        source.rpc('createwallet', 'relaycontrol')
        miner = source.rpc('getnewaddress', '', 'bech32')
        last = source.rpc('generatetoaddress', 101, miner)[-1]
        wait_for(lambda: all(peer.rpc('getbestblockhash') == last for peer in peers.values()), 'positive-control funding tip', 90)
        control_id = source.rpc('sendtoaddress', source.rpc('getnewaddress', '', 'bech32'), 1)
        control_raw = source.rpc('getrawtransaction', control_id)
        control_wtxid = bitcoin_hash(bytes.fromhex(control_raw))
        controls = {}
        for name, peer in peers.items():
            wait_for(lambda: control_id in peer.rpc('getrawmempool'), name + ' ordinary wallet payment')
            controls[name] = receipt(peer, control_id, control_raw, control_wtxid)
        network = source.rpc('getnetworkinfo')
        return {'schema_version': 1, 'status': 'PASS', 'core_version': network['version'], 'core_subversion': network['subversion'], 'fixture_source_sha256': hashlib.sha256(FIXTURE.read_bytes()).hexdigest(), 'benchmark_source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'honest_fixture_block': chain[-1][0], 'preflight_parent': parent, 'txid': tx['txid'], 'wtxid': tx['hash'], 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'serialized_bytes': len(raw) // 2, 'acceptnonstdtxn': policies, 'preflight': preflight, 'source_submitted': preflight['source']['allowed'], 'peer_receipts_before_control_mining': receipts, 'standard_control_txid': control_id, 'standard_control_receipts': controls, 'interpretation': 'PASS requires a validated honest fixture and successful standard-payment relay on both links. FE-1 relay is established only for a peer with an exact witness receipt. Stock Core policy is measured. R3-A supplies the independent Falcon validation. A future FE-1-aware relay policy requires its own implementation and test.'}


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--capture':
        capture_fixture(Path(sys.argv[2]))
        return
    with tempfile.TemporaryDirectory(prefix='fe1-exact-relay-') as directory:
        report = experiment(Path(directory))
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, prefix=DATASET.stem + '-', suffix='.tmp', delete=False) as stream:
        tmp = Path(stream.name)
        json.dump(report, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n')
    try:
        check(json.loads(tmp.read_text()) == report, 'Dataset round trip failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'weight_wu': report['weight_wu'], 'preflight': report['preflight'], 'fe1_peer_receipts': report['peer_receipts_before_control_mining'], 'control_receipts': report['standard_control_receipts']}, sort_keys=True))


if __name__ == '__main__':
    main()
