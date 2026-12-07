"""Measure the effect of Core's proposal RPC on first acceptance of an ordinary block.

Run from the repository root. Use --fixture-from <previous dataset> to repeat
with the archived parent chain and signed block. Every observation starts a
fresh, single-CPU regtest process and replays all ancestors through submitblock.
"""
import argparse
import contextlib
import ctypes
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import secrets
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from base64 import b64encode
from decimal import Decimal


RESULT = Path('benchmarks/honest_block_template_precheck_cpu.json')
WIDTH = 32
VALUE = 100_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class RPC:
    def __init__(self, port, password):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
        token = b64encode(('bench:' + password).encode()).decode()
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}

    def call(self, method, *params):
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        self.conn.request('POST', '/', body, self.headers)
        response = self.conn.getresponse()
        raw = response.read()
        if response.status not in (200, 500):
            raise RuntimeError(f'{method}: HTTP {response.status}')
        reply = json.loads(raw)
        if reply['error'] is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']


@contextlib.contextmanager
def node(binary, directory, wallet=False):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    password = secrets.token_hex(18)
    args = [binary, '-regtest', '-server=1', '-daemon=0', '-listen=0', '-connect=0',
            '-dnsseed=0', '-discover=0', '-listenonion=0', '-persistmempool=0',
            '-par=1', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
            f'-datadir={directory}', f'-rpcport={port}', '-rpcuser=bench', f'-rpcpassword={password}']
    if not wallet:
        args.append('-disablewallet')
    proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
    rpc = RPC(port, password)
    try:
        deadline = time.monotonic() + 30
        while True:
            try:
                rpc.call('getblockcount')
                break
            except (OSError, http.client.HTTPException, RuntimeError) as exc:
                rpc.conn.close()
                if proc.poll() is not None or time.monotonic() > deadline:
                    raise RuntimeError('isolated regtest failed to start') from exc
                time.sleep(0.05)
        yield rpc.call, proc.pid
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        rpc.conn.close()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def unsigned(inputs, outputs):
    tx = bytearray(struct.pack('<I', 2) + compact(len(inputs)))
    for txid, vout in inputs:
        tx.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + b'\xff' * 4)
    tx.extend(compact(len(outputs)))
    for value, script in outputs:
        tx.extend(struct.pack('<Q', value) + compact(len(script)) + script)
    return (tx + bytes(4)).hex()


def signed(call, inputs, outputs):
    result = call('signrawtransactionwithwallet', unsigned(inputs, outputs))
    require(result['complete'], 'wallet did not sign every input')
    return result['hex']


def make_fixture(call):
    call('createwallet', 'fixture')
    miner = call('getnewaddress', '', 'bech32')
    ancestors = call('generatetoaddress', 101, miner)
    coin = call('listunspent', 101)[0]
    source_value = int(Decimal(str(coin['amount'])) * 100_000_000)
    scripts = []
    for _ in range(WIDTH):
        address = call('getnewaddress', '', 'bech32')
        script = bytes.fromhex(call('getaddressinfo', address)['scriptPubKey'])
        require(len(script) == 22 and script[:2] == b'\x00\x14', 'expected a native P2WPKH output')
        scripts.append(script)
    require(len(set(scripts)) == WIDTH, 'wallet repeated a source key')
    funding_outputs = [(VALUE, script) for _ in range(WIDTH) for script in scripts]
    change = source_value - len(funding_outputs) * VALUE - 50_000
    require(change > 0, 'insufficient mature fixture funds')
    funding_outputs.append((change, bytes.fromhex(call('getaddressinfo', miner)['scriptPubKey'])))
    funding = signed(call, [(coin['txid'], coin['vout'])], funding_outputs)
    funding_id = call('decoderawtransaction', funding)['txid']
    ancestors.append(call('generateblock', miner, [funding])['hash'])
    payments = []
    for row in range(WIDTH):
        inputs = [(funding_id, row * WIDTH + col) for col in range(WIDTH)]
        half = WIDTH * VALUE // 2
        outputs = [(half, scripts[row]), (half - 1000, scripts[(row + 1) % WIDTH])]
        payments.append(signed(call, inputs, outputs))
    block = call('generateblock', miner, payments, False)
    require(call('getbestblockhash') == ancestors[-1], 'builder unexpectedly activated the measured block')
    return {'ancestor_hex': [call('getblock', h, 0) for h in ancestors], 'block_hex': block['hex'],
            'parent': ancestors[-1], 'block_id': block['hash']}


def validate_fixture(fixture):
    parent = None
    stream = hashlib.sha256()
    for raw in fixture['ancestor_hex'] + [fixture['block_hex']]:
        block = bytes.fromhex(raw)
        require(len(block) > 80, 'short block')
        prev = block[4:36][::-1].hex()
        if parent is not None:
            require(prev == parent, 'fixture header chain is discontinuous')
        parent = hashlib.sha256(hashlib.sha256(block[:80]).digest()).digest()[::-1].hex()
        stream.update(struct.pack('<I', len(block)))
        stream.update(block)
    require(parent == fixture['block_id'], 'target block ID mismatch')
    target = bytes.fromhex(fixture['block_hex'])
    require(target[4:36][::-1].hex() == fixture['parent'], 'target parent mismatch')
    return {'block_sha256': sha(target), 'block_bytes': len(target), 'bundle_sha256': stream.hexdigest()}


def process_clock(pid):
    get_clock = ctypes.CDLL(None).clock_getcpuclockid
    get_clock.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    get_clock.restype = ctypes.c_int
    clock_id = ctypes.c_int()
    err = get_clock(pid, ctypes.byref(clock_id))
    if err:
        raise OSError(err, os.strerror(err))
    return clock_id.value


def timed(call, clock, method, *params):
    start = time.clock_gettime_ns(clock)
    wall = time.perf_counter_ns()
    result = call(method, *params)
    elapsed = time.perf_counter_ns() - wall
    cpu = time.clock_gettime_ns(clock) - start
    require(result is None, f'{method} rejected the block: {result!r}')
    require(cpu > 0 and elapsed > 0, 'clock failed to advance')
    return {'daemon_cpu_ns': cpu, 'rpc_elapsed_ns': elapsed}


def check_payments(block):
    payments = block['tx'][1:]
    require(len(payments) == WIDTH, 'unexpected payment count')
    outpoints = set()
    keys = set()
    for tx in payments:
        require(len(tx['vin']) == WIDTH and len(tx['vout']) == 2, 'unexpected payment shape')
        for vin in tx['vin']:
            witness = vin['txinwitness']
            require(len(witness) == 2 and len(bytes.fromhex(witness[1])) == 33 and
                    vin['scriptSig']['hex'] == '', 'unexpected payment witness')
            outpoints.add((vin['txid'], vin['vout']))
            keys.add(witness[1])
    require(len(outpoints) == WIDTH * WIDTH and len(keys) == WIDTH, 'unexpected funding/key distribution')
    return {'weight_WU': block['weight'], 'signed_inputs': len(outpoints), 'distinct_payment_keys': len(keys)}


def observe(call, pid, fixture, precheck, cpu):
    require(os.sched_getaffinity(pid) == {cpu}, 'daemon did not inherit CPU affinity')
    require(call('getblockcount') == 0, 'expected fresh genesis tip')
    for raw in fixture['ancestor_hex']:
        require(call('submitblock', raw) is None, 'parent replay failed')
    parent = fixture['parent']
    target = fixture['block_hex']
    require(call('getbestblockhash') == parent and call('getrawmempool') == [], 'wrong initial state')
    clock = process_clock(pid)
    proposal = None
    if precheck:
        proposal = timed(call, clock, 'getblocktemplate', {'mode': 'proposal', 'rules': ['segwit'], 'data': target})
    require(call('getbestblockhash') == parent and call('getrawmempool') == [], 'precheck changed tip or mempool')
    acceptance = timed(call, clock, 'submitblock', target)
    require(call('getbestblockhash') == fixture['block_id'], 'first submission failed to activate target')
    require(call('getblock', fixture['block_id'], 0) == target, 'activated bytes differ')
    block = call('getblock', fixture['block_id'], 2)
    return {'proposal': proposal, 'acceptance': acceptance, 'block': check_payments(block),
            'core_version': call('getnetworkinfo')['version'],
            'total_daemon_cpu_ns': acceptance['daemon_cpu_ns'] + (proposal['daemon_cpu_ns'] if proposal else 0)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fixture-from', type=Path)
    parser.add_argument('--output', type=Path, default=RESULT)
    args = parser.parse_args()
    if args.fixture_from:
        require(args.output.resolve() != args.fixture_from.resolve(), 'choose a separate output for replay')
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind missing from PATH')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if args.fixture_from:
        fixture = json.loads(args.fixture_from.read_text())['fixture']
    else:
        with tempfile.TemporaryDirectory() as directory, node(binary, directory, wallet=True) as (call, _):
            fixture = make_fixture(call)
    identity = validate_fixture(fixture)
    pairs = []
    for index in range(4):
        order = ['direct', 'prechecked'] if index % 2 == 0 else ['prechecked', 'direct']
        pair = {'order': order}
        for mode in order:
            with tempfile.TemporaryDirectory() as directory, node(binary, directory) as (call, pid):
                pair[mode] = observe(call, pid, fixture, mode == 'prechecked', cpu)
        direct, checked = pair['direct'], pair['prechecked']
        require(direct['proposal'] is None and checked['proposal'] is not None, 'incorrect treatment')
        require(direct['block'] == checked['block'] and direct['core_version'] == checked['core_version'], 'unmatched pair')
        baseline = direct['acceptance']['daemon_cpu_ns']
        pair['prechecked_over_direct_acceptance_cpu'] = checked['acceptance']['daemon_cpu_ns'] / baseline
        pair['prechecked_over_direct_total_cpu'] = checked['total_daemon_cpu_ns'] / baseline
        pairs.append(pair)
    summary = {k: statistics.median(p[k] for p in pairs) for k in
               ('prechecked_over_direct_acceptance_cpu', 'prechecked_over_direct_total_cpu')}
    summary['pairs_with_lower_acceptance_cpu_after_precheck'] = sum(p['prechecked_over_direct_acceptance_cpu'] < 1 for p in pairs)
    dataset = {'schema': 1, 'status': 'passed', 'identity': identity, 'fixture': fixture, 'pairs': pairs,
               'median_of_paired_ratios': {k: v for k, v in summary.items() if k.startswith('prechecked_')},
               'pairs_with_lower_acceptance_cpu_after_precheck': summary['pairs_with_lower_acceptance_cpu_after_precheck'],
               'host': {'architecture': platform.machine(), 'kernel': platform.release(), 'logical_cpu': cpu,
                        'bitcoind_sha256': sha(Path(binary).read_bytes()), 'script_verification_threads_setting': 1},
               'scope': 'Stock Core ordinary P2WPKH on a warm parent. CPU covers the whole daemon during each RPC. Total adds the two measured RPC intervals in the prechecked arm. The experiment does not attribute a difference to a particular cache or measure any T-005 candidate.'}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=args.output.parent, delete=False) as tmp:
        tmp_path = Path(tmp.name)
        try:
            json.dump(dataset, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise
    try:
        tmp_path.replace(args.output)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'passed', 'dataset': str(args.output), **identity,
                      **pairs[0]['direct']['block'], 'first_acceptances': len(pairs) * 2, **summary}))


if __name__ == '__main__':
    main()
