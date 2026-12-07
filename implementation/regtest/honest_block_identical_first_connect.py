"""Measure repeatability of first connection of one ordinary signed regtest block.

Run from the repository with Python 3.12 and a wallet-enabled bitcoind on PATH.
All Bitcoin data directories and keys are generated for this run. The published
JSON contains the block identities, host and binary provenance, and raw samples.
"""
import base64
import ctypes
import hashlib
import http.client
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


GROUPS = 56
WIDTH = 256
KEYS = 32
PAIRS = 4
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sit_bip_0002_identical_honest_first_connect.json'


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


class RPCError(Exception):
    def __init__(self, error):
        super().__init__(str(error))
        self.code = error['code']


class Node:
    def __init__(self, path, port, proc):
        self.path = path
        self.port = port
        self.proc = proc
        self.authorization = None

    def call(self, method, *args, wallet=False):
        if self.authorization is None:
            cookie = (self.path / 'regtest' / '.cookie').read_bytes().strip()
            self.authorization = 'Basic ' + base64.b64encode(cookie).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            request = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args})
            conn.request('POST', '/wallet/bench' if wallet else '/', request, {'Authorization': self.authorization, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if reply.get('error') is not None:
            raise RPCError(reply['error'])
        return reply['result']


@contextmanager
def node(binary, path, cpu, wallet=False):
    path.mkdir(parents=True, exist_ok=True)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    cmd = [binary, '-regtest', '-server=1', '-networkactive=0', '-listen=0', '-listenonion=0', '-dnsseed=0', '-persistmempool=0', '-assumevalid=0', '-par=1', '-printtoconsole=0', '-nosettings', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={path}']
    if not wallet:
        cmd.append('-disablewallet=1')
    with (path / 'startup.log').open('wb') as log:
        proc = subprocess.Popen(cmd, stdout=log, stderr=log, preexec_fn=lambda: os.sched_setaffinity(0, {cpu}))
        client = Node(path, port, proc)
        ready = False
        try:
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    raise RuntimeError((path / 'startup.log').read_text(errors='replace')[-3000:])
                try:
                    chain = client.call('getblockchaininfo')
                except (FileNotFoundError, ConnectionError, http.client.RemoteDisconnected):
                    time.sleep(0.05)
                    continue
                except RPCError as exc:
                    if exc.code != -28:
                        raise
                    time.sleep(0.05)
                    continue
                require(chain['chain'] == 'regtest', 'unexpected network')
                ready = True
                break
            require(ready, 'node startup timed out')
            require(os.sched_getaffinity(proc.pid) == {cpu}, 'bitcoind affinity mismatch')
            yield client
        finally:
            if proc.poll() is None:
                try:
                    if ready:
                        client.call('stop')
                    else:
                        proc.terminate()
                finally:
                    try:
                        proc.wait(timeout=25)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def unsigned(inputs, outputs):
    tx = bytearray(struct.pack('<I', 2) + compact(len(inputs)))
    for txid, index in inputs:
        tx.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00\xff\xff\xff\xff')
    tx.extend(compact(len(outputs)))
    for sats, script in outputs:
        tx.extend(struct.pack('<Q', sats) + compact(len(script)) + script)
    tx.extend(bytes(4))
    return tx.hex()


def sign(n, inputs, outputs):
    result = n.call('signrawtransactionwithwallet', unsigned(inputs, outputs), wallet=True)
    require(result['complete'], 'wallet produced an incomplete transaction')
    return result['hex']


def fresh_script(n):
    addr = n.call('getnewaddress', '', 'bech32', wallet=True)
    script = bytes.fromhex(n.call('getaddressinfo', addr, wallet=True)['scriptPubKey'])
    require(len(script) == 22 and script[:2] == b'\x00\x14', 'expected native P2WPKH')
    return addr, script


def prepare(n):
    n.call('createwallet', 'bench')
    payout, pay_script = fresh_script(n)
    keys = [fresh_script(n)[1] for _ in range(KEYS)]
    require(len(set(keys)) == KEYS, 'duplicate funding key')
    mined = n.call('generatetoaddress', GROUPS + 100, payout)
    funding = []
    values = []
    for block_hash in mined[:GROUPS]:
        coin = n.call('getblock', block_hash, 2)['tx'][0]
        out, = [o for o in coin['vout'] if o['scriptPubKey']['hex'] == pay_script.hex()]
        sats = int(Decimal(str(out['value'])) * 100_000_000)
        per_output = (sats - 25_000) // WIDTH
        values.append(per_output)
        outputs = [(per_output, keys[i % KEYS]) for i in range(WIDTH)]
        funding.append(sign(n, [(coin['txid'], out['n'])], outputs))
    parent = n.call('generateblock', payout, funding)['hash']
    funding_ids = n.call('getblock', parent, 1)['tx'][1:]
    require(funding_ids == [n.call('decoderawtransaction', tx)['txid'] for tx in funding], 'funding order mismatch')
    signed, txids, observed_keys = [], [], set()
    tx_weight = 0
    for txid, value in zip(funding_ids, values, strict=True):
        inputs = [(txid, i) for i in range(WIDTH)]
        raw = sign(n, inputs, [(value * WIDTH - 50_000, pay_script)])
        tx = n.call('decoderawtransaction', raw)
        require([(v['txid'], v['vout']) for v in tx['vin']] == inputs, 'unexpected spend inputs')
        for vin in tx['vin']:
            witness = vin['txinwitness']
            require(len(witness) == 2 and len(bytes.fromhex(witness[1])) == 33, 'unexpected witness')
            observed_keys.add(witness[1])
        tx_weight += tx['weight']
        signed.append(raw)
        txids.append(tx['txid'])
    require(len(observed_keys) == KEYS and len(set(txids)) == GROUPS, 'fixture diversity mismatch')
    return payout, parent, signed, txids, tx_weight


def copy_parent(source, dest):
    for name in ('blocks', 'chainstate'):
        shutil.copytree(source / 'regtest' / name, dest / 'regtest' / name)


def process_cpu_clock_id(pid):
    """Get the Linux CPU clock that accounts for all threads in the process."""
    clock_getcpuclockid = ctypes.CDLL(None).clock_getcpuclockid
    clock_getcpuclockid.argtypes = (ctypes.c_int, ctypes.POINTER(ctypes.c_int))
    clock_getcpuclockid.restype = ctypes.c_int
    clock_id = ctypes.c_int()
    error = clock_getcpuclockid(pid, ctypes.byref(clock_id))
    if error:
        raise OSError(error, f'clock_getcpuclockid({pid}): {os.strerror(error)}')
    return clock_id.value


def measure(n, parent, block_hash, raw):
    before = n.call('getbestblockhash')
    require(before == parent and n.call('getrawmempool') == [], 'unexpected starting state')
    try:
        n.call('getblockheader', block_hash)
    except RPCError as exc:
        require(exc.code == -5, 'unexpected header lookup failure')
    else:
        raise RuntimeError('timing node already knows the test block')
    clock = process_cpu_clock_id(n.proc.pid)
    wall_start = time.monotonic_ns()
    cpu_start = time.clock_gettime_ns(clock)
    result = n.call('submitblock', raw)
    cpu_ns = time.clock_gettime_ns(clock) - cpu_start
    wall_ns = time.monotonic_ns() - wall_start
    after = n.call('getbestblockhash')
    require(result is None and after == block_hash, 'first connection failed')
    require(n.call('getblock', after, 0) == raw, 'accepted serialization mismatch')
    require(cpu_ns > 0 and wall_ns > 0, 'timer failed')
    return {'parent': before, 'accepted_tip': after, 'submitblock_result': result, 'process_cpu_ns': cpu_ns, 'wall_ns': wall_ns}


def publish(record):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    body = (json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        path = Path(out.name)
    try:
        path.write_bytes(body)
        require(json.loads(path.read_bytes()) == record, 'dataset round-trip failed')
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(body).hexdigest(), 'block_weight_wu': record['block_weight_wu'], 'signed_inputs': GROUPS * WIDTH, 'identical_block_spread': record['identical_block_spread']}))


def main():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    with open(binary, 'rb') as executable:
        binary_sha = hashlib.file_digest(executable, 'sha256').hexdigest()
    cpu = min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory(prefix='sitoshi-first-connect-') as temporary:
        work = Path(temporary)
        source = work / 'funded-parent'
        with node(binary, source, cpu, wallet=True) as builder:
            payout, parent, signed, txids, tx_weight = prepare(builder)
            core = builder.call('getnetworkinfo')['subversion']
        # The source node has shut down cleanly and never receives the test block.
        maker = work / 'maker'
        copy_parent(source, maker)
        with node(binary, maker, cpu) as assembler:
            block_hash = assembler.call('generateblock', payout, signed)['hash']
            header = assembler.call('getblock', block_hash, 1)
            raw = assembler.call('getblock', block_hash, 0)
        require(header['previousblockhash'] == parent and header['tx'][1:] == txids, 'wrong block contents')
        require(tx_weight < header['weight'] <= 4_000_000, 'invalid weight accounting')
        require(header['size'] * 1 + header['strippedsize'] * 3 == header['weight'], 'BIP141 weight mismatch')
        require(len(raw) == 2 * header['size'], 'serialized block length mismatch')
        rows = []
        for pair in range(PAIRS):
            order = ['A', 'B'] if pair % 2 == 0 else ['B', 'A']
            samples = {}
            for label in order:
                with tempfile.TemporaryDirectory(dir=work) as replica:
                    dest = Path(replica)
                    copy_parent(source, dest)
                    with node(binary, dest, cpu) as receiver:
                        samples[label] = measure(receiver, parent, block_hash, raw)
            a, b = (samples[k]['process_cpu_ns'] for k in ('A', 'B'))
            rows.append({'pair': pair + 1, 'order': order, 'samples': samples, 'a_over_b': a / b, 'larger_over_smaller': max(a, b) / min(a, b), 'above_six_fifths': 5 * max(a, b) > 6 * min(a, b)})
    spread = [row['larger_over_smaller'] for row in rows]
    cpu_models = [line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')]
    publish({'experiment': 'identical honest block first-connection repeatability', 'core': core, 'binary_sha256': binary_sha, 'kernel': platform.release(), 'machine': platform.machine(), 'cpu_model': cpu_models[0] if cpu_models else None, 'pinned_cpu': cpu, 'script_check_threads_arg': 1, 'parent': parent, 'block_hash': block_hash, 'serialized_block_sha256': hashlib.sha256(bytes.fromhex(raw)).hexdigest(), 'block_weight_wu': header['weight'], 'block_bytes': header['size'], 'stripped_block_bytes': header['strippedsize'], 'sweep_weight_wu': tx_weight, 'sweep_txids': txids, 'inputs_per_sweep': WIDTH, 'distinct_spending_keys': KEYS, 'pairs': rows, 'identical_block_spread': {'median_larger_over_smaller': statistics.median(spread), 'maximum_larger_over_smaller': max(spread), 'pairs_above_1_20': sum(row['above_six_fifths'] for row in rows)}, 'scope': 'Stock Core process CPU across submitblock RPC, including decoding, validation, activation and concurrent node work. Each process starts from a clean copy of the same parent with an empty mempool. OS page cache is uncontrolled. The symmetric spread is descriptive for this honest block. The R6.5 candidate comparison requires separate measurements.'})


if __name__ == '__main__':
    main()
