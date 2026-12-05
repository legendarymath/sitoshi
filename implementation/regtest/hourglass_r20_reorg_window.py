"""Exercise the two published R20 cutoff rows with real Bitcoin Core branches."""
import base64
import hashlib
import http.client
import json
import os
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


WINDOW = 2016
CUTOFF = 548
FEE_SAT = 1000
WITNESS_SCRIPT = b'\x51'
OUTPUT_SCRIPT = b'\x00\x20' + hashlib.sha256(WITNESS_SCRIPT).digest()
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/hourglass_r20_reorg_window.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


class RPC:
    def __init__(self, port, password):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
        token = base64.b64encode(('bench:' + password).encode()).decode()
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}

    def __call__(self, method, *params):
        body = json.dumps({'id': 1, 'method': method, 'params': params})
        self.conn.request('POST', '/', body, self.headers)
        reply = json.loads(self.conn.getresponse().read(), parse_float=Decimal)
        if reply['error'] is not None:
            raise RuntimeError(f"{method}: {reply['error']}")
        return reply['result']


@contextmanager
def regtest():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind is required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r20-window-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-disablewallet', '-persistmempool=0', '-printtoconsole=0', '-daemon=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcuser=bench',
                f'-rpcpassword={password}', f'-rpcport={port}', f'-datadir={directory}']
        proc = subprocess.Popen(args)
        rpc = RPC(port, password)
        ready = False
        try:
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                require(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    state = rpc('getblockchaininfo')
                    ready = True
                    break
                except (OSError, http.client.HTTPException, RuntimeError):
                    rpc.conn.close()
                    time.sleep(0.1)
            require(ready and state['chain'] == 'regtest' and state['blocks'] == 0,
                    'isolated regtest did not start at genesis')
            yield rpc
        finally:
            try:
                if ready and proc.poll() is None:
                    rpc('stop')
            finally:
                rpc.conn.close()
                if not ready and proc.poll() is None:
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def probe_spend(txid, index, value_sat):
    # One native P2WSH input, one output, empty scriptSig, and OP_TRUE as the witness script.
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    prevout = bytes.fromhex(txid)[::-1] + struct.pack('<I', index)
    txin = prevout + b'\x00' + b'\xff' * 4
    txout = struct.pack('<Q', value_sat - FEE_SAT) + bytes([len(OUTPUT_SCRIPT)]) + OUTPUT_SCRIPT
    body = b'\x01' + txin + b'\x01' + txout
    stripped = version + body + locktime
    witness = b'\x01\x01' + WITNESS_SCRIPT
    wire = version + b'\x00\x01' + body + witness + locktime
    digest = hashlib.sha256(hashlib.sha256(stripped).digest()).digest()
    return wire.hex(), digest[::-1].hex()


def boundary_advice(omissions):
    # Restrict the oracle to the two published Turn 224 decisions used here.
    return {548: 144, 549: 'FULL_VALIDATION'}[omissions]


class Observations:
    def __init__(self, rpc, designated):
        self.rpc = rpc
        self.designated = designated
        self.by_hash = {}

    def window(self, tip):
        require(self.rpc('getbestblockhash') == tip, 'requested tip is not active')
        rows = []
        block_hash = tip
        for _ in range(WINDOW):
            if block_hash not in self.by_hash:
                block = self.rpc('getblock', block_hash, 1)
                require(block['hash'] == block_hash, 'body hash mismatch')
                matches = self.designated.intersection(block['tx'][1:])
                require(len(matches) <= 1, 'ambiguous fixture observation')
                self.by_hash[block_hash] = (block['previousblockhash'], bool(matches))
            parent, seen = self.by_hash[block_hash]
            rows.append((block_hash, seen))
            block_hash = parent
        require(self.rpc('getbestblockhash') == tip, 'active tip changed during scan')
        return rows[::-1]


def decision(rows, unreadable=()):
    require(len(rows) == WINDOW and len({h for h, _ in rows}) == WINDOW, 'invalid window')
    count = sum(1 for h, seen in rows if not seen or h in unreadable)
    return {'omissions': count, 'advice': boundary_advice(count)}


def experiment(rpc):
    address = rpc('decodescript', OUTPUT_SCRIPT.hex())['address']
    bootstrap = rpc('generatetoaddress', 101, address)
    coinbase = rpc('getblock', bootstrap[0], 2)['tx'][0]
    funding, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == OUTPUT_SCRIPT.hex()]
    value = int(funding['value'] * 100_000_000)
    prev, index = coinbase['txid'], funding['n']
    empty = rpc('generatetoaddress', CUTOFF, address)
    probe_ids = set()
    for _ in range(WINDOW - CUTOFF - 1):
        raw, prev = probe_spend(prev, index, value)
        rpc('generateblock', address, [raw])
        probe_ids.add(prev)
        index, value = 0, value - FEE_SAT
    fork = rpc('getbestblockhash')
    final_raw, final_id = probe_spend(prev, index, value)
    decoded = rpc('decoderawtransaction', final_raw)
    require(decoded['txid'] == final_id and decoded['vin'][0]['txid'] == prev,
            'Core disagrees with the probe serialization')
    require(int(decoded['vout'][0]['value'] * 100_000_000) + FEE_SAT == value,
            'final probe fee mismatch')
    probe_ids.add(final_id)
    require(len(probe_ids) == WINDOW - CUTOFF, 'probe identities are not distinct')
    store = Observations(rpc, probe_ids)

    a = rpc('generateblock', address, [final_raw])['hash']
    a_height = rpc('getblockcount')
    rows_a = store.window(a)
    require(rows_a[0] == (empty[0], False) and rows_a[-1] == (a, True), 'wrong A endpoints')
    advice_a = decision(rows_a)
    unreadable_a = decision(rows_a, {a})
    rpc('invalidateblock', a)
    require(rpc('getbestblockhash') == fork, 'fork point mismatch')
    b = rpc('generateblock', address, [])['hash']
    require(rpc('getblockcount') == a_height and a != b, 'expected same-height siblings')
    rows_b = store.window(b)
    require(rows_b[:-1] == rows_a[:-1] and rows_b[-1] == (b, False), 'wrong B endpoints')
    require(rpc('getblockheader', a)['confirmations'] == -1, 'old observation still active')
    advice_b = decision(rows_b)
    # A wallet reusing its old height-indexed entries still reads the orphaned final observation.
    by_height = dict(enumerate(rows_a, a_height - WINDOW + 1))
    reused = [by_height[h] for h in range(a_height - WINDOW + 1, a_height + 1)]
    stale = decision(reused)

    b_next = rpc('generateblock', address, [final_raw])['hash']
    rows_next = store.window(b_next)
    require(rows_next[:-1] == rows_b[1:] and rows_next[-1] == (b_next, True), 'wrong window rollover')
    require(final_id in rpc('getblock', a, 1)['tx'][1:] and
            final_id in rpc('getblock', b_next, 1)['tx'][1:], 'probe did not reconfirm')
    advice_next = decision(rows_next)
    rpc('invalidateblock', b)
    rpc('reconsiderblock', a)
    restored = decision(store.window(a))
    numeric = {'omissions': CUTOFF, 'advice': 144}
    full = {'omissions': CUTOFF + 1, 'advice': 'FULL_VALIDATION'}
    require(advice_a == advice_next == restored == stale == numeric, 'numeric boundary mismatch')
    require(advice_b == unreadable_a == full and stale != advice_b, 'full-validation boundary mismatch')
    return {'schema': 1, 'core': rpc('getnetworkinfo')['subversion'], 'window_blocks': WINDOW,
            'shared_prefix_blocks': len(rows_a) - 1, 'fork_parent': fork, 'sibling_height': a_height,
            'block_hashes': {'A': a, 'B': b, 'B_plus_one': b_next}, 'reconfirmed_txid': final_id,
            'distinct_probes': len(probe_ids), 'final_probe_fee_sat': FEE_SAT,
            'decisions': {'active_A': advice_a, 'A_tip_observation_unreadable': unreadable_a,
                          'active_B': advice_b, 'stale_height_cache_on_B': stale,
                          'active_B_plus_one': advice_next, 'restored_A': restored},
            'reference': 'Turn 224 R20 cutoff decisions at 548 and 549 omissions',
            'scope': 'Real regtest blocks and designated paid P2WSH transactions. Probe identity supplies the observation bit. The unreadable control masks one known observation. The fixture covers chain membership and window accounting. Bid eligibility, relay, table reconstruction and the R21 changing-miner-share model are outside this test.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    with regtest() as rpc:
        result = experiment(rpc)
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps(result, sort_keys=True))
    print('PASS benchmarks/hourglass_r20_reorg_window.json')


if __name__ == '__main__':
    main()
