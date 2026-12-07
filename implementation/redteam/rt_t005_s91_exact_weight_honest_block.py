"""Build and independently replay an ordinary regtest comparator for T-005 shard 91.

The target interprets the reported number as BIP141 weight. Candidate evidence
must establish that interpretation before anyone uses this control as a denominator.
"""
import hashlib
import http.client
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time
from base64 import b64encode
from collections import Counter, defaultdict
from contextlib import contextmanager
from ctypes import CDLL, POINTER, byref, c_int
from decimal import Decimal

TARGET = 301362
ZERO = bytes(32)
COIN = 100000000
FUND_VALUE = 100000
FEE = 1000
ARCHIVE = Path(__file__).resolve().parent / 'receipts' / 't005_s91_honest_301362_v1.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def output(amount, script):
    return struct.pack('<Q', amount) + field(script)


def unsigned(prev, index, outs):
    txin = bytes.fromhex(prev)[::-1] + u32(index) + b'\x00' + u32(0xffffffff)
    return u32(2) + b'\x01' + txin + compact(len(outs)) + b''.join(outs) + u32(0)


def merkle(layer):
    while len(layer) > 1:
        if len(layer) % 2:
            layer = layer + [layer[-1]]
        layer = [sha256d(a + b) for a, b in zip(layer[::2], layer[1::2])]
    return layer[0]


class RPC:
    def __init__(self, port, auth):
        self.port = port
        self.headers = {'Authorization': 'Basic ' + b64encode(auth).decode(), 'Content-Type': 'application/json'}

    def batch(self, method, rows):
        requests = [dict(jsonrpc='1.0', id=i, method=method, params=row) for i, row in enumerate(rows)]
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            conn.request('POST', '/', json.dumps(requests), self.headers)
            replies = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        check(isinstance(replies, list) and len(replies) == len(rows), 'RPC reply count')
        replies.sort(key=lambda row: row['id'])
        for i, row in enumerate(replies):
            check(row['id'] == i and row['error'] is None, f'{method}: {row.get("error")}')
        return [row['result'] for row in replies]

    def call(self, method, *args):
        return self.batch(method, [args])[0]


@contextmanager
def node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-s91-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['bitcoind', '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-par=1', '-assumevalid=0', '-printtoconsole=0', f'-rpcport={port}', f'-datadir={directory}']
        proc = subprocess.Popen(args)
        try:
            cookie = Path(directory) / 'regtest' / '.cookie'
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                check(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    rpc = RPC(port, cookie.read_bytes().strip())
                    rpc.call('getblockcount')
                    break
                except (OSError, ValueError, http.client.HTTPException):
                    time.sleep(0.1)
            else:
                raise TimeoutError('regtest startup')
            yield rpc, proc.pid
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def coinbase(height, reward, payout, witness_root):
    check(17 <= height < 128, 'fixture BIP34 height encoding')
    txin = ZERO + u32(0xffffffff) + field(bytes([1, height])) + u32(0xffffffff)
    commitment = b'\x6a\x24\xaa\x21\xa9\xed' + sha256d(witness_root + ZERO)
    body = b'\x01' + txin + b'\x02' + output(reward, payout) + output(0, commitment)
    base = u32(2) + body + u32(0)
    wire = u32(2) + b'\x00\x01' + body + b'\x01\x20' + ZERO + u32(0)
    return base, wire


def choose(weights, target):
    groups = defaultdict(list)
    for i, weight in enumerate(weights):
        groups[weight].append(i)
    reachable = 1
    mask = (1 << (target + 1)) - 1
    history = []
    for weight, members in groups.items():
        offset, width = 0, 1
        while offset < len(members):
            batch = members[offset:offset + width]
            cost = len(batch) * weight
            history.append((reachable, cost, batch))
            reachable |= (reachable << cost) & mask
            offset += len(batch)
            width *= 2
    check((reachable >> target) & 1, 'no exact subset of signed ordinary payments')
    picked = []
    for before, cost, batch in reversed(history):
        if not ((before >> target) & 1):
            picked.extend(batch)
            target -= cost
    check(target == 0, 'subset reconstruction')
    return sorted(picked)


def build(rpc):
    rpc.call('createwallet', 'honest')
    addresses = [rpc.call('getnewaddress', '', 'bech32') for _ in range(4)]
    scripts = [bytes.fromhex(rpc.call('getaddressinfo', a)['scriptPubKey']) for a in addresses]
    check(all(len(s) == 22 and s[:2] == b'\x00\x14' for s in scripts), 'P2WPKH funding and destinations')
    parents = rpc.call('generatetoaddress', 101, addresses[0])
    coin = rpc.call('listunspent', 101)[0]
    amount = int(Decimal(str(coin['amount'])) * COIN)
    widths = [1] * 560 + [2] * 400 + [3] * 100
    funding_outs = [output(FUND_VALUE, scripts[0])] * len(widths)
    funding_outs.append(output(amount - FUND_VALUE * len(widths) - 100000, scripts[0]))
    funding = unsigned(coin['txid'], coin['vout'], funding_outs)
    signed = rpc.call('signrawtransactionwithwallet', funding.hex())
    check(signed['complete'], 'funding signature')
    fund_id = rpc.call('sendrawtransaction', signed['hex'])
    parents.extend(rpc.call('generatetoaddress', 1, addresses[0]))
    check(fund_id in rpc.call('getblock', parents[-1], 1)['tx'], 'confirmed funding')
    bases = []
    for i, width in enumerate(widths):
        value = (FUND_VALUE - FEE) // width
        outs = [output(value, s) for s in scripts[1:width + 1]]
        bases.append(unsigned(fund_id, i, outs))
    wires = []
    for offset in range(0, len(bases), 32):
        batch = bases[offset:offset + 32]
        for base, row in zip(batch, rpc.batch('signrawtransactionwithwallet', [[b.hex()] for b in batch])):
            check(row['complete'], 'payment signature')
            wire = bytes.fromhex(row['hex'])
            check(wire[4:6] == b'\x00\x01' and wire[:4] + wire[6:len(base) - 2] + wire[-4:] == base, 'stripped payment changed')
            wires.append(wire)
    height = len(parents) + 1
    cb_base, cb_wire = coinbase(height, 50 * COIN, scripts[0], ZERO)
    overhead = 4 * (80 + 3) + 3 * len(cb_base) + len(cb_wire)
    picked = choose([3 * len(b) + len(w) for b, w in zip(bases, wires)], TARGET - overhead)
    count = compact(1 + len(picked))
    check(len(count) == 3, 'transaction-count width used by subset solver')
    root = merkle([ZERO] + [sha256d(wires[i]) for i in picked])
    cb_base, cb_wire = coinbase(height, 50 * COIN + FEE * len(picked), scripts[0], root)
    txroot = merkle([sha256d(cb_base)] + [sha256d(bases[i]) for i in picked])
    parent = rpc.call('getblockheader', parents[-1])
    bits = int(parent['bits'], 16)
    limit = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    prefix = u32(0x20000000) + bytes.fromhex(parents[-1])[::-1] + txroot + u32(parent['time'] + 1) + u32(bits)
    for nonce in range(1 << 32):
        header = prefix + u32(nonce)
        if int.from_bytes(sha256d(header), 'little') <= limit:
            break
    else:
        raise RuntimeError('regtest proof of work')
    block = header + count + cb_wire + b''.join(wires[i] for i in picked)
    stripped = 80 + len(count) + len(cb_base) + sum(len(bases[i]) for i in picked)
    check(3 * stripped + len(block) == TARGET, 'independent BIP141 calculation')
    return {'parents': rpc.batch('getblock', [[h, 0] for h in parents]), 'block': block.hex(), 'funding_txid': fund_id}


def replay(fixture):
    with node() as (rpc, pid):
        check(len(fixture['parents']) == 102 and rpc.call('getblockcount') == 0, 'fresh node and parent chain')
        for parent in fixture['parents']:
            check(rpc.call('submitblock', parent) is None, 'ancestor first acceptance')
        tip = rpc.call('getbestblockhash')
        raw = bytes.fromhex(fixture['block'])
        block_id = sha256d(raw[:80])[::-1].hex()
        check(raw[4:36][::-1].hex() == tip and rpc.call('getrawmempool') == [], 'starting tip and empty mempool')
        clock_id = c_int()
        getclock = CDLL(None).clock_getcpuclockid
        getclock.argtypes = [c_int, POINTER(c_int)]
        getclock.restype = c_int
        check(getclock(pid, byref(clock_id)) == 0, 'Linux bitcoind process CPU clock')
        start_wall = time.monotonic_ns()
        start_cpu = time.clock_gettime_ns(clock_id.value)
        acceptance = rpc.call('submitblock', fixture['block'])
        cpu = time.clock_gettime_ns(clock_id.value) - start_cpu
        elapsed = time.monotonic_ns() - start_wall
        check(acceptance is None and rpc.call('getbestblockhash') == block_id, 'honest block first acceptance')
        detail = rpc.call('getblock', block_id, 2)
        check(detail['height'] == 103 and detail['weight'] == TARGET and detail['size'] == len(raw), 'Core block accounting')
        check(3 * detail['strippedsize'] + len(raw) == TARGET, 'Core stripped-size cross-check')
        txs = detail['tx'][1:]
        funding_block = rpc.call('getblock', tip, 2)
        funding, = [tx for tx in funding_block['tx'] if tx['txid'] == fixture['funding_txid']]
        indices = set()
        histogram = Counter()
        for tx in txs:
            vin, = tx['vin']
            idx = vin['vout']
            check(vin['txid'] == funding['txid'] and idx not in indices, 'unique confirmed prevout')
            indices.add(idx)
            prev = funding['vout'][idx]
            check(prev['scriptPubKey']['type'] == 'witness_v0_keyhash' and int(Decimal(str(prev['value'])) * COIN) == FUND_VALUE, 'funded amount and script')
            sig, key = vin['txinwitness']
            check(sig.endswith('01') and len(bytes.fromhex(key)) == 33, 'P2WPKH witness and SIGHASH_ALL')
            outs = tx['vout']
            check(len(outs) in (1, 2, 3) and all(o['scriptPubKey']['type'] == 'witness_v0_keyhash' for o in outs), 'payment outputs')
            check(sum(int(Decimal(str(o['value'])) * COIN) for o in outs) == FUND_VALUE - FEE, 'payment fee')
            histogram[len(outs)] += 1
        reward = sum(int(Decimal(str(o['value'])) * COIN) for o in detail['tx'][0]['vout'])
        check(reward == 50 * COIN + FEE * len(txs), 'subsidy and all transaction fees')
        return {'core': rpc.call('getnetworkinfo')['subversion'], 'parent': tip, 'block': block_id, 'raw_block_sha256': hashlib.sha256(raw).hexdigest(), 'bip141_WU': TARGET, 'stripped_B': detail['strippedsize'], 'total_B': len(raw), 'p2wpkh_signatures': len(txs), 'payment_output_counts': dict(histogram), 'bitcoind_process_cpu_ns': cpu, 'submitblock_elapsed_ns': elapsed, 'timing_scope': 'One fresh-node RPC interval. Process CPU includes RPC handling and concurrent node work. All payments spend distinct outputs funded to one wallet key.'}


def main():
    if ARCHIVE.exists():
        fixture = json.loads(ARCHIVE.read_bytes())
    else:
        with node() as (rpc, _):
            fixture = build(rpc)
    receipt = replay(fixture)
    if not ARCHIVE.exists():
        ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=ARCHIVE.parent, delete=False) as stream:
            pending = Path(stream.name)
        try:
            pending.write_text(json.dumps(fixture, separators=(',', ':')), encoding='ascii')
            try:
                os.link(pending, ARCHIVE)
            except FileExistsError:
                check(json.loads(ARCHIVE.read_bytes()) == fixture, 'concurrent archive differs')
        finally:
            pending.unlink(missing_ok=True)
    check(json.loads(ARCHIVE.read_bytes()) == fixture, 'archived fixture differs from replay')
    print(json.dumps({'status': 'honest_control_verified', 'archive': str(ARCHIVE), **receipt}, sort_keys=True))


if __name__ == '__main__':
    main()
