"""Measure complete payment wire size for the Turn 1533 first-use stacks.

Each synthetic outpoint binds both candidate keys. The fixture authorization
commits to the complete stripped transaction, the outpoint and the input amount.
This is a benchmark message format. Core decodes transactions without funding,
relaying or mining them. The two-item stacks omit any carrier-specific items.
The charged-weight scenario applies Turn 1530's measured SQIsign row to Core
weight. SQIsign is unregistered. Separate payments are counted without P2P
message headers. Both layouts have one output per payment and no change.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.request
from contextlib import ExitStack, contextmanager
from pathlib import Path

import oqs

N = 64
LIMIT = 50_000
Q = 12289
ALGS = {'falcon': 'Falcon-padded-512', 'sqi': 'SQIsign-p324-3'}
FLOOR = {'falcon': 1446, 'sqi': 77870}
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'first_use_payment_wire_budget.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def item(data):
    return cs(len(data)) + data


def triplet_key(pk):
    require(len(pk) == 897 and pk[0] == 9, 'unexpected stock Falcon key')
    raw = int.from_bytes(pk[1:], 'big')
    coeff = [(raw >> (14 * i)) & 16383 for i in reversed(range(512))]
    require(all(x < Q for x in coeff), 'invalid Falcon coefficient')
    bits = 0
    for start in range(0, 510, 3):
        a, b, c = coeff[start:start + 3]
        bits = (bits << 41) | ((a * Q + b) * Q + c)
    bits = (bits << 28) | (coeff[510] * Q + coeff[511])
    return pk[:1] + (bits << 2).to_bytes(875, 'big')


def stock_key(packed):
    require(len(packed) == 876 and packed[0] == 9, 'packed key header')
    bits = int.from_bytes(packed[1:], 'big')
    require(bits & 3 == 0, 'noncanonical padding')
    bits >>= 2
    tail = bits & ((1 << 28) - 1)
    require(tail < Q**2, 'tail range')
    coeff = list(divmod(tail, Q))
    bits >>= 28
    triples = []
    for _ in range(170):
        word = bits & ((1 << 41) - 1)
        require(word < Q**3, 'triplet range')
        ab, c = divmod(word, Q)
        a, b = divmod(ab, Q)
        triples.append((a, b, c))
        bits >>= 41
    raw = 0
    for triple in reversed(triples):
        for x in triple:
            raw = (raw << 14) | x
    for x in coeff:
        raw = (raw << 14) | x
    return b'\x09' + raw.to_bytes(896, 'big')


def reject_bad_padding(packed):
    try:
        stock_key(packed[:-1] + bytes([packed[-1] | 1]))
    except ValueError:
        return
    raise ValueError('packed key accepted nonzero padding')


def payees():
    # Public fixture points G, 2G, ..., 64G. Only script sizes enter the result.
    p = 2**256 - 2**32 - 977
    gx = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
    gy = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
    x, y = gx, gy
    result = []
    for i in range(N):
        require((y*y - x*x*x - 7) % p == 0, 'invalid fixture point')
        result.append(b'\x51\x20' + x.to_bytes(32, 'big'))
        if i == 0:
            slope = 3*x*x * pow(2*y, -1, p) % p
        else:
            slope = (y-gy) * pow(x-gx, -1, p) % p
        nx = (slope*slope - x - gx) % p
        x, y = nx, (slope*(x-nx) - y) % p
    require(len(set(result)) == N, 'duplicate payment script')
    return result


@contextmanager
def core_node():
    exe = shutil.which('bitcoind')
    require(exe is not None, 'bitcoind required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-wire-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        argv = [exe, '-regtest', '-datadir=' + datadir, '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-disablewallet', '-printtoconsole=0', '-rpcport=' + str(port)]
        proc = subprocess.Popen(argv, stdout=subprocess.DEVNULL)
        cookie = Path(datadir) / 'regtest' / '.cookie'
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

        def rpc(method, args):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            data = json.dumps({'jsonrpc': '1.0', 'id': 'wire', 'method': method, 'params': args}).encode()
            req = urllib.request.Request('http://127.0.0.1:' + str(port), data, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            with opener.open(req, timeout=15) as r:
                reply = json.load(r)
            require(reply.get('error') is None, str(reply.get('error')))
            return reply['result']

        try:
            deadline = time.monotonic() + 30
            while True:
                require(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    info = rpc('getblockchaininfo', [])
                    break
                except OSError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            require(info['chain'] == 'regtest', 'wrong chain')
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def tx_parts(indices, outpoints, outputs):
    ins = [outpoints[i] + b'\x00' + struct.pack('<I', 0xfffffffd) for i in indices]
    outs = [struct.pack('<Q', 99000) + item(outputs[i]) for i in indices]
    return cs(len(ins)) + b''.join(ins) + cs(len(outs)) + b''.join(outs)


VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)


def auth_message(parts, outpoint):
    return sha(b'Sitoshi/first-use-payment-wire/v1\x00' + sha(VERSION + parts + LOCKTIME) + outpoint + struct.pack('<Q', 100000))


def core_measure(rpc, parts, stacks, algorithms):
    base = VERSION + parts + LOCKTIME
    raw = VERSION + b'\x00\x01' + parts + b''.join(stacks) + LOCKTIME
    dec = rpc('decoderawtransaction', [raw.hex(), True])
    weight = 3 * len(base) + len(raw)
    require((dec['size'], dec['weight'], dec['vsize']) == (len(raw), weight, (weight + 3)//4), 'Core accounting mismatch')
    require(dec['txid'] == sha(sha(base))[::-1].hex() and dec['hash'] == sha(sha(raw))[::-1].hex(), 'Core digest mismatch')
    require(len(dec['vin']) == len(stacks) == len(algorithms) == len(dec['vout']), 'payment count mismatch')
    for vin, expected in zip(dec['vin'], stacks):
        items = [bytes.fromhex(v) for v in vin['txinwitness']]
        require(len(items) == 2 and cs(2) + b''.join(map(item, items)) == expected, 'Core witness mismatch')
    auth = sum(map(len, stacks))
    surcharge = sum(max(0, FLOOR[a] - len(s)) for a, s in zip(algorithms, stacks))
    return {'wire_B': len(raw), 'stripped_B': len(base), 'auth_B': auth, 'core_WU': weight, 'scenario_WU': weight + surcharge, 'vbytes': dec['vsize']}


def run(rpc, lifetime):
    outputs = payees()
    keys = {a: [] for a in ALGS}
    for a, name in ALGS.items():
        for _ in range(N):
            signer = lifetime.enter_context(oqs.Signature(name))
            pk = signer.generate_keypair()
            keys[a].append((signer, pk))
        require(len({pk for _, pk in keys[a]}) == N, 'repeated public key')
    outpoints = [sha(b'fixture/outpoint/v1' + sha(keys['falcon'][i][1]) + sha(keys['sqi'][i][1])) + bytes(4) for i in range(N)]
    joint = tx_parts(range(N), outpoints, outputs)
    singles = [tx_parts([i], outpoints, outputs) for i in range(N)]
    wires = {}
    for i in range(N):
        for a in ALGS:
            signer, pk = keys[a][i]
            packed = triplet_key(pk) if a == 'falcon' else pk
            rebuilt = stock_key(packed) if a == 'falcon' else packed
            require(rebuilt == pk, 'public key round trip')
            if a == 'falcon':
                reject_bad_padding(packed)
            for layout, body in [('joint', joint), ('separate', singles[i])]:
                msg = auth_message(body, outpoints[i])
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, rebuilt), 'signature check')
                wrong = auth_message(singles[i] if layout == 'joint' else joint, outpoints[i])
                require(not signer.verify(wrong, sig, rebuilt), 'accepted other payment layout')
                for enc, key in [('stock', pk), ('triplet', packed)]:
                    wires[layout, i, a, enc] = cs(2) + item(sig) + item(key)

    rows = []
    for enc in ('stock', 'triplet'):
        single_cost = {(i, a): core_measure(rpc, singles[i], [wires['separate', i, a, enc]], [a]) for i in range(N) for a in ALGS}
        for k in range(N + 1):
            algs = ['sqi'] * k + ['falcon'] * (N - k)
            stacks = [wires['joint', i, a, enc] for i, a in enumerate(algs)]
            together = core_measure(rpc, joint, stacks, algs)
            apart = {key: sum(single_cost[i, a][key] for i, a in enumerate(algs)) for key in together}
            require(apart['auth_B'] == together['auth_B'], 'layout changed fixed stack lengths')
            require(apart['wire_B'] - together['wire_B'] == 12 * (N-1), 'unexpected transaction overhead')
            for layout, values in [('joint', together), ('separate', apart)]:
                rows.append(dict(layout=layout, encoding=enc, sqi=k, falcon=N-k, **values))

    def row(layout, enc, k):
        return next(r for r in rows if (r['layout'], r['encoding'], r['sqi']) == (layout, enc, k))

    require(row('joint', 'stock', 39)['auth_B'] == 50404, 'stock Turn 1519 anchor')
    require(row('joint', 'triplet', 39)['auth_B'] == 49879, 'packed Turn 1533 anchor')
    require(row('joint', 'stock', 40)['auth_B'] == 49120, 'Turn 1530 mix anchor')
    r40 = row('joint', 'stock', 40)
    require(r40['scenario_WU'] - (r40['core_WU'] - r40['auth_B'] - N*164) == 3162976, 'Turn 1530 charge anchor')
    frontier = []
    for enc in ('stock', 'triplet'):
        for layout in ('joint', 'separate'):
            candidates = [r for r in rows if r['encoding'] == enc and r['layout'] == layout]
            feasible = [r for r in candidates if r['wire_B'] < LIMIT]
            winner = min(feasible, key=lambda r: (r['scenario_WU'], r['wire_B'])) if feasible else None
            frontier.append({'layout': layout, 'encoding': enc, 'first_sqi_auth_under_limit': min(r['sqi'] for r in candidates if r['auth_B'] < LIMIT), 'lowest_charge_complete_wire_under_limit': winner, 'preceding_mix': row(layout, enc, winner['sqi']-1) if winner and winner['sqi'] else None})
    return {'schema': 1, 'status': 'PASS', 'core': rpc('getnetworkinfo', [])['subversion'], 'liboqs': str(oqs.oqs_version()), 'strict_limit_B': LIMIT, 'payments': N, 'input_sat': 100000, 'payment_sat': 99000, 'fee_sat_per_payment': 1000, 'algorithms': ALGS, 'scenario_per_stack_floor_WU': FLOOR, 'pricing_source': 'Turn 1530 R6.27 measured row, hypothetical for SQIsign', 'scope': 'Complete fixture transactions with two-item research stacks and P2TR-sized payment outputs. Additional spend-path data, change and network message headers excluded. Core decoder only.', 'frontier': frontier, 'rows': rows}


def main():
    with core_node() as rpc, ExitStack() as lifetime:
        result = run(rpc, lifetime)
    require(len(result['rows']) == 260, 'incomplete panel')
    DEST.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False, encoding='utf-8') as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
        require(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DEST.name, 'frontier': result['frontier']}))


if __name__ == '__main__':
    main()
