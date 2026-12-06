"""Measure on-chain authorization duplication for individually confirmable payments.

Run from the repo root with Bitcoin Core and liboqs-python on PATH/PYTHONPATH.
The witness-v2 carrier is unrestricted by stock Core. Only use it on this private
regtest chain. The Python verifier implements the three experimental rules. The
joint arm models shared authorization, rather than encoding the SIT-BIP-0102 draft.
"""
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener

import oqs

SIZES = (16, 64, 256, 1024)
ARMS = ('individual', 'standalone_manifest', 'joint_transaction')
VALUE, FEE = 100_000, 2_000
SEQUENCE = 0xffffffff
TX_WEIGHT_TARGET = 3_990_000
DOMAIN = b'Sitoshi/regtest/manifest-confirmation/v1/'
OUT = Path('benchmarks/mldsa_manifest_confirmation_weight.json')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + u32(n)
    return b'\xff' + u64(n)


def field(data):
    return compact(len(data)) + data


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def stack(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def encode(inputs, outputs, witnesses=None):
    vin = compact(len(inputs)) + b''.join(op + b'\x00' + u32(SEQUENCE) for op in inputs)
    vout = compact(len(outputs)) + b''.join(u64(amount) + field(script) for amount, script in outputs)
    if witnesses is None:
        return u32(2) + vin + vout + u32(0)
    check(len(witnesses) == len(inputs) and any(witnesses), 'witness count')
    return u32(2) + b'\x00\x01' + vin + vout + b''.join(map(stack, witnesses)) + u32(0)


def id_of(stripped):
    return sha(sha(stripped))[::-1].hex()


def digest(inputs, outputs, prevouts):
    coins = b''.join(u64(prevouts[op][0]) + field(prevouts[op][1]) for op in inputs)
    return sha(DOMAIN + b'payment' + field(encode(inputs, outputs)) + coins)


def parent(left, right):
    return sha(DOMAIN + b'node' + left + right)


def root_message(n, root):
    return DOMAIN + b'manifest' + u32(n) + root


def make_tree(leaves):
    levels = [[sha(DOMAIN + b'leaf' + d) for d in leaves]]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([parent(row[i], row[i + 1]) for i in range(0, len(row), 2)])
    return levels


def authorize(backend, inputs, outputs, ws, prevouts):
    if not inputs or len(set(inputs)) != len(inputs) or len(ws) != len(inputs) or len(ws[0]) < 3:
        return False
    mode, pk, sig, *extra = ws[0]
    if len(pk) != 1312 or len(sig) != 2420:
        return False
    program = b'\x52\x20' + sha(pk)
    if any(op not in prevouts or prevouts[op][1] != program for op in inputs):
        return False
    d = digest(inputs, outputs, prevouts)
    if mode == b'I' and len(inputs) == 1 and not extra:
        message = DOMAIN + b'individual' + d
    elif mode == b'J' and not extra and all(not w for w in ws[1:]):
        message = DOMAIN + b'joint' + d
    elif mode == b'M' and len(inputs) == 1 and len(extra) == 1 and len(extra[0]) >= 8:
        n, i = struct.unpack_from('<II', extra[0])
        path = extra[0][8:]
        if n == 0 or n > 1024 or n & (n - 1) or i >= n or len(path) != 32 * (n.bit_length() - 1):
            return False
        node = sha(DOMAIN + b'leaf' + d)
        for pos in range(0, len(path), 32):
            sibling = path[pos:pos + 32]
            node = parent(sibling, node) if i & 1 else parent(node, sibling)
            i >>= 1
        message = root_message(n, node)
    else:
        return False
    return backend.verify(message, sig, pk)


def make_panel(signer, pk, arm, inputs, outputs, prevouts):
    if arm == 'joint_transaction':
        sig = signer.sign(DOMAIN + b'joint' + digest(inputs, outputs, prevouts))
        return [(inputs, outputs, [[b'J', pk, sig]] + [[] for _ in inputs[1:]])]
    ds = [digest([op], [out], prevouts) for op, out in zip(inputs, outputs, strict=True)]
    if arm == 'individual':
        items = [[b'I', pk, signer.sign(DOMAIN + b'individual' + d)] for d in ds]
    else:
        tree = make_tree(ds)
        sig = signer.sign(root_message(len(ds), tree[-1][0]))
        items = []
        for i in range(len(ds)):
            path = b''.join(row[(i >> depth) ^ 1] for depth, row in enumerate(tree[:-1]))
            items.append([b'M', pk, sig, u32(len(ds)) + u32(i) + path])
    return [([op], [out], [w]) for op, out, w in zip(inputs, outputs, items, strict=True)]


def controls(backend, arm, txs, prevouts):
    ins, outs, ws = txs[0]
    amount, scr = outs[-1]
    cases = {'last_output_value': (ins, outs[:-1] + [(amount - 1, scr)], ws, prevouts),
             'last_recipient': (ins, outs[:-1] + [(amount, scr[:-1] + bytes([scr[-1] ^ 1]))], ws, prevouts)}
    for label, coin in [('amount', (VALUE + 1, prevouts[ins[-1]][1])), ('program', (VALUE, b'\x52\x20' + bytes(32)))]:
        edited = dict(prevouts)
        edited[ins[-1]] = coin
        cases['last_prevout_' + label] = (ins, outs, ws, edited)
    if arm == 'standalone_manifest':
        rec = ws[0][-1]
        cases['short_path'] = (ins, outs, [ws[0][:-1] + [rec[:-32]]], prevouts)
        cases['other_payment_position'] = (ins, outs, [ws[0][:-1] + [rec[:4] + u32(1) + rec[8:]]], prevouts)
        cases['other_payment_witness'] = (ins, outs, txs[1][2], prevouts)
    if arm == 'joint_transaction':
        cases['drop_last_input'] = (ins[:-1], outs, ws[:-1], prevouts)
        cases['extra_last_witness'] = (ins, outs, ws[:-1] + [[b'J']], prevouts)
    for label, args in cases.items():
        check(not authorize(backend, *args), 'accepted control ' + label)
    return list(cases)


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        exe = shutil.which('bitcoind')
        check(exe, 'bitcoind missing from PATH')
        self.url = f'http://127.0.0.1:{port}/'
        self.http = build_opener(ProxyHandler({}))
        self.cookie = Path(datadir, 'regtest', '.cookie')
        self.process = subprocess.Popen([exe, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-datadir={datadir}', f'-rpcport={port}'])

    def ready(self):
        for _ in range(300):
            check(self.process.poll() is None, 'bitcoind exited at startup')
            try:
                if self.rpc('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (FileNotFoundError, OSError, RuntimeError):
                pass
            time.sleep(0.1)
        raise TimeoutError('private regtest RPC startup')

    def rpc(self, method, *params):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(self.url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with self.http.open(req, timeout=180) as reply:
                result = json.loads(reply.read(), parse_float=Decimal)
        except HTTPError as err:
            raise RuntimeError(f'{method}: {err.read()[:500]!r}') from err
        if result.get('error'):
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=20)
            except (OSError, RuntimeError, subprocess.TimeoutExpired):
                self.process.terminate()
                self.process.wait(timeout=20)


def sats(output):
    return int(Decimal(str(output['value'])) * 100_000_000)


def mine(node, address, hexes):
    bh = node.rpc('generateblock', address, hexes)['hash']
    return node.rpc('getblock', bh, 2)


def provision(node, pk):
    anyone_script = b'\x00\x20' + sha(b'\x51')
    address = node.rpc('decodescript', anyone_script.hex())['address']
    hashes = node.rpc('generatetoaddress', 101, address)
    coinbase = node.rpc('getblock', hashes[0], 2)['tx'][0]
    coin = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == anyone_script.hex())
    program = b'\x52\x20' + sha(pk)
    count = sum(SIZES) * len(ARMS)
    outputs = [(VALUE, program)] * count + [(sats(coin) - count * VALUE - 200_000, anyone_script)]
    check(outputs[-1][0] > 0, 'funding change')
    inputs = [outpoint(coinbase['txid'], coin['n'])]
    block = mine(node, address, [encode(inputs, outputs, [[b'\x51']]).hex()])
    tx = block['tx'][1]
    check(tx['txid'] == id_of(encode(inputs, outputs)), 'funding txid')
    prevouts = {outpoint(tx['txid'], v['n']): (sats(v), bytes.fromhex(v['scriptPubKey']['hex'])) for v in tx['vout'][:-1]}
    check(len(prevouts) == count and set(prevouts.values()) == {(VALUE, program)}, 'funding records')
    return address, tx['txid'], prevouts


def replay(backend, tx, prevouts):
    check(tx['version'] == 2 and tx['locktime'] == 0, 'transaction header')
    check(all(v['sequence'] == SEQUENCE and not v['scriptSig']['hex'] for v in tx['vin']), 'input fields')
    ins = [outpoint(v['txid'], v['vout']) for v in tx['vin']]
    outs = [(sats(v), bytes.fromhex(v['scriptPubKey']['hex'])) for v in tx['vout']]
    ws = [[bytes.fromhex(h) for h in v.get('txinwitness', [])] for v in tx['vin']]
    plain, full = encode(ins, outs), encode(ins, outs, ws)
    check(id_of(plain) == tx['txid'] and id_of(full) == tx['hash'], 'mined transaction hashes')
    check(3 * len(plain) + len(full) == tx['weight'], 'Core transaction weight')
    check(authorize(backend, ins, outs, ws, prevouts), 'mined authorization')
    return len(full) - len(plain) - 2


def panel(node, address, backend, arm, txs, prevouts, n):
    rejected = controls(backend, arm, txs, prevouts)
    groups, group, weight = [], [], 0
    for ins, outs, ws in txs:
        plain, full = encode(ins, outs), encode(ins, outs, ws)
        wu = 3 * len(plain) + len(full)
        check(wu <= TX_WEIGHT_TARGET, 'single tx exceeds packing target')
        if group and weight + wu > TX_WEIGHT_TARGET:
            groups.append(group)
            group, weight = [], 0
        group.append((id_of(plain), full.hex()))
        weight += wu
    groups.append(group)
    blocks = []
    for g in groups:
        block = mine(node, address, [raw for _, raw in g])
        cb, *mined = block['tx']
        check([t['txid'] for t in mined] == [txid for txid, _ in g], 'mined transaction sequence')
        auth_bytes = sum(replay(backend, t, prevouts) for t in mined)
        tx_weight = sum(t['weight'] for t in mined)
        overhead = 4 * (80 + len(compact(len(mined) + 1))) + cb['weight']
        check(block['weight'] == tx_weight + overhead <= 4_000_000, 'Core block weight')
        blocks.append({'hash': block['hash'], 'height': block['height'], 'transactions': len(mined), 'payments': sum(len(t['vout']) for t in mined), 'block_WU': block['weight'], 'payment_tx_WU': tx_weight, 'witness_stacks_B': auth_bytes, 'header_count_coinbase_WU': overhead})
    check(sum(b['payments'] for b in blocks) == n, 'mined payment count')
    return {'arm': arm, 'payments': n, 'blocks_used': len(blocks), 'payment_tx_WU': sum(b['payment_tx_WU'] for b in blocks), 'witness_stacks_B': sum(b['witness_stacks_B'] for b in blocks), 'blocks': blocks, 'negative_controls_rejected': rejected}


def run(node):
    node.ready()
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        address, funding_id, prevouts = provision(node, pk)
        rows, offset = [], 0
        for n in SIZES:
            # P2WSH recipients have known redeem scripts: PUSH4(index), DROP, TRUE.
            outs = [(VALUE - FEE, b'\x00\x20' + sha(b'\x04' + u32(i) + b'\x75\x51')) for i in range(n)]
            for arm in ARMS:
                ins = [outpoint(funding_id, offset + i) for i in range(n)]
                offset += n
                txs = make_panel(signer, pk, arm, ins, outs, prevouts)
                rows.append(panel(node, address, verifier, arm, txs, prevouts, n))
        check(offset == len(prevouts) and len(rows) == len(SIZES) * len(ARMS), 'panel coverage')
        return {'status': 'PASS', 'core': node.rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(), 'architecture': platform.machine(), 'chain': 'regtest', 'funding_txid': funding_id, 'public_key_sha256': sha(pk).hex(), 'fee_sat_per_payment': FEE, 'ordered_payment_tx_packing_target_WU': TX_WEIGHT_TARGET, 'rows': rows, 'scope': 'One shared key. Each arm spends disjoint equal-value funding outputs and pays the same recipient scripts. All manifest transactions carry a full key, root signature and local path. The joint transaction commits to all inputs and outputs and confirms as a unit. Witness stack bytes include stack counts, item lengths and empty follower stacks. Payment transaction weight also includes the SegWit marker and flag. Funding is excluded. Stock Core enforces ordinary regtest consensus and measures weight. Experimental authorization is replayed off-node. Explicit block assembly bypasses mempool policy. Block counts use the stated packing target and do not establish a network throughput limit.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-manifest-confirmation-') as work:
        node = Node(work)
        try:
            data = run(node)
        finally:
            node.close()
    OUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUT.parent, suffix='.tmp', delete=False) as f:
        temp_name = f.name
        json.dump(data, f, indent=2)
        f.write('\n')
    os.replace(temp_name, OUT)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT), 'rows': len(data['rows']), 'panel_1024': [{k: r[k] for k in ('arm', 'blocks_used', 'payment_tx_WU', 'witness_stacks_B')} for r in data['rows'] if r['payments'] == 1024]}))


if __name__ == '__main__':
    main()
