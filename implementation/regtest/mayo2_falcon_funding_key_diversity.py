"""Measure confirmed sweep weight as the number of distinct funding keys increases.

Version-16 witness programs are private regtest carriers. Core validates the chain
and reports transaction sizes. The independent fixture verifier authenticates each
input against its confirmed funding output. The fixture digest is benchmark-only.
The first appearance of a key carries [signature, public_key]. Later appearances
carry [signature]. This isolates transaction-local disclosure under the same
framing for both candidates. It does not implement a proposed tapleaf opcode.
"""
import argparse
import base64
import hashlib
import http.client
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from pathlib import Path

import oqs


SCHEMES = ('MAYO-2', 'Falcon-padded-512')
INPUTS = 32
VALUE = 100_000
FEE = 1_000
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mayo2_falcon_funding_key_diversity.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n < 65536:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return compact(len(data)) + data


def transaction(inputs, outputs, witnesses=None):
    vin = compact(len(inputs)) + b''.join(bytes.fromhex(txid)[::-1] + u32(vout) + b'\x00' + u32(0xffffffff) for txid, vout in inputs)
    vout = compact(len(outputs)) + b''.join(struct.pack('<Q', value) + field(script) for value, script in outputs)
    if witnesses is None:
        return u32(2) + vin + vout + u32(0)
    require(len(witnesses) == len(inputs), 'witness count')
    stacks = b''.join(compact(len(stack)) + b''.join(field(item) for item in stack) for stack in witnesses)
    return u32(2) + b'\x00\x01' + vin + vout + stacks + u32(0)


def txid(base):
    return sha(sha(base))[::-1].hex()


def program(scheme, pk):
    return b'\x60\x20' + sha(b'Sitoshi/funding-key-panel/v1\x00' + scheme.encode('ascii') + b'\x00' + pk)


def payment_digest(base, index):
    return sha(b'Sitoshi/sweep-measurement/v1\x00' + base + u32(index))


class Node:
    def __init__(self, datadir, port):
        self.cookie = datadir / 'regtest' / '.cookie'
        self.port = port

    def call(self, method, *params):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
            conn.request('POST', '/', body, {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            response = json.loads(conn.getresponse().read(), parse_float=Decimal)
            if response['error']:
                raise RuntimeError(f'{method}: {response["error"]}')
            return response['result']
        finally:
            conn.close()


@contextmanager
def private_node():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='funding-key-panel-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(datadir, port)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-networkactive=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0', f'-datadir={datadir}', f'-rpcport={port}']
        with tempfile.TemporaryFile() as log:
            proc = subprocess.Popen(args, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 35
                while True:
                    if proc.poll() is not None:
                        log.seek(0)
                        raise RuntimeError(log.read().decode(errors='replace')[-2000:])
                    try:
                        info = node.call('getblockchaininfo')
                        break
                    except (OSError, RuntimeError, http.client.HTTPException):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.15)
                require(info['chain'] == 'regtest' and info['blocks'] == 0, 'private fresh chain')
                yield node
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def make_funding(node, desc, sink, keys):
    blocks = node.call('generatetodescriptor', 101, desc)
    coinbase = node.call('getblock', blocks[0], 2)['tx'][0]
    reward = next(o for o in coinbase['vout'] if o['scriptPubKey']['hex'] == sink.hex())
    inputs = [(coinbase['txid'], reward['n'])]
    outputs = []
    offsets = {}
    for scheme in SCHEMES:
        for groups in range(1, INPUTS + 1):
            offsets[scheme, groups] = len(outputs)
            for i in range(INPUTS):
                pk = keys[scheme][i % groups][1]
                outputs.append((VALUE, program(scheme, pk)))
    change = int(reward['value'] * 100_000_000) - VALUE * len(outputs) - 100_000
    require(change > 0, 'funding balance')
    outputs.append((change, sink))
    base = transaction(inputs, outputs)
    raw = transaction(inputs, outputs, [[b'\x51']])
    blockhash = node.call('generateblock', desc, [raw.hex()])['hash']
    block = node.call('getblock', blockhash, 2)
    require(len(block['tx']) == 2, 'funding block transaction count')
    confirmed = block['tx'][1]
    require(confirmed['txid'] == txid(base), 'funding transaction identity')
    actual = [(int(o['value'] * 100_000_000), bytes.fromhex(o['scriptPubKey']['hex'])) for o in confirmed['vout']]
    require(actual == outputs, 'confirmed funding values and commitments')
    return confirmed['txid'], offsets, actual, blockhash


def build_sweep(funding_id, start, sink, keys, groups):
    inputs = [(funding_id, start + i) for i in range(INPUTS)]
    outputs = [(VALUE * INPUTS - FEE, sink)]
    base = transaction(inputs, outputs)
    stacks = []
    for i in range(INPUTS):
        signer, pk = keys[i % groups]
        sig = signer.sign(payment_digest(base, i))
        stacks.append([sig, pk] if i < groups else [sig])
    return base, transaction(inputs, outputs, stacks)


def inspect_sweep(scheme, groups, confirmed, base, raw, funding_id, start, funded, verifier, blockhash):
    require(confirmed['txid'] == txid(base) and confirmed['hash'] == txid(raw), 'confirmed sweep identity')
    require(len(confirmed['vin']) == INPUTS, 'confirmed input count')
    seen = {}
    sig_bytes = key_bytes = field_bytes = 0
    for i, vin in enumerate(confirmed['vin']):
        require((vin['txid'], vin['vout']) == (funding_id, start + i), 'input outpoint')
        amount, script = funded[vin['vout']]
        require(amount == VALUE, 'funded input value')
        stack = [bytes.fromhex(s) for s in vin['txinwitness']]
        if script in seen:
            require(len(stack) == 1, 'reference must omit key')
        else:
            require(len(stack) == 2 and program(scheme, stack[1]) == script, 'first disclosure commitment')
            seen[script] = stack[1]
            key_bytes += len(stack[1])
        require(verifier.verify(payment_digest(base, i), stack[0], seen[script]), 'native payment verification')
        sig_bytes += len(stack[0])
        field_bytes += len(compact(len(stack))) + sum(len(field(x)) for x in stack)
    weight = 3 * len(base) + len(raw)
    require(len(seen) == groups and len(raw) == len(base) + 2 + field_bytes, 'disclosure or framing mismatch')
    require((confirmed['size'], confirmed['weight'], confirmed['vsize']) == (len(raw), weight, (weight + 3) // 4), 'Core size mismatch')
    return {'scheme': scheme, 'keys': groups, 'verified_inputs': INPUTS, 'txid': confirmed['txid'], 'wtxid': confirmed['hash'], 'block': blockhash, 'base_bytes': len(base), 'signature_bytes': sig_bytes, 'disclosed_key_bytes': key_bytes, 'framing_bytes': 2 + field_bytes - sig_bytes - key_bytes, 'size': len(raw), 'weight': weight, 'vsize': confirmed['vsize']}


def summarize(rows):
    by = {(r['scheme'], r['keys']): r for r in rows}
    require(len(rows) == len(by) == 2 * INPUTS, 'matched panel size')
    require(len({r['base_bytes'] for r in rows}) == 1, 'unmatched stripped layouts')
    require(len({r['txid'] for r in rows}) == len(rows), 'duplicate sweep')
    for r in rows:
        require(r['verified_inputs'] == INPUTS and r['size'] == r['base_bytes'] + r['signature_bytes'] + r['disclosed_key_bytes'] + r['framing_bytes'], 'archived fields')
        require(r['weight'] == 3 * r['base_bytes'] + r['size'] and r['vsize'] == (r['weight'] + 3) // 4, 'archived sizes')
    result = {}
    for metric in ('weight', 'vsize'):
        delta = [by[SCHEMES[0], g][metric] - by[SCHEMES[1], g][metric] for g in range(1, INPUTS + 1)]
        require(all(a < b for a, b in zip(delta, delta[1:])), 'fixed-length key disclosure increments')
        wins = [g for g, d in enumerate(delta, 1) if d < 0]
        losses = [g for g, d in enumerate(delta, 1) if d > 0]
        require(wins and losses, 'expected both orderings from Turn 1905 controls')
        result[metric] = {'last_mayo_win_keys': max(wins), 'first_falcon_win_keys': min(losses), 'tie_keys': [g for g, d in enumerate(delta, 1) if d == 0], 'mayo_minus_falcon_by_key_count': delta}
    return result


def measure():
    sink = b'\x00\x20' + sha(b'\x51')
    rows = []
    with private_node() as node, ExitStack() as ctx:
        core = node.call('getnetworkinfo')['subversion']
        desc = node.call('getdescriptorinfo', f'raw({sink.hex()})')['descriptor']
        keys = {}
        verifiers = {}
        for scheme in SCHEMES:
            verifiers[scheme] = ctx.enter_context(oqs.Signature(scheme))
            keys[scheme] = []
            for _ in range(INPUTS):
                signer = ctx.enter_context(oqs.Signature(scheme))
                keys[scheme].append((signer, signer.generate_keypair()))
            require(len({pk for _, pk in keys[scheme]}) == INPUTS, 'distinct public keys')
        funding_id, offsets, funded, funding_block = make_funding(node, desc, sink, keys)
        for scheme in SCHEMES:
            for first in range(1, INPUTS + 1, 8):
                group_counts = list(range(first, first + 8))
                batch = [build_sweep(funding_id, offsets[scheme, g], sink, keys[scheme], g) for g in group_counts]
                bh = node.call('generateblock', desc, [raw.hex() for _, raw in batch])['hash']
                block = node.call('getblock', bh, 2)
                require(block['weight'] <= 4_000_000 and len(block['tx']) == 1 + len(batch), 'confirmed block')
                for g, (base, raw), confirmed in zip(group_counts, batch, block['tx'][1:]):
                    rows.append(inspect_sweep(scheme, g, confirmed, base, raw, funding_id, offsets[scheme, g], funded, verifiers[scheme], bh))
    return {'schema': 1, 'bitcoin_core': core, 'liboqs': oqs.oqs_version(), 'chain': 'private regtest', 'funding_txid': funding_id, 'funding_block': funding_block, 'inputs_per_sweep': INPUTS, 'outputs_per_sweep': 1, 'scope': 'Round-robin assignment of equally funded inputs. Key lookup resets per transaction. Core enforces version-16 carrier consensus. Native liboqs verifies a benchmark digest over the stripped transaction and input index. Reported WU and vbytes are physical Core sizes. Relay policy, tapleaf execution, signer privacy, work charges and admission of MAYO are outside the measurement.', 'rows': rows, 'comparison': summarize(rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='validate the archived dataset without generating new keys')
    args = parser.parse_args()
    if not args.check:
        data = measure()
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
            tmp = Path(out.name)
            try:
                json.dump(data, out, indent=2, sort_keys=True)
                out.write('\n')
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise
        try:
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    archived = json.loads(DATA.read_text(encoding='utf-8'))
    require(archived['schema'] == 1 and summarize(archived['rows']) == archived['comparison'], 'dataset replay')
    print(json.dumps({'status': 'PASS', 'action': 'check' if args.check else 'mine', 'file': str(DATA.relative_to(ROOT)), 'sha256': sha(DATA.read_bytes()).hex(), 'confirmed_sweeps': len(archived['rows']), 'native_checks_in_mining_run': sum(r['verified_inputs'] for r in archived['rows']), 'comparison': archived['comparison']}, sort_keys=True))


if __name__ == '__main__':
    main()
