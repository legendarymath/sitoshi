"""Measure complete independent payments at the weight of four Falcon payments.

An unassigned witness-v2 program carries a SHA256 public-key commitment on a
private stock regtest chain. The benchmark checks its lab authorization rule
with liboqs. Core supplies transaction serialization, mining and block weight.
The Falcon baseline uses the fixed-size signature selected by SIT-BIP-0002.
Neither carrier implements the proposed tapleaf. Timings cover stock liboqs
verification through its Python binding with reusable verifier contexts.
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sqisign_falcon_equal_block_payment_panel.json'
FALCON = 'Falcon-padded-512'
DOMAIN = b'Sitoshi/regtest/equal-block-payments/v1\x00'
FEE = 1000
ROUNDS = 16


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('quantity outside fixture range')


def field(data):
    return compact(len(data)) + data


def program(pk):
    return b'\x52\x20' + sha(pk)


def payment_parts(row):
    pk = bytes.fromhex(row['pk'])
    amount = row['funding_sats']
    require(amount > FEE, 'funding does not cover fee')
    outpoint = bytes.fromhex(row['funding_txid'])[::-1] + row['vout'].to_bytes(4, 'little')
    txin = outpoint + b'\x00' + b'\xff' * 4
    output = (amount - FEE).to_bytes(8, 'little') + field(program(pk))
    body = b'\x01' + txin + b'\x01' + output
    version = (2).to_bytes(4, 'little')
    lock = bytes(4)
    stripped = version + body + lock
    msg = sha(DOMAIN + field(row['algorithm'].encode('ascii')) + amount.to_bytes(8, 'little') + field(program(pk)) + stripped)
    return stripped, msg, version, body, lock


def payment(row):
    stripped, msg, version, body, lock = payment_parts(row)
    pk = bytes.fromhex(row['pk'])
    sig = bytes.fromhex(row['signature'])
    raw = version + b'\x00\x01' + body + b'\x02' + field(sig) + field(pk) + lock
    return raw, stripped, msg, sig, pk


def library_version():
    fn = getattr(oqs, 'oqs_version', None)
    return str(fn()) if callable(fn) else 'unreported'


def mechanisms():
    enabled = oqs.get_enabled_sig_mechanisms()
    require(FALCON in enabled, 'fixed-length Falcon mechanism unavailable')
    candidates = []
    for name in sorted(enabled):
        if 'sqisign' not in name.lower():
            continue
        with oqs.Signature(name) as verifier:
            p = verifier.details['length_public_key']
            s = verifier.details['length_signature']
        if p + len(compact(p)) + s + len(compact(s)) == 285:
            candidates.append(name)
    if 'SQIsign-p324-3' in candidates:
        return 'SQIsign-p324-3'
    require(len(candidates) == 1, f'could not identify one enabled SQIsign row matching the archived 285-byte disclosure: {candidates}')
    return candidates[0]


@contextmanager
def private_node(directory):
    daemon = shutil.which('bitcoind')
    cli = shutil.which('bitcoin-cli')
    require(daemon and cli, 'bitcoind and bitcoin-cli required')
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    opts = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
    proc = subprocess.Popen([daemon, *opts, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(method, *args):
        cmd = [cli, *opts, '-rpcconnect=127.0.0.1', '-rpcwait', '-rpcwaittimeout=30', method, *map(str, args)]
        return subprocess.check_output(cmd, text=True, timeout=90).strip()

    try:
        info = json.loads(rpc('getblockchaininfo'))
        require(info['chain'] == 'regtest' and info['blocks'] == 0 and proc.poll() is None, 'expected a fresh private regtest chain')
        yield rpc
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def descriptor(rpc, script):
    return json.loads(rpc('getdescriptorinfo', 'raw(' + script.hex() + ')'))['descriptor']


def fund_and_sign(rpc, name):
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        script = program(pk)
        block_hash, = json.loads(rpc('generatetodescriptor', 1, descriptor(rpc, script)))
        coinbase = json.loads(rpc('getblock', block_hash, 2), parse_float=Decimal)['tx'][0]
        match, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == script.hex()]
        sats = Decimal(match['value']) * 100000000
        require(sats == sats.to_integral_value(), 'sub-satoshi funding value')
        row = {'algorithm': name, 'funding_txid': coinbase['txid'], 'vout': match['n'], 'funding_sats': int(sats), 'pk': pk.hex()}
        row['signature'] = signer.sign(payment_parts(row)[1]).hex()
    return row


def tx_weight(row):
    raw, stripped, *_ = payment(row)
    return 3 * len(stripped) + len(raw)


def mine(rpc, destination, rows):
    txs = [payment(row)[0].hex() for row in rows]
    result = json.loads(rpc('generateblock', destination, json.dumps(txs)))
    h = result['hash']
    block = json.loads(rpc('getblock', h, 2))
    return {'hash': h, 'height': block['height'], 'weight': block['weight'], 'size': block['size'], 'strippedsize': block['strippedsize'], 'wire_hex': rpc('getblock', h, 0), 'transactions': [{k: tx[k] for k in ('txid', 'hash', 'weight')} for tx in block['tx']]}


def merkle_root(ids):
    layer = [bytes.fromhex(i)[::-1] for i in ids]
    while len(layer) > 1:
        if len(layer) % 2:
            layer.append(layer[-1])
        layer = [hash256(layer[i] + layer[i+1]) for i in range(0, len(layer), 2)]
    return layer[0]


def inspect_block(rows, block):
    entries = block['transactions']
    wire = bytes.fromhex(block['wire_hex'])
    require(len(entries) == len(rows) + 1, 'unexpected transaction count')
    prefix = compact(len(entries))
    require(wire[80:80+len(prefix)] == prefix, 'transaction count on wire differs')
    require(hash256(wire[:80])[::-1].hex() == block['hash'], 'block header hash mismatch')
    require(merkle_root([e['txid'] for e in entries]) == wire[36:68], 'header transaction Merkle root mismatch')
    raw_payments = []
    for row, entry in zip(rows, entries[1:]):
        raw, stripped, *_ = payment(row)
        raw_payments.append(raw)
        require(hash256(raw)[::-1].hex() == entry['hash'], 'Core witness transaction ID mismatch')
        require(hash256(stripped)[::-1].hex() == entry['txid'], 'Core transaction ID mismatch')
        require(tx_weight(row) == entry['weight'], 'individual payment weight mismatch')
    require(wire.endswith(b''.join(raw_payments)), 'mined payment bytes or order differ')
    overhead = 4 * (80 + len(prefix)) + entries[0]['weight']
    require(overhead + sum(tx_weight(r) for r in rows) == block['weight'], 'block weight reconstruction failed')
    require(len(wire) == block['size'] and len(wire) + 3 * block['strippedsize'] == block['weight'], 'Core block size fields disagree')
    return overhead


def verify_group(verifier, fixtures):
    for msg, sig, pk in fixtures:
        if not verifier.verify(msg, sig, pk):
            raise ValueError('stock verifier rejected funded payment')


def inspect(data, measure=False):
    groups, blocks = data['groups'], data['blocks']
    all_rows = [r for rows in groups.values() for r in rows]
    require(len({r['pk'] for r in all_rows}) == len(all_rows), 'repeated receiving key')
    require(len({(r['funding_txid'], r['vout']) for r in all_rows}) == len(all_rows), 'funding outpoint reused')
    require(len({payment_parts(r)[1] for r in all_rows}) == len(all_rows), 'repeated authorization digest')
    overheads = [inspect_block(groups[k], blocks[k]) for k in ('falcon', 'sqi_fit', 'sqi_next')]
    require(len(set(overheads)) == 1, 'coinbase or block framing changed across the comparison')
    sqi = data['sqi_algorithm']
    require(len(groups['falcon']) == 4 and len(groups['sqi_next']) == len(groups['sqi_fit']) + 1, 'panel counts differ')
    require({r['algorithm'] for r in groups['falcon']} == {FALCON}, 'wrong Falcon row')
    require({r['algorithm'] for r in groups['sqi_fit'] + groups['sqi_next']} == {sqi}, 'wrong SQIsign row')
    require(all(len(bytes.fromhex(r['signature'])) == 666 and len(bytes.fromhex(r['pk'])) == 897 for r in groups['falcon']), 'Falcon field sizes differ')
    sqi_weights = {tx_weight(r) for r in groups['sqi_fit'] + groups['sqi_next']}
    require(len(sqi_weights) == 1, 'SQIsign payments differ in serialized weight')
    weights = {k: b['weight'] for k, b in blocks.items()}
    require(weights['sqi_fit'] <= weights['falcon'] < weights['sqi_next'], 'mined blocks do not bracket the Falcon weight')
    fixtures = {k: [payment(r)[2:] for r in rows] for k, rows in groups.items()}
    with oqs.Signature(FALCON) as f, oqs.Signature(sqi) as s:
        handles = {'falcon': f, 'sqi_fit': s, 'sqi_next': s}
        for k, fixture in fixtures.items():
            verify_group(handles[k], fixture)
        if measure:
            pairs = []
            for i in range(ROUNDS):
                order = ['falcon', 'sqi_fit'] if i % 2 == 0 else ['sqi_fit', 'falcon']
                ns = {}
                for k in order:
                    start = time.thread_time_ns()
                    verify_group(handles[k], fixtures[k])
                    ns[k] = time.thread_time_ns() - start
                pairs.append({'order': order, 'thread_ns': ns})
            data['pairs'] = pairs
    pairs = data['pairs']
    require(len(pairs) == ROUNDS, 'incomplete CPU panel')
    for i, pair in enumerate(pairs):
        want = ['falcon', 'sqi_fit'] if i % 2 == 0 else ['sqi_fit', 'falcon']
        require(pair['order'] == want and all(pair['thread_ns'][k] > 0 for k in want), 'invalid timing pair')
    ratios = [p['thread_ns']['sqi_fit'] / p['thread_ns']['falcon'] for p in pairs]
    return {'payments': {k: len(v) for k, v in groups.items()}, 'mined_block_wu': weights, 'common_block_overhead_wu': overheads[0], 'remaining_wu_at_fit': weights['falcon'] - weights['sqi_fit'], 'one_more_over_budget_wu': weights['sqi_next'] - weights['falcon'], 'median_group_verify_ms': {k: statistics.median(p['thread_ns'][k] for p in pairs) / 1000000 for k in ('falcon', 'sqi_fit')}, 'median_paired_sqi_to_falcon_cpu_ratio': statistics.median(ratios)}


def collect():
    sqi = mechanisms()
    cpu = min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory(prefix='sitoshi-equal-block-') as directory, private_node(directory) as rpc:
        core = json.loads(rpc('getnetworkinfo'))['subversion']
        falcon = [fund_and_sign(rpc, FALCON) for _ in range(4)]
        first = fund_and_sign(rpc, sqi)
        n = sum(tx_weight(r) for r in falcon) // tx_weight(first)
        require(1 <= n <= 32, 'observed boundary outside fixture size guard')
        sqi_rows = [first] + [fund_and_sign(rpc, sqi) for _ in range(2 * n)]
        groups = {'falcon': falcon, 'sqi_fit': sqi_rows[:n], 'sqi_next': sqi_rows[n:]}
        destination = descriptor(rpc, program(bytes.fromhex(falcon[0]['pk'])))
        rpc('generatetodescriptor', 150, destination)
        blocks = {k: mine(rpc, destination, rows) for k, rows in groups.items()}
    os.sched_setaffinity(0, {cpu})
    data = {'schema': 1, 'sqi_algorithm': sqi, 'core': core, 'liboqs': library_version(), 'platform': platform.platform(), 'pinned_cpu': cpu, 'clock': 'thread_time_ns', 'scope': 'Private witness-v2 carrier. Core validates the blocks. Stock liboqs checks the lab payment digest separately. Timings exclude parsing, hashing the transaction and Core validation.', 'groups': groups, 'blocks': blocks}
    data['result'] = inspect(data, measure=True)
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['measure', 'replay'])
    mode = parser.parse_args().mode
    if mode == 'measure':
        data = collect()
        require(inspect(data) == data['result'], 'in-memory receipt failed replay')
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
            json.dump(data, out, indent=2, sort_keys=True, allow_nan=False)
            out.write('\n')
            tmp = out.name
        os.replace(tmp, DATA)
    data = json.loads(DATA.read_text(encoding='utf-8'))
    result = inspect(data)
    require(result == data['result'], 'saved result differs on replay')
    print(json.dumps({'status': 'PASS', 'mode': mode, 'algorithm': data['sqi_algorithm'], 'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': sha(DATA.read_bytes()).hex(), **result}, sort_keys=True))


if __name__ == '__main__':
    main()
