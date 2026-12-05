"""Replay the Turn 508 fee from archived wire bytes using Bitcoin Core's decoder."""

import hashlib
import json
import os
import re
import socket
import struct
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'benchmarks/sweep_r8_device_mined_receipt.json'
GENERATOR = ROOT / 'implementation/regtest/sweep_r8_device_mined_receipt.py'
DEST = ROOT / 'benchmarks/sweep_device8_archived_prevout_replay.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash_id(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < limit:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(raw):
    return compact(len(raw)) + raw


def sat(value):
    amount = Decimal(value) * 100_000_000
    require(amount == amount.to_integral_value(), 'fractional satoshi in Core output')
    return int(amount)


def serialize(tx):
    inputs = bytearray(compact(len(tx['vin'])))
    witness = bytearray()
    has_witness = False
    for entry in tx['vin']:
        if 'coinbase' in entry:
            inputs.extend(bytes(32) + struct.pack('<I', 0xffffffff))
            script = bytes.fromhex(entry['coinbase'])
        else:
            inputs.extend(bytes.fromhex(entry['txid'])[::-1] + struct.pack('<I', entry['vout']))
            script = bytes.fromhex(entry['scriptSig']['hex'])
        inputs.extend(field(script) + struct.pack('<I', entry['sequence']))
        stack = entry.get('txinwitness', [])
        has_witness |= bool(stack)
        witness.extend(compact(len(stack)))
        for item in stack:
            witness.extend(field(bytes.fromhex(item)))
    outputs = bytearray(compact(len(tx['vout'])))
    for index, entry in enumerate(tx['vout']):
        require(entry['n'] == index, 'unexpected Core vout numbering')
        outputs.extend(struct.pack('<q', sat(entry['value'])))
        outputs.extend(field(bytes.fromhex(entry['scriptPubKey']['hex'])))
    version = struct.pack('<I', tx['version'] & 0xffffffff)
    locktime = struct.pack('<I', tx['locktime'])
    body = bytes(inputs + outputs)
    stripped = version + body + locktime
    wire = version + b'\x00\x01' + body + witness + locktime if has_witness else stripped
    return stripped, wire


def hex_fields(obj, path='$'):
    if isinstance(obj, dict):
        for key, value in obj.items():
            yield from hex_fields(value, f'{path}.{key}')
    elif isinstance(obj, list):
        for index, value in enumerate(obj):
            yield from hex_fields(value, f'{path}[{index}]')
    elif isinstance(obj, str) and len(obj) >= 120 and len(obj) % 2 == 0 and re.fullmatch('[0-9a-fA-F]+', obj):
        yield path, obj.lower()


@contextmanager
def core_decoder():
    with tempfile.TemporaryDirectory(prefix='sitoshi-device8-decode-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', f'-datadir={tmp}', f'-rpcport={port}']
        cli = ['bitcoin-cli', *options]
        node = subprocess.Popen(['bitcoind', *options, '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            info = subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getnetworkinfo'], timeout=35)

            def decode(raw_hex):
                reply = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=raw_hex + '\n', capture_output=True, text=True, timeout=15)
                if reply.returncode:
                    if re.search(r'error code:\s*-22\b', reply.stderr):
                        return None
                    raise RuntimeError(reply.stderr.strip())
                return json.loads(reply.stdout, parse_float=Decimal)

            yield json.loads(info)['version'], decode
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def read_transactions(archive, decode):
    sources = {}
    for path, raw_hex in hex_fields(archive):
        sources.setdefault(raw_hex, []).append(path)
    records = {}
    for raw_hex, paths in sources.items():
        tx = decode(raw_hex)
        if tx is None:
            continue
        stripped, wire = serialize(tx)
        require(wire == bytes.fromhex(raw_hex), f'wire readback differs at {paths}')
        txid = hash_id(stripped)
        require(txid == tx['txid'] and hash_id(wire) == tx['hash'], f'ID mismatch at {paths}')
        require(3 * len(stripped) + len(wire) == tx['weight'], f'weight mismatch at {paths}')
        records.setdefault(txid, []).append((tx, paths))
    return records


def input_values(child, parents):
    rows = []
    seen = set()
    for item in child['vin']:
        key = (item['txid'], item['vout'])
        require(key not in seen, 'duplicate input')
        seen.add(key)
        require(key[0] in parents, 'missing funding transaction')
        outputs = parents[key[0]]['vout']
        require(0 <= key[1] < len(outputs), 'missing funding output')
        output = outputs[key[1]]
        rows.append({'txid': key[0], 'vout': key[1], 'value_sat': sat(output['value']), 'script_hex': output['scriptPubKey']['hex']})
    return rows


def self_test():
    require(compact(252).hex() == 'fc' and compact(253).hex() == 'fdfd00', 'CompactSize boundary')
    parent = {'p': {'vout': [{'value': Decimal('0.00000001'), 'scriptPubKey': {'hex': '51'}}]}}
    good = {'txid': 'p', 'vout': 0}
    require(input_values({'vin': [good]}, parent)[0]['value_sat'] == 1, 'one-satoshi control')
    for items, reason in [([good, good], 'duplicate input'), ([dict(good, txid='q')], 'missing funding transaction'), ([dict(good, vout=1)], 'missing funding output')]:
        try:
            input_values({'vin': items}, parent)
        except ValueError as exc:
            require(str(exc) == reason, 'unexpected control result')
        else:
            raise ValueError(f'control passed unexpectedly: {reason}')


def replay(records):
    # Identify the graph before inspecting fees or weights. Stripped and witness
    # serializations of a transaction share the same funding relationships.
    txs = {key: variants[0][0] for key, variants in records.items()}
    pairs = []
    for txid, child in txs.items():
        parents = {item.get('txid') for item in child['vin']}
        if len(parents) == 1:
            funding_id = next(iter(parents))
            if funding_id in txs and len(txs[funding_id]['vin']) == 2:
                pairs.append((funding_id, txid))
    require(len(pairs) == 1, f'expected one archived spend of the two-input funding transaction, found {pairs}; decoded txids {sorted(txs)}')
    funding_id, child_id = pairs[0]
    child = txs[child_id]
    inputs = input_values(child, txs)
    outputs = [{'vout': entry['n'], 'value_sat': sat(entry['value']), 'script_hex': entry['scriptPubKey']['hex']} for entry in child['vout']]
    input_sat = sum(row['value_sat'] for row in inputs)
    output_sat = sum(row['value_sat'] for row in outputs)
    fee = input_sat - output_sat
    require(fee == 10_280, f'archived spend fee differs from Turn 508: {fee}')
    variants = [{'archive_paths': paths, 'wtxid': tx['hash'], 'weight_wu': tx['weight']} for tx, paths in records[child_id] if any('txinwitness' in entry for entry in tx['vin'])]
    for variant in variants:
        require(variant['weight_wu'] == 4150, f'unexpected archived witness weight: {variant}')
    return {'funding_txid': funding_id, 'funding_archive_paths': [p for _, paths in records[funding_id] for p in paths], 'funding_input_count': len(txs[funding_id]['vin']), 'spend_txid': child_id, 'spend_archive_paths': [p for _, paths in records[child_id] for p in paths], 'spent_prevouts': inputs, 'spend_outputs': outputs, 'input_sat': input_sat, 'output_sat': output_sat, 'fee_sat': fee, 'full_witness_serializations_present': variants}


def main():
    self_test()
    if not SOURCE.is_file():
        subprocess.run([sys.executable, str(GENERATOR)], cwd=ROOT, check=True, timeout=180)
    raw = SOURCE.read_bytes()
    with core_decoder() as (version, decode):
        result = replay(read_transactions(json.loads(raw), decode))
    result.update(schema='sitoshi/device8-archived-prevout-replay/1', core_version=version, source=str(SOURCE.relative_to(ROOT)), source_sha256=hashlib.sha256(raw).hexdigest(), scope='Archived funding and spend bytes. Mining and Device8 authorization are evidenced by Turn 508. An empty witness list means this replay establishes only the stripped transaction and its fee.')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as stream:
        temporary = stream.name
        try:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write('\n')
        except BaseException:
            stream.close()
            os.unlink(temporary)
            raise
    try:
        os.replace(temporary, DEST)
    finally:
        Path(temporary).unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DEST.relative_to(ROOT)), 'source_sha256': result['source_sha256'], 'core_version': version, 'spend_txid': result['spend_txid'], 'input_sat': result['input_sat'], 'output_sat': result['output_sat'], 'fee_sat': result['fee_sat'], 'witness_variants_checked': len(result['full_witness_serializations_present'])}, sort_keys=True))


if __name__ == '__main__':
    main()
