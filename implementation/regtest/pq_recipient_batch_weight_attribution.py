"""Measure the interaction between PQ disclosure size and ordinary payout batching.

Run from the repository root. Use --replay to validate the published dataset.
All nodes and keys are private regtest fixtures. Core checks the blocks. This
program separately checks the PQ authorization carried in a native v2 witness.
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
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

import oqs


DATA = Path('benchmarks/pq_recipient_batch_weight_attribution.json')
SCHEMES = {'falcon': 'Falcon-padded-512', 'sqi': 'SQIsign-p324-3'}
CASES = [('falcon', 256), ('falcon', 2), ('sqi', 256), ('sqi', 2)]
PAY = 100_000
FEE = 1_000  # Per recipient, held fixed across layouts.
COIN = 100_000_000
U32 = struct.Struct('<I').pack
U64 = struct.Struct('<Q').pack


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + U32(n)
    return b'\xff' + U64(n)


def field(data):
    return compact(len(data)) + data


def payout(i):
    # Unique, reproducible regtest P2WSH destinations with known witness scripts.
    redeem = b'\x02' + struct.pack('<H', i) + b'\x75\x51'
    return b'\x00\x20' + sha(redeem)


def carrier(scheme, pk):
    return b'\x52\x20' + sha(b'Sitoshi/payout-key/v1\x00' + field(scheme.encode()) + field(pk))


def output(amount, script):
    return U64(amount) + field(script)


def transaction(txid, index, outputs, script_sig=b'', witness=()):
    vin = bytes.fromhex(txid)[::-1] + U32(index) + field(script_sig) + U32(0xffffffff)
    body = compact(1) + vin + compact(len(outputs)) + b''.join(output(*o) for o in outputs)
    stack = compact(len(witness)) + b''.join(field(x) for x in witness)
    return U32(2) + (b'\x00\x01' if witness else b'') + body + (stack if witness else b'') + U32(0)


def authorization(scheme, amount, script, stripped):
    # Experiment-specific signature digest. It binds the full stripped payment,
    # the actual prevout value and script, and the signature suite.
    return sha(b'Sitoshi/payout-weight/v1\x00' + field(scheme.encode()) + output(amount, script) + stripped)


def miner_destination():
    redeem_hash = hashlib.new('ripemd160', sha(b'\x51')).digest()
    payload = b'\xc4' + redeem_hash
    n = int.from_bytes(payload + hash256(payload)[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    address = ''
    while n:
        n, digit = divmod(n, 58)
        address = alphabet[digit] + address
    return address, b'\xa9\x14' + redeem_hash + b'\x87'


@contextmanager
def node():
    binary = os.getenv('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH and BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-payout-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-disablewallet=1', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={tmp}']
        proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        cookie = Path(tmp, 'regtest', '.cookie')

        def rpc(method, *params):
            token = base64.b64encode(cookie.read_bytes().strip()).decode()
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=120)
            try:
                conn.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}), {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
                response = conn.getresponse()
                result = json.loads(response.read(), parse_float=Decimal)
                if result.get('error'):
                    raise RuntimeError(f'{method}: {result["error"]}')
                return result['result']
            finally:
                conn.close()

        try:
            deadline = time.monotonic() + 60
            while True:
                check(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    if rpc('getblockchaininfo')['chain'] == 'regtest':
                        break
                except (OSError, ValueError, RuntimeError, http.client.HTTPException):
                    pass
                check(time.monotonic() < deadline, 'private regtest RPC did not start')
                time.sleep(0.1)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, ValueError, RuntimeError, http.client.HTTPException):
                    proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def algorithm_names():
    enabled = {name.lower(): name for name in oqs.get_enabled_sig_mechanisms()}
    return {key: enabled[name.lower()] for key, name in SCHEMES.items()}


def groups(count):
    width = 256 // count
    return [range(start, start + width) for start in range(0, 256, width)]


def sat(value):
    units = Decimal(value) * COIN
    check(units == int(units), 'fractional satoshi in RPC output')
    return int(units)


def mine(rpc, names):
    address, change_script = miner_destination()
    history = rpc('generatetoaddress', 101, address)
    coin = rpc('getblock', history[0], 2)['tx'][0]
    coin_out = next(o for o in coin['vout'] if o['scriptPubKey']['hex'] == change_script.hex())
    funding_outputs = []
    cells = []
    for scheme, count in CASES:
        keys = []
        for recipients in groups(count):
            with oqs.Signature(names[scheme]) as signer:
                pk = signer.generate_keypair()
                keys.append((len(funding_outputs), pk, signer.export_secret_key()))
            funding_outputs.append((len(recipients) * (PAY + FEE), carrier(scheme, pk)))
        cells.append(keys)
    change = sat(coin_out['value']) - sum(amount for amount, _ in funding_outputs) - 2000
    check(change > 0, 'insufficient regtest funding')
    funding_outputs.append((change, change_script))
    funding = transaction(coin['txid'], coin_out['n'], funding_outputs, script_sig=b'\x01\x51')
    history.append(rpc('generateblock', address, [funding.hex()])['hash'])
    funding_id = hash256(funding)[::-1].hex()
    for (scheme, count), keys in zip(CASES, cells, strict=True):
        txs = []
        for recipients, (index, pk, sk) in zip(groups(count), keys, strict=True):
            outs = [(PAY, payout(i)) for i in recipients]
            stripped = transaction(funding_id, index, outs)
            message = authorization(scheme, *funding_outputs[index], stripped)
            with oqs.Signature(names[scheme], secret_key=sk) as signer:
                signature = signer.sign(message)
            txs.append(transaction(funding_id, index, outs, witness=(pk, signature)).hex())
        history.append(rpc('generateblock', address, txs)['hash'])
    return [rpc('getblock', block_hash, 0) for block_hash in history]


def inspect_chain(rpc, names):
    check(rpc('getblockcount') == 102 + len(CASES), 'unexpected replay height')
    funding_block = rpc('getblock', rpc('getblockhash', 102), 2)
    check(len(funding_block['tx']) == 2, 'unexpected funding block contents')
    funding = funding_block['tx'][1]
    check(len(funding['vout']) == 1 + sum(n for _, n in CASES), 'funding output count')
    cells = {}
    next_index = 0
    for height, (scheme, count) in enumerate(CASES, 103):
        block = rpc('getblock', rpc('getblockhash', height), 2)
        coinbase, *payments = block['tx']
        check(len(payments) == count, 'unexpected number of mined payouts')
        weight = stripped_bytes = witness_bytes = key_bytes = sig_bytes = fees = 0
        seen_keys = set()
        with oqs.Signature(names[scheme]) as verifier:
            for tx, recipients in zip(payments, groups(count), strict=True):
                check(len(tx['vin']) == 1, 'input count')
                vin = tx['vin'][0]
                check((vin['txid'], vin['vout']) == (funding['txid'], next_index), 'spent outpoint')
                prev = funding['vout'][next_index]
                pk, signature = map(bytes.fromhex, vin['txinwitness'])
                check(pk not in seen_keys, 'repeated funding key within cell')
                seen_keys.add(pk)
                prev_script = bytes.fromhex(prev['scriptPubKey']['hex'])
                check(prev_script == carrier(scheme, pk), 'funding key commitment')
                expected = [(PAY, payout(i)) for i in recipients]
                actual = [(sat(o['value']), bytes.fromhex(o['scriptPubKey']['hex'])) for o in tx['vout']]
                check(actual == expected, 'recipient script, amount or order changed')
                amount = sat(prev['value'])
                check(amount == len(actual) * (PAY + FEE), 'incorrect funding value')
                stripped = transaction(funding['txid'], next_index, actual)
                full = transaction(funding['txid'], next_index, actual, witness=(pk, signature))
                check(hash256(stripped)[::-1].hex() == tx['txid'] and hash256(full)[::-1].hex() == tx['hash'], 'txid or wtxid disagrees with Core')
                check(verifier.verify(authorization(scheme, amount, prev_script, stripped), signature, pk), 'PQ signature rejected')
                if not recipients.start:
                    changed = [(PAY + 1, actual[0][1]), *actual[1:]]
                    other = transaction(funding['txid'], next_index, changed)
                    check(not verifier.verify(authorization(scheme, amount, prev_script, other), signature, pk), 'amount-binding control failed')
                w = len(full) + 3 * len(stripped)
                check((len(full), w, (w + 3) // 4) == (tx['size'], tx['weight'], tx['vsize']), 'per-payment Core size mismatch')
                weight += w
                stripped_bytes += len(stripped)
                witness_bytes += len(full) - len(stripped)
                key_bytes += len(pk)
                sig_bytes += len(signature)
                fees += amount - sum(value for value, _ in actual)
                next_index += 1
        framing = 4 * (80 + len(compact(1 + count)))
        check(fees == 256 * FEE, 'aggregate fee changed')
        check(weight + framing + coinbase['weight'] == block['weight'], 'block weight reconstruction')
        check(block['weight'] == 3 * block['strippedsize'] + block['size'] <= 4_000_000, 'Core block sizes disagree')
        cells[f'{scheme}/{count}'] = dict(block_hash=block['hash'], block_wu=block['weight'], block_bytes=block['size'], block_stripped_bytes=block['strippedsize'], payment_wu=weight, payment_stripped_bytes=stripped_bytes, payment_witness_bytes=witness_bytes, pubkey_bytes=key_bytes, signature_bytes=sig_bytes, coinbase_wu=coinbase['weight'], block_framing_wu=framing, fee_sat=fees, recipient_count=256, input_count=count)
    def delta(left, right):
        return cells[left]['block_wu'] - cells[right]['block_wu']
    effects = dict(batching_falcon=delta('falcon/256', 'falcon/2'), batching_sqi=delta('sqi/256', 'sqi/2'), switch_to_sqi_at_256=delta('falcon/256', 'sqi/256'), switch_to_sqi_at_2=delta('falcon/2', 'sqi/2'), total=delta('falcon/256', 'sqi/2'))
    effects['interaction'] = effects['batching_falcon'] - effects['batching_sqi']
    check(effects['interaction'] == effects['switch_to_sqi_at_256'] - effects['switch_to_sqi_at_2'], 'factorial interaction mismatch')
    check(effects['total'] == effects['batching_falcon'] + effects['switch_to_sqi_at_2'], 'attribution does not close')
    return {'cells': cells, 'weight_saved_wu': effects}


def replay(record, names):
    check(record['schema'] == 1 and len(record['blocks_hex']) == 102 + len(CASES), 'archive schema or length')
    with node() as rpc:
        for height, raw in enumerate(record['blocks_hex'], 1):
            result = rpc('submitblock', raw)
            check(result is None, f'archived block {height}: {result}')
        measured = inspect_chain(rpc, names)
    check(measured == record['results'], 'replayed metrics disagree with archive')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    names = algorithm_names()
    if args.replay:
        record = json.loads(DATA.read_text())
        replay(record, names)
    else:
        with node() as rpc:
            blocks = mine(rpc, names)
            record = dict(schema=1, core=rpc('getnetworkinfo')['subversion'], liboqs=oqs.oqs_version(), algorithms=names, scope='Stock Core BIP141 weights. Research witness v2 carries [pk, signature]. PQ checks run separately. Each input exactly funds its payouts and fee. No change output in payout transactions.', results=inspect_chain(rpc, names), blocks_hex=blocks)
        replay(record, names)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, suffix='.tmp', delete=False) as f:
            tmp = Path(f.name)
            try:
                json.dump(record, f, sort_keys=True, indent=2)
                f.write('\n')
            except BaseException:
                f.close()
                tmp.unlink(missing_ok=True)
                raise
        os.replace(tmp, DATA)
    print(json.dumps({'status': 'PASS', 'mode': 'replay' if args.replay else 'mine_and_replay', 'dataset': str(DATA), 'dataset_sha256': sha(DATA.read_bytes()).hex(), 'block_wu': {k: v['block_wu'] for k, v in record['results']['cells'].items()}, 'weight_saved_wu': record['results']['weight_saved_wu']}, sort_keys=True))


if __name__ == '__main__':
    main()
