"""Measure R24 snapshot selection across two real Bitcoin Core regtest branches."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


FLOOR_SAT = 2240
UNIT_CAP_SAT = 165
SAT_PER_BTC = 100_000_000
VERIFY = 'python3 implementation/regtest/legacy_p2pk_r24_snapshot_reorg.py --output benchmarks/legacy_p2pk_r24_snapshot_reorg.json'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(amount):
    scaled = Decimal(amount) * SAT_PER_BTC
    check(scaled == int(scaled), 'fractional satoshi in RPC result')
    return int(scaled)


@contextmanager
def regtest():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind must be on PATH or set in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r24-') as directory:
        with socket.socket() as reserved:
            reserved.bind(('127.0.0.1', 0))
            port = reserved.getsockname()[1]
        cookie = Path(directory, 'regtest', '.cookie')
        url = f'http://127.0.0.1:{port}'
        client = build_opener(ProxyHandler({}))
        def rpc(method, *args, wallet=False):
            token = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'id': 1, 'method': method, 'params': args}).encode()
            req = Request(url + ('/wallet/bench' if wallet else '/'), body,
                          {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            try:
                with client.open(req, timeout=60) as response:
                    reply = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            check(reply.get('error') is None, f'{method}: {reply.get("error")}')
            return reply['result']
        flags = ['-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
                 '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}',
                 f'-datadir={directory}', '-printtoconsole=0']
        process = subprocess.Popen([binary, *flags], stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 60
            while True:
                check(process.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    info = rpc('getblockchaininfo')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a fresh regtest')
            yield rpc
        finally:
            if process.poll() is None:
                try:
                    rpc('stop')
                except (OSError, URLError, RuntimeError):
                    process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def signed_payment(rpc, coin, p2pk, values, change):
    # This fixture uses one native SegWit input and short output scripts/counts.
    outputs = [(v, p2pk) for v in values]
    remainder = sats(coin['amount']) - sum(values) - 1000
    check(remainder > 0, 'insufficient fixture funding')
    outputs.append((remainder, change))
    prevout = bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', coin['vout'])
    wire = bytearray(struct.pack('<i', 2) + b'\x01' + prevout + b'\x00' + b'\xff' * 4)
    wire.append(len(outputs))
    for amount, script in outputs:
        check(len(script) < 253, 'fixture requires one-byte script lengths')
        wire.extend(struct.pack('<QB', amount, len(script)) + script)
    wire.extend(bytes(4))
    signed = rpc('signrawtransactionwithwallet', wire.hex(), wallet=True)
    check(signed['complete'], 'wallet did not sign the funding input')
    tx = rpc('decoderawtransaction', signed['hex'])
    actual = [(sats(v['value']), bytes.fromhex(v['scriptPubKey']['hex'])) for v in tx['vout']]
    check(actual == outputs, 'signed outputs differ from requested outputs')
    return {'hex': signed['hex'], 'txid': tx['txid']}


def mine(rpc, address, payments):
    block = rpc('generateblock', address, [p['hex'] for p in payments])['hash']
    observed = rpc('getblock', block, 1)['tx'][1:]
    check(observed == [p['txid'] for p in payments], 'mined transaction list mismatch')
    return block


def scan(rpc, descriptor):
    view = rpc('scantxoutset', 'start', [descriptor])
    check(view['success'] and view['bestblock'] == rpc('getbestblockhash'), 'UTXO scan tip mismatch')
    rows = sorted(({'outpoint': f"{u['txid']}:{u['vout']}", 'sat': sats(u['amount']),
                    'height': u['height']} for u in view['unspents']), key=lambda row: row['outpoint'])
    check(sum(row['sat'] for row in rows) == sats(view['total_amount']), 'scan total mismatch')
    return {'block': view['bestblock'], 'height': view['height'], 'coins': rows}


def eligible(coins, height):
    return sum(row['height'] <= height and row['sat'] >= FLOOR_SAT for row in coins)


def branch(rpc, address, descriptor, first, second, snapshot_height, extra_block=False):
    snapshot_block = mine(rpc, address, [first])
    snapshot = scan(rpc, descriptor)
    check((snapshot['height'], snapshot['block']) == (snapshot_height, snapshot_block), 'wrong snapshot')
    tip = mine(rpc, address, [second])
    if extra_block:
        tip = mine(rpc, address, [])
    final = scan(rpc, descriptor)
    check(final['block'] == tip, 'wrong branch tip')
    count = eligible(snapshot['coins'], snapshot_height)
    reconstructed = eligible(final['coins'], snapshot_height)
    check(count == reconstructed, 'birth-height reconstruction disagrees with direct snapshot')
    return {'snapshot': snapshot, 'tip': final, 'eligible_at_snapshot': count,
            'eligible_reconstructed_from_survivors': reconstructed,
            'modeled_cap_sat_per_block': UNIT_CAP_SAT * count}


def verify_selected(rpc, descriptor, snapshot_height, by_hash, expected):
    active = rpc('getblockhash', snapshot_height)
    check(by_hash[active] == expected['eligible_at_snapshot'], 'wrong cap selected after reorg')
    live = scan(rpc, descriptor)
    check(live == expected['tip'], 'restored tip or coin heights differ from original scan')
    check(eligible(live['coins'], snapshot_height) == by_hash[active], 'restored count mismatch')
    return {'tip': live['block'], 'active_snapshot_hash': active, 'eligible': by_hash[active]}


def experiment(rpc):
    version = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'bench')
    def address():
        return rpc('getnewaddress', '', 'bech32', wallet=True)
    def addrinfo(addr):
        return rpc('getaddressinfo', addr, wallet=True)
    miner = address()
    pubkey = bytes.fromhex(addrinfo(address())['pubkey'])
    check(len(pubkey) == 33, 'expected a compressed wallet key')
    script = bytes([33]) + pubkey + bytes([0xac])
    descriptor = rpc('getdescriptorinfo', f'raw({script.hex()})')['descriptor']
    change = bytes.fromhex(addrinfo(address())['scriptPubKey'])
    rpc('generatetoaddress', 110, miner)
    coins = sorted(rpc('listunspent', 101, wallet=True), key=lambda c: (c['txid'], c['vout']))
    check(len(coins) >= 3, 'need three independent mature funding coins')
    base, split, exact = [signed_payment(rpc, c, script, amounts, change)
                          for c, amounts in zip(coins[:3], [[100000], [2239, 2241], [2240, 2240]])]
    fork = mine(rpc, miner, [base])
    height = rpc('getblockcount') + 1
    a = branch(rpc, miner, descriptor, split, exact, height)
    rpc('invalidateblock', a['snapshot']['block'])
    check(rpc('getbestblockhash') == fork, 'did not return to the common parent')
    b = branch(rpc, miner, descriptor, exact, split, height, extra_block=True)
    def contents(view):
        return [(u['outpoint'], u['sat']) for u in view['coins']]
    check(contents(a['tip']) == contents(b['tip']) and len(a['tip']['coins']) == 5,
          'branches must finish with the same five tracked outpoints and values')
    for row in (a, b):
        check(len(row['snapshot']['coins']) == 3 and sum(u['sat'] for u in row['snapshot']['coins']) == 104480,
              'snapshot coin count or pooled balance is not matched')
    check([a['eligible_at_snapshot'], b['eligible_at_snapshot']] == [2, 3], 'threshold oracle failed')
    by_hash = {x['snapshot']['block']: x['eligible_at_snapshot'] for x in (a, b)}
    check(len(by_hash) == 2, 'snapshot hashes must differ')
    rpc('reconsiderblock', a['snapshot']['block'])
    selections = [verify_selected(rpc, descriptor, height, by_hash, b)]
    rpc('invalidateblock', b['snapshot']['block'])
    selections.append(verify_selected(rpc, descriptor, height, by_hash, a))
    rpc('reconsiderblock', b['snapshot']['block'])
    selections.append(verify_selected(rpc, descriptor, height, by_hash, b))
    return {'schema': 'sitoshi/r24-snapshot-reorg/1', 'result': 'PASS', 'core': version,
            'snapshot_height': height, 'common_parent': fork, 'floor_sat': FLOOR_SAT,
            'fixture_unit_cap_sat': UNIT_CAP_SAT, 'branches': {'A': a, 'B': b},
            'active_chain_reselections': selections,
            'height_only_stale_cap_error_sat_per_block': b['modeled_cap_sat_per_block'] - a['modeled_cap_sat_per_block'],
            'scope': 'Core validates the transactions and reports the active UTXOs. The benchmark applies R24 arithmetic outside Core. Every tracked coin survives to both tips. Reconstructing counts after eligible coins are spent requires additional historical evidence.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with regtest() as rpc:
        report = experiment(rpc)
    encoded = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            temporary = Path(out.name)
            out.write(encoded)
        try:
            os.replace(temporary, args.output)
        finally:
            temporary.unlink(missing_ok=True)
    print(encoded, end='')


if __name__ == '__main__':
    main()
