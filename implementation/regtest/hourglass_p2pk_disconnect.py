"""Check SIT-BIP-0401 R5 tag persistence against a private Bitcoin Core regtest.

The index covers one compressed P2PK script. Seed its activation snapshot from
Core, follow actual block transaction order, and persist net per-block undo.
Run from any directory with python3 and bitcoind on PATH.
"""

import base64
import hashlib
import json
import os
import shutil
import socket
import sqlite3
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import closing, contextmanager
from decimal import Decimal
from pathlib import Path


COIN = 100_000_000
DEPOSIT = 4 * COIN
FEE = 2_000
# Scalar one is a public test fixture. The node has a fresh datadir and no peers.
PUBKEY = '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
SCRIPT = '21' + PUBKEY + 'ac'
ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'benchmarks' / 'hourglass_p2pk_disconnect.json'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def fixture_wif():
    body = bytes([239]) + (1).to_bytes(32, 'big') + bytes([1])
    checksum = hashlib.sha256(hashlib.sha256(body).digest()).digest()[:4]
    number = int.from_bytes(body + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = alphabet[digit] + result
    return result


class Rpc:
    def __init__(self, port, cookie):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = cookie
        self.http = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        url = self.url + ('/wallet/funder' if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        request = urllib.request.Request(url, json.dumps({'id': 1, 'method': method, 'params': params}).encode(), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with self.http.open(request, timeout=90) as response:
                reply = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as error:
            raise RuntimeError(f'{method} HTTP {error.code}: {error.read().decode(errors="replace")}') from error
        require(reply.get('error') is None, f'{method}: {reply.get("error")}')
        return reply['result']


@contextmanager
def private_node(datadir):
    executable = shutil.which('bitcoind')
    require(executable, 'bitcoind missing from PATH')
    with socket.socket() as reservation:
        reservation.bind(('127.0.0.1', 0))
        port = reservation.getsockname()[1]
    rpc = Rpc(port, datadir / 'regtest' / '.cookie')
    args = [executable, f'-datadir={datadir}', '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0', '-daemon=0', f'-rpcport={port}', '-fallbackfee=0.0002']
    with (datadir / 'startup.log').open('w+') as log:
        process = subprocess.Popen(args, stdout=log, stderr=log)
        try:
            deadline = time.monotonic() + 60
            while True:
                if process.poll() is not None:
                    log.seek(0)
                    raise RuntimeError('bitcoind exited during startup: ' + log.read()[-1500:])
                try:
                    info = rpc.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a fresh regtest')
            yield rpc
        finally:
            if process.poll() is None:
                try:
                    rpc.call('stop')
                except (OSError, RuntimeError):
                    process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def outpoint(txid, index):
    return f'{txid}:{index}'


def sat(value):
    scaled = Decimal(value) * COIN
    require(scaled == int(scaled), 'fractional satoshi from Core')
    return int(scaled)


def scan(rpc):
    result = rpc.call('scantxoutset', 'start', ['raw(' + SCRIPT + ')'])
    require(result['success'], 'Core UTXO scan failed')
    coins = {outpoint(row['txid'], row['vout']): sat(row['amount']) for row in result['unspents']}
    return result['bestblock'], coins


def wire_tx(parent, value):
    # The funding template has zero inputs. fundrawtransaction receives iswitness=false.
    inputs = b'\x00'
    if parent is not None:
        txid, index = parent.split(':')
        inputs = b'\x01' + bytes.fromhex(txid)[::-1] + struct.pack('<I', int(index)) + b'\x00' + b'\xff' * 4
    script = bytes.fromhex(SCRIPT)
    output = struct.pack('<Q', value) + bytes([len(script)]) + script
    return (struct.pack('<I', 2) + inputs + b'\x01' + output + b'\x00' * 4).hex()


def deposit(rpc):
    funded = rpc.call('fundrawtransaction', wire_tx(None, DEPOSIT), {'fee_rate': 2}, False, wallet=True)
    signed = rpc.call('signrawtransactionwithwallet', funded['hex'], wallet=True)
    require(signed['complete'], 'funding wallet did not finish signing')
    decoded = rpc.call('decoderawtransaction', signed['hex'])
    matches = [v['n'] for v in decoded['vout'] if v['scriptPubKey']['hex'] == SCRIPT and sat(v['value']) == DEPOSIT]
    require(len(matches) == 1, 'expected one P2PK deposit')
    txid = rpc.call('sendrawtransaction', signed['hex'])
    return outpoint(txid, matches[0])


def spend(rpc, parent, value):
    signed = rpc.call('signrawtransactionwithkey', wire_tx(parent, value), [fixture_wif()])
    require(signed['complete'], 'P2PK signature incomplete')
    return outpoint(rpc.call('sendrawtransaction', signed['hex']), 0)


def initialize(path, tip, coins):
    with closing(sqlite3.connect(path)) as db, db:
        db.execute('CREATE TABLE meta (id INTEGER PRIMARY KEY CHECK(id=1), tip TEXT NOT NULL)')
        db.execute('CREATE TABLE tags (coin TEXT PRIMARY KEY, value INTEGER NOT NULL)')
        db.execute('CREATE TABLE undo (block TEXT PRIMARY KEY, parent TEXT, added TEXT, removed TEXT)')
        db.execute('INSERT INTO meta VALUES (1, ?)', (tip,))
        db.executemany('INSERT INTO tags VALUES (?, ?)', coins.items())


def state(db):
    return db.execute('SELECT tip FROM meta WHERE id=1').fetchone()[0], dict(db.execute('SELECT coin,value FROM tags'))


def replace_coins(db, removed, added):
    for key, value in removed.items():
        cursor = db.execute('DELETE FROM tags WHERE coin=? AND value=?', (key, value))
        require(cursor.rowcount == 1, 'stored coin disagrees with block delta')
    db.executemany('INSERT INTO tags VALUES (?, ?)', added.items())


def connect(path, block):
    with closing(sqlite3.connect(path)) as db, db:
        tip, before = state(db)
        require(block['previousblockhash'] == tip, 'index and block parent disagree')
        after = before.copy()
        flows = {}
        for tx in block['tx']:
            hits = [outpoint(v['txid'], v['vout']) for v in tx['vin'] if 'txid' in v and outpoint(v['txid'], v['vout']) in after]
            if not hits:
                continue
            tagged_in = sum(after.pop(key) for key in hits)
            change = {outpoint(tx['txid'], v['n']): sat(v['value']) for v in tx['vout'] if v['scriptPubKey']['hex'] == SCRIPT}
            after.update(change)
            flows[tx['txid']] = max(0, tagged_in - sum(change.values()))
        require(sum(flows.values()) <= COIN, 'fixture exceeds the R5 block allowance')
        added = {k: after[k] for k in after.keys() - before.keys()}
        removed = {k: before[k] for k in before.keys() - after.keys()}
        replace_coins(db, removed, added)
        db.execute('INSERT INTO undo VALUES (?, ?, ?, ?)', (block['hash'], tip, json.dumps(added, sort_keys=True), json.dumps(removed, sort_keys=True)))
        db.execute('UPDATE meta SET tip=? WHERE id=1', (block['hash'],))
        return {'flow_sat_by_txid': flows, 'added': added, 'removed': removed}


def disconnect(path, block_hash):
    with closing(sqlite3.connect(path)) as db, db:
        tip, _ = state(db)
        require(tip == block_hash, 'disconnect requires the indexed tip')
        parent, added, removed = db.execute('SELECT parent,added,removed FROM undo WHERE block=?', (block_hash,)).fetchone()
        replace_coins(db, json.loads(added), json.loads(removed))
        db.execute('DELETE FROM undo WHERE block=?', (block_hash,))
        db.execute('UPDATE meta SET tip=? WHERE id=1', (parent,))


def checkpoint(rpc, path, name, expected_live, expected_tagged):
    core_tip, live = scan(rpc)
    with closing(sqlite3.connect(path)) as db:
        index_tip, tagged = state(db)
    require(index_tip == core_tip, name + ': index tip differs from Core')
    require(live == expected_live, name + ': unexpected Core UTXOs')
    require(tagged == expected_tagged, name + ': incorrect R5 tags')
    require(all(live.get(k) == v for k, v in tagged.items()), name + ': indexed coin missing from Core')
    return {'phase': name, 'block': core_tip, 'core_p2pk_coins_sat': live, 'indexed_tagged_coins_sat': tagged}


def exercise(rpc, path):
    rpc.call('createwallet', 'funder')
    miner = rpc.call('getnewaddress', '', 'bech32', wallet=True)

    def mine(count=1):
        return rpc.call('generatetoaddress', count, miner)[-1]

    mine(101)
    early = deposit(rpc)
    activation = mine()
    tip, seeds = scan(rpc)
    require(tip == activation and seeds == {early: DEPOSIT}, 'unexpected activation snapshot')
    initialize(path, activation, seeds)
    phases = [checkpoint(rpc, path, 'activation_snapshot', seeds, seeds)]
    late = deposit(rpc)
    parent = mine()
    connect(path, rpc.call('getblock', parent, 2))
    deposits = {early: DEPOSIT, late: DEPOSIT}
    phases.append(checkpoint(rpc, path, 'before_spends', deposits, seeds))

    middle = spend(rpc, early, DEPOSIT - FEE)
    inherited = spend(rpc, middle, DEPOSIT - 2 * FEE)
    ordinary = spend(rpc, late, DEPOSIT - 2 * FEE)
    family_hash = mine()
    family = rpc.call('getblock', family_hash, 2)
    order = [tx['txid'] for tx in family['tx'][1:]]
    m, i, o = [key.split(':')[0] for key in (middle, inherited, ordinary)]
    require(len(order) == 3 and set(order) == {m, i, o} and order.index(m) < order.index(i), 'unexpected transactions or dependency order')
    delta = connect(path, family)
    value = DEPOSIT - 2 * FEE
    final_coins = {inherited: value, ordinary: value}
    final_tags = {inherited: value}
    require(delta == {'flow_sat_by_txid': {m: FEE, i: FEE}, 'added': final_tags, 'removed': seeds}, 'incorrect net undo or per-transaction flow')
    phases.append(checkpoint(rpc, path, 'spends_confirmed', final_coins, final_tags))
    rpc.call('invalidateblock', family_hash)
    require(rpc.call('getbestblockhash') == parent, 'Core did not return to the parent')
    disconnect(path, family_hash)
    phases.append(checkpoint(rpc, path, 'spends_disconnected', deposits, seeds))
    rpc.call('reconsiderblock', family_hash)
    require(rpc.call('getbestblockhash') == family_hash, 'Core did not restore the original block')
    replay = connect(path, rpc.call('getblock', family_hash, 2))
    require(replay == delta, 'reconnect changed the block delta')
    phases.append(checkpoint(rpc, path, 'spends_reconnected', final_coins, final_tags))
    return {'schema_version': 1, 'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'bitcoin_core': rpc.call('getnetworkinfo')['subversion'], 'chain': 'regtest', 'script_pubkey_hex': SCRIPT, 'same_block_intermediate_outpoint': middle, 'confirmed_txids_in_block_order': order, 'net_block_delta': delta, 'checkpoints': phases, 'scope': 'Stock Core signs and confirms transactions and supplies the UTXO oracle. A separate SQLite index implements R5 tag propagation for this single P2PK script. The index is reopened at each operation. Native Coin serialization, assumeutxo import and the general exposure classifier remain untested.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-hourglass-') as scratch:
        folder = Path(scratch)
        datadir = folder / 'node'
        datadir.mkdir()
        with private_node(datadir) as rpc:
            report = exercise(rpc, folder / 'tags.sqlite')
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=REPORT.parent, delete=False) as handle:
        staged = Path(handle.name)
        json.dump(report, handle, indent=2, sort_keys=True)
        handle.write('\n')
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == report, 'dataset round-trip failed')
        os.replace(staged, REPORT)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'bitcoin_core': report['bitcoin_core'], 'block_delta': report['net_block_delta'], 'checkpoints': [p['phase'] for p in report['checkpoints']]}, indent=2))
    print('PASS', REPORT.relative_to(ROOT))


if __name__ == '__main__':
    main()
