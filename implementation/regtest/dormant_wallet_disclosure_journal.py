"""Check the wallet's undisclosed-key assumption across submission and restart."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal


REL = 'implementation/regtest/dormant_wallet_disclosure_journal.py'
DATA = 'benchmarks/dormant_wallet_disclosure_journal.json'
VERIFY = f'python3 {REL} --output {DATA}'
MODES = ('signed_only', 'exit_before_rpc', 'exit_after_rpc', 'acknowledged')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Rpc:
    def __init__(self, directory, port):
        self.cookie = Path(directory) / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'
        self.http = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = urllib.request.Request(self.url + ('/wallet/owner' if wallet else '/'), data=payload)
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        request.add_header('Authorization', 'Basic ' + token)
        request.add_header('Content-Type', 'application/json')
        try:
            with self.http.open(request, timeout=60) as response:
                result = json.load(response)
        except urllib.error.HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode()}') from error
        require(result['error'] is None, f'{method}: {result["error"]}')
        return result['result']


class Node:
    def __init__(self, datadir):
        self.datadir = datadir
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.rpc = Rpc(datadir, self.port)
        self.process = None

    def start(self, wallet):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind must be on PATH or supplied through BITCOIND')
        args = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0',
                '-dnsseed=0', '-persistmempool=0', '-printtoconsole=0', '-rpcbind=127.0.0.1',
                '-rpcallowip=127.0.0.1', f'-datadir={self.datadir}', f'-rpcport={self.port}']
        args.append('-walletbroadcast=0' if wallet else '-disablewallet=1')
        self.process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            require(self.process.poll() is None, 'isolated regtest node exited during startup')
            try:
                self.rpc.call('getblockcount')
                return
            except (OSError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('regtest RPC readiness timeout')

    def stop(self):
        if self.process is None or self.process.poll() is not None:
            return
        try:
            self.rpc.call('stop')
            self.process.wait(timeout=30)
        finally:
            if self.process.poll() is None:
                self.process.terminate()
                self.process.wait(timeout=20)


def open_journal(path):
    db = sqlite3.connect(path)
    db.execute('PRAGMA synchronous=FULL')
    return db


def submit_worker():
    job = json.load(sys.stdin)
    mode = job['mode']
    require(mode in MODES[1:], 'unknown worker mode')
    db = open_journal(job['journal'])
    subject = (bytes.fromhex(job['key_hash']), bytes.fromhex(job['txid']))
    with db:
        db.execute('INSERT INTO disclosures(key_hash, txid, acknowledged) VALUES (?, ?, 0)', subject)
    if mode == 'exit_before_rpc':
        os._exit(41)
    rpc = Rpc(job['datadir'], job['port'])
    accepted = rpc.call('sendrawtransaction', job['signed'])
    require(accepted == job['txid'], 'Core returned a different transaction ID')
    if mode == 'exit_after_rpc':
        os._exit(42)
    with db:
        changed = db.execute('UPDATE disclosures SET acknowledged=1 WHERE key_hash=? AND txid=?', subject)
        require(changed.rowcount == 1, 'missing write-ahead record')
    db.close()


def coinbase_output(rpc, block_hash, script):
    tx = rpc('getblock', block_hash, 2)['tx'][0]
    matches = [out for out in tx['vout'] if out['scriptPubKey']['hex'] == script]
    require(len(matches) == 1, 'coinbase must contain exactly one matching payout')
    out = matches[0]
    return {'txid': tx['txid'], 'vout': out['n'], 'value': str(out['value'])}


def outpoint(coin):
    return {'txid': coin['txid'], 'vout': coin['vout']}


def journal_state(path, script):
    require(script.startswith('0014') and len(script) == 44, 'expected P2WPKH script')
    db = open_journal(path)
    try:
        rows = db.execute('SELECT hex(txid), acknowledged FROM disclosures WHERE key_hash=?',
                          (bytes.fromhex(script[4:]),)).fetchall()
        return [(txid.lower(), bool(ack)) for txid, ack in rows]
    finally:
        db.close()


def run(directory):
    journal = directory / 'owner.sqlite'
    db = open_journal(journal)
    with db:
        db.execute('CREATE TABLE disclosures(key_hash BLOB, txid BLOB, acknowledged INTEGER NOT NULL, PRIMARY KEY(key_hash, txid)) WITHOUT ROWID')
    db.close()
    datadir = directory / 'node'
    datadir.mkdir()
    node = Node(datadir)
    rpc = node.rpc.call
    try:
        node.start(wallet=True)
        version = rpc('getnetworkinfo')['version']
        rpc('createwallet', 'owner')
        fixtures = {}
        for mode in MODES:
            address = rpc('getnewaddress', '', 'bech32', wallet=True)
            info = rpc('getaddressinfo', address, wallet=True)
            script = info['scriptPubKey']
            key = bytes.fromhex(info['pubkey'])
            key_hash = hashlib.new('ripemd160', hashlib.sha256(key).digest()).hexdigest()
            require(script == '0014' + key_hash, 'wallet key does not match funded script')
            blocks = rpc('generatetoaddress', 2, address)
            first, sibling = [coinbase_output(rpc, block, script) for block in blocks]
            fixtures[mode] = (first, sibling, key_hash, key.hex())
        require(len({fixture[2] for fixture in fixtures.values()}) == len(MODES), 'fixture key reuse across modes')
        payout = rpc('getnewaddress', '', 'bech32', wallet=True)
        rpc('generatetoaddress', 100, payout)
        tip = rpc('getbestblockhash')
        rows = {}
        for mode, (first, sibling, key_hash, pubkey) in fixtures.items():
            value = Decimal(first['value']) - Decimal('0.00002000')
            raw = rpc('createrawtransaction', [outpoint(first)], {payout: format(value, '.8f')})
            signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
            require(signed['complete'], 'wallet signing failed')
            decoded = rpc('decoderawtransaction', signed['hex'])
            witness = decoded['vin'][0]['txinwitness']
            require(len(witness) == 2 and witness[1] == pubkey, 'unexpected disclosure witness')
            txid = decoded['txid']
            if mode != 'signed_only':
                job = {'mode': mode, 'journal': str(journal), 'datadir': str(datadir), 'port': node.port,
                       'key_hash': key_hash, 'txid': txid, 'signed': signed['hex']}
                worker = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker'],
                                        input=json.dumps(job), text=True, timeout=90)
                expected_exit = {'exit_before_rpc': 41, 'exit_after_rpc': 42, 'acknowledged': 0}[mode]
                require(worker.returncode == expected_exit, f'{mode}: worker exit {worker.returncode}')
            rows[mode] = {'txid': txid, 'wtxid': decoded['hash'], 'signed_bytes': decoded['size'],
                          'vsize': decoded['vsize'], 'weight_wu': decoded['weight'],
                          'signed_input': outpoint(first), 'untouched_sibling': outpoint(sibling)}
        expected_pool = {rows[mode]['txid'] for mode in ('exit_after_rpc', 'acknowledged')}
        pool = set(rpc('getrawmempool'))
        require(pool == expected_pool, 'pre-restart mempool differs from submitted transactions')
        for mode, row in rows.items():
            row['in_mempool_before_restart'] = row['txid'] in pool
        node.stop()
        node.start(wallet=False)
        require(rpc('getbestblockhash') == tip, 'chain changed during restart')
        require(rpc('getrawmempool') == [], 'expected an empty restarted mempool')
        for mode, (first, sibling, key_hash, _) in fixtures.items():
            scripts = []
            for coin in (first, sibling):
                utxo = rpc('gettxout', coin['txid'], coin['vout'], True)
                require(utxo is not None, f'{mode}: expected unspent output on restarted node')
                scripts.append(utxo['scriptPubKey']['hex'])
            require(scripts == ['0014' + key_hash] * 2, 'restored outpoints differ from enrolled key')
            records = journal_state(journal, scripts[1])
            expected = [] if mode == 'signed_only' else [(rows[mode]['txid'], mode == 'acknowledged')]
            require(records == expected, f'{mode}: restored disclosure journal mismatch')
            rows[mode].update({'in_mempool_after_restart': False, 'unspent_outputs_after_restart': len(scripts),
                               'journal_intent_found_via_sibling': bool(records),
                               'journal_rpc_ack_found': any(ack for _, ack in records),
                               'wallet_holds_undisclosed_key_recommit': bool(records)})
        return {'schema': 'sitoshi/dormant-wallet-disclosure-journal/1', 'result': 'PASS',
                'core_version': version, 'active_tip': tip, 'cases': rows,
                'accepted_before_restart': len(pool), 'wallet_holds_after_restart': sum(
                    row['wallet_holds_undisclosed_key_recommit'] for row in rows.values()),
                'scope': 'Owner-side bookkeeping for an ordinary P2WPKH signature exposing the same key as a sibling deposit. One isolated node accepts submissions through RPC. Mempool persistence is disabled and restart uses no wallet. The hold begins at durable submission intent, including the deliberate exit before the RPC. An empty journal describes only this instrumented signer with its current database. Peer propagation, other copies of the key, stale journal backups, physical power loss and CR-F opening validation are outside the fixture.',
                'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}
    finally:
        node.stop()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--worker', action='store_true')
    parser.add_argument('--output', type=Path)
    options = parser.parse_args()
    if options.worker:
        submit_worker()
        return
    with tempfile.TemporaryDirectory(prefix='sitoshi-owner-disclosure-') as temp:
        result = run(Path(temp))
    report = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if options.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=options.output.parent,
                                         prefix=options.output.name + '.', delete=False) as stream:
            stream.write(report)
            staged = Path(stream.name)
        staged.replace(options.output)
    print(report, end='')


if __name__ == '__main__':
    main()
