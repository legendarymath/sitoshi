import argparse
import base64
import hashlib
import http.client
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.parse import quote


VERIFY = 'python3 implementation/regtest/sweep_signed_child_wallet_backup.py --output benchmarks/sweep_signed_child_wallet_backup.json'
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class RpcError(RuntimeError):
    def __init__(self, method, error):
        super().__init__(f'{method} returned {error}')
        self.code = error['code']


@contextmanager
def node(root):
    data = root / 'node'
    data.mkdir()
    with socket.socket() as port_picker:
        port_picker.bind(('127.0.0.1', 0))
        port = port_picker.getsockname()[1]
    process = subprocess.Popen([os.environ.get('BITCOIND', 'bitcoind'), '-regtest',
                                f'-datadir={data}', f'-rpcport={port}', '-listen=0',
                                '-connect=0', '-discover=0', '-txindex=0',
                                '-fallbackfee=0.00020', '-printtoconsole=0'])
    cookie = data / 'regtest' / '.cookie'

    def rpc(method, *params, wallet=None):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        path = '/' if wallet is None else '/wallet/' + quote(wallet, safe='')
        conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
        try:
            conn.request('POST', path, json.dumps({'id': 1, 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            response = conn.getresponse()
            payload = json.loads(response.read(), parse_float=Decimal)
        finally:
            conn.close()
        if payload['error'] is not None:
            raise RpcError(method, payload['error'])
        return payload['result']

    ready = False
    try:
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            require(process.poll() is None, 'isolated bitcoind exited during startup')
            try:
                require(rpc('getblockchaininfo')['chain'] == 'regtest', 'unexpected chain')
                ready = True
                break
            except (FileNotFoundError, ConnectionError):
                pass
            except RpcError as error:
                if error.code != -28:
                    raise
            time.sleep(0.1)
        require(ready, 'regtest startup timeout')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                if ready:
                    rpc('stop')
                else:
                    process.terminate()
                process.wait(timeout=20)
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()


def sign(rpc, wallet, unsigned, mode):
    result = rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet=wallet)
    require(result['complete'], f'incomplete {mode} signature')
    return result['hex']


def make_children(rpc, funding, vout, amount, payee):
    rows = []
    for fee in (1000, 2000, 4000):
        value = format(Decimal(amount - fee) / COIN, '.8f')
        unsigned = rpc('createrawtransaction', [{'txid': funding, 'vout': vout, 'sequence': 4294967293}], [{payee: value}])
        pair = []
        for mode in ('DEFAULT', 'ALL'):
            raw = sign(rpc, 'owner', unsigned, mode)
            tx = rpc('decoderawtransaction', raw)
            check = rpc('testmempoolaccept', [raw])[0]
            require(check['allowed'], f'candidate fee={fee} mode={mode} failed admission: {check}')
            require(check['fees']['base'] * COIN == fee, 'fee control failed')
            stack = tx['vin'][0]['txinwitness']
            require(len(stack) == 1, 'expected a key-path witness')
            signature = bytes.fromhex(stack[0])
            require((len(signature) == 64 if mode == 'DEFAULT' else len(signature) == 65 and signature[-1] == 1), 'unexpected sighash encoding')
            pair.append(dict(fee_sat=fee, mode=mode, unsigned=unsigned, raw=raw, txid=tx['txid'], wtxid=tx['hash']))
        require(pair[0]['txid'] == pair[1]['txid'], 'paired signatures changed the txid')
        rows.extend(pair)
    require(len({r['txid'] for r in rows}) == 3 and len({r['wtxid'] for r in rows}) == 6, 'fixture identity collision')
    require(rpc('getrawmempool') == [], 'a sign-only candidate reached the mempool')
    return rows


def lookup(rpc, rows, wallet):
    by_txid = {}
    for txid in sorted({row['txid'] for row in rows}):
        try:
            raw = rpc('gettransaction', txid, wallet=wallet)['hex']
        except RpcError as error:
            if error.code != -5:
                raise
            by_txid[txid] = {'rpc_code': error.code}
            continue
        tx = rpc('decoderawtransaction', raw)
        require(tx['txid'] == txid, 'wallet returned a different transaction body')
        by_txid[txid] = {'wtxid': tx['hash'], 'hex': raw}
    matches = [row['wtxid'] for row in rows if by_txid[row['txid']].get('hex') == row['raw']]
    return {'known_txids': sum('hex' in entry for entry in by_txid.values()),
            'exact_originals_returned': len(matches), 'matched_original_wtxids': matches,
            'rpc_by_txid': {key: {k: v for k, v in entry.items() if k != 'hex'} for key, entry in by_txid.items()}}


def restore(rpc, name, backup, funding, block, address):
    rpc('restorewallet', name, str(backup))
    require(rpc('getaddressinfo', address, wallet=name)['ismine'], 'restored wallet lost its deposit')
    parent = rpc('gettransaction', funding, wallet=name)
    require(parent['blockhash'] == block and parent['confirmations'] > 0, 'failed known funding transaction control')


def journal_control(root, rows):
    path = root / 'journal.bin'
    with path.open('wb') as stream:
        for row in rows:
            raw = bytes.fromhex(row['raw'])
            stream.write(struct.pack('<I', len(raw)))
            stream.write(raw)
    with path.open('rb') as stream:
        for row in rows:
            length, = struct.unpack('<I', stream.read(4))
            require(stream.read(length).hex() == row['raw'], 'journal replay lost signed bytes')
        require(stream.read(1) == b'', 'unexpected trailing journal bytes')
    return {'archive_bytes': path.stat().st_size, 'exact_originals_returned': len(rows),
            'format': 'A 4-byte little-endian length followed by the complete signed transaction for each record, in signing order.'}


def benchmark(root, rpc):
    rpc('createwallet', 'miner')
    rpc('createwallet', 'owner')
    miner = rpc('getnewaddress', wallet='miner')
    deposit = rpc('getnewaddress', '', 'bech32m', wallet='owner')
    rpc('generatetoaddress', 101, miner)
    funding = rpc('sendtoaddress', deposit, '1.00000000', wallet='miner')
    block, = rpc('generatetoaddress', 1, miner)
    parent = rpc('getrawtransaction', funding, 1, block)
    output, = [item for item in parent['vout'] if item['scriptPubKey'].get('address') == deposit]
    rows = make_children(rpc, funding, output['n'], int(output['value'] * COIN), miner)
    journal = journal_control(root, rows)
    backup = root / 'after-signing.dat'
    rpc('backupwallet', str(backup), wallet='owner')
    rpc('unloadwallet', 'owner')
    digest = hashlib.sha256(backup.read_bytes()).hexdigest()
    restore(rpc, 'cold_before', backup, funding, block, deposit)
    before = lookup(rpc, rows, 'cold_before')
    retries = []
    for row in rows:
        retry = sign(rpc, 'cold_before', row['unsigned'], row['mode'])
        decoded = rpc('decoderawtransaction', retry)
        require(decoded['txid'] == row['txid'] and rpc('testmempoolaccept', [retry])[0]['allowed'], 'restored signer failed spend control')
        retries.append({'fee_sat': row['fee_sat'], 'mode': row['mode'], 'exact_original': retry == row['raw'], 'retry_wtxid': decoded['hash']})
    rpc('unloadwallet', 'cold_before')
    require(rpc('getrawmempool') == [], 'restored signing unexpectedly broadcast a candidate')
    chosen, = [row for row in rows if row['fee_sat'] == 2000 and row['mode'] == 'ALL']
    require(rpc('sendrawtransaction', chosen['raw']) == chosen['txid'], 'broadcast txid mismatch')
    mined, = rpc('generatetoaddress', 1, miner)
    require(rpc('getrawtransaction', chosen['txid'], 0, mined) == chosen['raw'], 'block witness differs from selected original')
    require(hashlib.sha256(backup.read_bytes()).hexdigest() == digest, 'backup changed between restores')
    restore(rpc, 'cold_after', backup, funding, block, deposit)
    after = lookup(rpc, rows, 'cold_after')
    receipt = rpc('gettransaction', chosen['txid'], wallet='cold_after')
    require(receipt['blockhash'] == mined and receipt['confirmations'] == 1, 'restored wallet missed the confirmed spend')
    return {'schema': 'sitoshi/sweep-signed-child-wallet-backup/1', 'result': 'PASS',
            'core': rpc('getnetworkinfo')['subversion'], 'backup_sha256': digest,
            'funding_block': block, 'confirming_block': mined, 'mined_wtxid': chosen['wtxid'],
            'originals': [{k: row[k] for k in ('fee_sat', 'mode', 'txid', 'wtxid')} for row in rows],
            'restore_before_confirmation': before, 'restore_after_confirmation': after,
            'resigning_before_confirmation': retries, 'retained_journal_control': journal,
            'scope': 'Descriptor wallet, one confirmed Taproot deposit, three conflicting fee choices. Only the chosen child is broadcast. Lookup uses known candidate txids and exact raw-byte comparisons. Re-signing additionally receives each original unsigned transaction and sighash type and runs once per candidate. The journal is an external positive control. Results describe Core wallet RPC recovery on this chain and do not establish a deletion depth or cover PQ signer backups.', 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-backup-') as directory:
        root = Path(directory).resolve()
        with node(root) as rpc:
            result = benchmark(root, rpc)
    document = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as staging:
            staging.write(document)
        try:
            os.replace(staging.name, args.output)
        finally:
            Path(staging.name).unlink(missing_ok=True)
    print(document, end='')


if __name__ == '__main__':
    main()
