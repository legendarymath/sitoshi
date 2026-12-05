"""Measure BIP158 discovery for the public migration ticket design from Turn 158."""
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
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks' / 'migration_ticket_filter_discovery.json'
FEE = Decimal('0.00001000')


def check(condition, message):
    if not condition:
        raise AssertionError(message)


class Node:
    def __init__(self, datadir, port):
        self.cookie = datadir / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        request = Request(self.url + ('/wallet/filterbench' if wallet else ''),
                          data=json.dumps(dict(jsonrpc='1.0', id=1, method=method, params=params)).encode(),
                          headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with self.http.open(request, timeout=60) as response:
                reply = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def wallet(self, method, *params):
        return self.call(method, *params, wallet=True)


def spent_output(node, txid, index):
    out = node.call('gettxout', txid, index)
    check(out is not None, f'missing fixture output {txid}:{index}')
    return {'txid': txid, 'vout': index, 'amount': out['value']}


def pay(node, coin, outputs):
    unsigned = node.call('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], outputs)
    signed = node.wallet('signrawtransactionwithwallet', unsigned, [], 'ALL')
    check(signed['complete'], 'incomplete wallet signature')
    return node.call('sendrawtransaction', signed['hex'])


def fund(node, coin, address, amount, change):
    remainder = Decimal(str(coin['amount'])) - amount - FEE
    return pay(node, coin, [{address: str(amount)}, {change: str(remainder)}])


def fixture(node):
    addr = lambda: node.wallet('getnewaddress', '', 'bech32')
    miner, ticket, unrelated, change = [addr() for _ in range(4)]
    mine = lambda: node.call('generatetoaddress', 1, miner)[0]
    pub = node.wallet('getaddressinfo', ticket)['pubkey']
    legacy_desc = node.call('getdescriptorinfo', f'pkh({pub})')['descriptor']
    deposit_address = node.call('deriveaddresses', legacy_desc)[0]
    node.call('generatetoaddress', 105, miner)
    coins = node.wallet('listunspent', 101)
    check(len(coins) >= 4, 'need four independently spendable coinbase outputs')
    deposit_tx = fund(node, coins[0], deposit_address, Decimal('0.10000000'), change)
    mine()
    deposit = spent_output(node, deposit_tx, 0)
    info = node.call('gettxout', deposit_tx, 0)
    check(info['scriptPubKey']['address'] == deposit_address, 'deposit index mismatch')
    deposit_script = info['scriptPubKey']['hex']
    start = node.call('getblockcount') + 1
    amount = Decimal('0.00100000')
    funds = [fund(node, coin, address, amount, change)
             for coin, address in zip(coins[1:4], [ticket, unrelated, ticket])]
    funding_block = mine()
    tickets = [spent_output(node, txid, 0) for txid in funds]
    prefix = ticket_prefix(deposit_tx, 0)
    rows = []
    for label, coin in zip(['approval_a', 'other_key', 'approval_b'], tickets):
        commitment = hashlib.sha256(label.encode('ascii')).digest()
        outputs = [{'data': (prefix + commitment).hex()}, {change: str(amount - FEE)}]
        txid = pay(node, coin, outputs)
        rows.append({'label': label, 'txid': txid, 'block': mine(), 'commitment': commitment.hex()})
    return deposit, deposit_script, start, funding_block, rows


def ticket_prefix(txid, vout):
    # Fixture marker binds the record to the exact deposit. Filter lookup never uses the marker.
    return b'TFB1' + bytes.fromhex(txid)[::-1] + struct.pack('<I', vout)


def watch_scripts(script):
    raw = bytes.fromhex(script)
    check(len(raw) == 25 and raw[:3] == bytes.fromhex('76a914') and raw[-2:] == bytes.fromhex('88ac'),
          'expected a P2PKH deposit')
    return script, '0014' + raw[3:23].hex()


def inspect_blocks(node, hashes, watch, ticket_script, deposit):
    prefix = ticket_prefix(deposit['txid'], deposit['vout'])
    marker = bytes([0x6a, len(prefix) + 32]) + prefix
    hits, approvals, other_sources = [], {}, []
    for block_hash in hashes:
        block = node.call('getblock', block_hash, 3)
        matched = False
        for tx in block['tx']:
            inputs = [vin for vin in tx['vin'] if 'coinbase' not in vin]
            prev = [vin['prevout']['scriptPubKey']['hex'] for vin in inputs]
            outs = [bytes.fromhex(v['scriptPubKey']['hex']) for v in tx['vout']]
            if any(s in watch for s in prev) or any(s.hex() in watch for s in outs):
                matched = True
            for out in outs:
                if len(out) != len(marker) + 32 or not out.startswith(marker):
                    continue
                if prev != [ticket_script]:
                    other_sources.append(tx['txid'])
                    continue
                wit = inputs[0].get('txinwitness', [])
                check(len(wit) == 2 and wit[0].endswith('01'), 'expected one P2WPKH SIGHASH_ALL input')
                approvals[tx['txid']] = out[-32:].hex()
        if matched:
            hits.append(block_hash)
    return {'exact_script_match_blocks': sorted(hits), 'approvals_in_downloaded_blocks': approvals,
            'other_source_records_in_downloaded_blocks': sorted(other_sources)}


def scan(node, scripts, start, stop):
    descs = [node.call('getdescriptorinfo', f'raw({s})')['descriptor'] for s in scripts]
    result = node.call('scanblocks', 'start', descs, start, stop, 'basic', {'filter_false_positives': False})
    check(result['completed'] and result['from_height'] == start and result['to_height'] == stop,
          'partial filter scan')
    return result['relevant_blocks']


def exercise(node):
    node.call('createwallet', 'filterbench')
    deposit, script, start, funding_block, rows = fixture(node)
    deposit_script, ticket_script = watch_scripts(script)
    stop = node.call('getblockcount')
    index = {}
    deadline = time.monotonic() + 45
    while time.monotonic() < deadline:
        index = node.call('getindexinfo', 'basic block filter index').get('basic block filter index', {})
        if index.get('synced') and index.get('best_block_height') == stop:
            break
        time.sleep(0.1)
    else:
        raise RuntimeError(f'filter index did not reach fixture tip: {index}')
    chain = [node.call('getblockhash', h) for h in range(start, stop + 1)]
    expected = {row['txid']: row['commitment'] for row in rows if row['label'] != 'other_key'}
    expected_hits = {funding_block, rows[0]['block'], rows[2]['block']}
    full = inspect_blocks(node, chain, {deposit_script, ticket_script}, ticket_script, deposit)
    check(full['approvals_in_downloaded_blocks'] == expected and len(set(expected.values())) == 2,
          'full scan did not recover both distinct fixture commitments')
    check(full['other_source_records_in_downloaded_blocks'] == [rows[1]['txid']], 'missing different-key control')
    check(set(full['exact_script_match_blocks']) == expected_hits, 'full scan script matches differ from fixture')
    queries = {}
    for name, watch in [('deposit_only', [deposit_script]), ('deposit_and_ticket', [deposit_script, ticket_script])]:
        candidates = scan(node, watch, start, stop)
        observed = inspect_blocks(node, candidates, set(watch), ticket_script, deposit)
        wanted = expected_hits if name == 'deposit_and_ticket' else set()
        check(set(observed['exact_script_match_blocks']) == wanted, f'{name} missed a script match')
        check(set(candidates) <= set(chain), 'candidate outside query range')
        if name == 'deposit_and_ticket':
            check(observed['approvals_in_downloaded_blocks'] == expected, 'ticket query lost an approval')
        # A probabilistic false positive may incidentally reveal a record, even for deposit_only.
        queries[name] = dict(candidate_blocks=candidates, candidate_count=len(candidates),
                             incidental_blocks=sorted(set(candidates) - wanted), **observed)
    tip = node.call('gettxout', deposit['txid'], deposit['vout'])
    check(tip is not None and tip['scriptPubKey']['hex'] == deposit_script, 'deposit spent or mismatched')
    return {'bitcoin_core': node.call('getnetworkinfo')['subversion'], 'chain': 'regtest',
            'height_range_inclusive': [start, stop], 'full_scan_blocks': len(chain), 'deposit': deposit,
            'deposit_script': deposit_script, 'derived_ticket_script': ticket_script, 'deposit_unspent': True,
            'funding_block': funding_block, 'fixture_records': rows, 'full_scan': full, 'filter_queries': queries,
            'scope': 'Core basic filters on one validated chain. Two compressed-key P2WPKH tickets reuse the P2PKH deposit key hash. The marker and opaque 32-byte commitments are discovery fixtures. This measures block retrieval and excludes P2P transport, PQ proof of possession and ownership adjudication.'}


def main():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='ticket-filter-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(datadir, port)
        args = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                '-blockfilterindex=basic', '-printtoconsole=0', f'-rpcport={port}', f'-datadir={datadir}']
        with subprocess.Popen(args) as proc:
            try:
                deadline = time.monotonic() + 60
                while True:
                    if proc.poll() is not None:
                        raise RuntimeError(f'bitcoind exited with {proc.returncode}')
                    try:
                        node.call('getblockchaininfo')
                        break
                    except (OSError, RuntimeError):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.15)
                result = exercise(node)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=RECEIPT.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True, allow_nan=False)
        out.write('\n')
    try:
        check(json.loads(Path(out.name).read_text()) == result, 'receipt round-trip mismatch')
        os.replace(out.name, RECEIPT)
    finally:
        Path(out.name).unlink(missing_ok=True)
    for name, query in result['filter_queries'].items():
        print(name, json.dumps({'candidate_blocks': query['candidate_count'],
                               'matched_blocks': len(query['exact_script_match_blocks']),
                               'approvals_found': len(query['approvals_in_downloaded_blocks'])}))
    print('PASS benchmarks/migration_ticket_filter_discovery.json')


if __name__ == '__main__':
    main()
