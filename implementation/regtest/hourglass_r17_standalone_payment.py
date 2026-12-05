"""Replay the same P2MR funding payment with its parent in the same or prior block.

Uses a fresh, isolated Bitcoin Core regtest node. Explicit block construction controls
placement. The result measures dependency and signed-fee evidence. Peer propagation,
miner selection probabilities and R17's confidence model are outside the fixture.
"""

import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/hourglass_r17_standalone_payment.json'
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(value):
    amount = Decimal(value) * COIN
    require(amount == amount.to_integral_value(), 'fractional satoshi in RPC result')
    return int(amount)


def btc_string(value):
    return format(Decimal(value) / COIN, '.8f')


@contextmanager
def node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH or set in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r17-blocks-') as work:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(work) / 'regtest' / '.cookie'
        http = build_opener(ProxyHandler({}))
        log_path = Path(work) / 'node.log'
        with log_path.open('wb') as log:
            process = subprocess.Popen([binary, '-regtest', '-datadir=' + work,
                '-rpcport=' + str(port), '-server=1', '-listen=0', '-connect=0',
                '-dnsseed=0', '-discover=0', '-printtoconsole=1'], stdout=log, stderr=log)
            def rpc(method, *params, wallet=False):
                url = f'http://127.0.0.1:{port}/' + ('wallet/bench' if wallet else '')
                auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
                body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method,
                                   'params': params}).encode()
                req = Request(url, body, {'Authorization': 'Basic ' + auth,
                                         'Content-Type': 'application/json'})
                try:
                    with http.open(req, timeout=60) as reply:
                        data = json.load(reply, parse_float=Decimal)
                except HTTPError as error:
                    raise RuntimeError(f'{method}: {error.read().decode()}') from error
                require(data['error'] is None, f'{method}: {data["error"]}')
                return data['result']
            try:
                deadline = time.monotonic() + 45
                while time.monotonic() < deadline:
                    if process.poll() is not None:
                        raise RuntimeError(log_path.read_text(errors='replace')[-3000:])
                    try:
                        if cookie.exists() and rpc('getblockchaininfo')['chain'] == 'regtest':
                            break
                    except (OSError, RuntimeError, URLError):
                        pass
                    time.sleep(0.1)
                else:
                    raise RuntimeError('regtest RPC did not become ready')
                yield rpc
            finally:
                if process.poll() is None:
                    try:
                        rpc('stop')
                        process.wait(timeout=20)
                    except (OSError, RuntimeError, subprocess.TimeoutExpired):
                        if process.poll() is None:
                            process.kill()
                        process.wait()


def p2mr_destination(rpc, taproot_address):
    key = bytes.fromhex(rpc('getaddressinfo', taproot_address, wallet=True)['witness_program'])
    require(len(key) == 32, 'expected x-only key')
    script = bytes([32]) + key + bytes([0xac])
    tag = hashlib.sha256(b'TapLeaf').digest()
    root = hashlib.sha256(tag + tag + bytes([0xc0, len(script)]) + script).hexdigest()
    spk = '5220' + root
    return rpc('decodescript', spk)['address'], spk


def spend(rpc, coin, destination, fee):
    value = sats(coin['amount']) - fee
    unsigned = rpc('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}],
                   [{destination: btc_string(value)}])
    signed = rpc('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'fixture signature incomplete')
    tx = rpc('decoderawtransaction', signed['hex'])
    require(len(tx['vin']) == len(tx['vout']) == 1, 'expected one input and one output')
    require(sats(tx['vout'][0]['value']) == value, 'signed amount changed')
    txid = rpc('sendrawtransaction', signed['hex'])
    require(txid == tx['txid'], 'broadcast transaction identity changed')
    return tx, {'txid': txid, 'vout': 0, 'amount': tx['vout'][0]['value']}


def template_edges(rpc, ids):
    rows = rpc('getblocktemplate', {'rules': ['segwit']})['transactions']
    ordered = [row['txid'] for row in rows]
    aliases = {txid: name for name, txid in ids.items()}
    result = {}
    for row in rows:
        if row['txid'] in aliases:
            require(all(1 <= index <= len(rows) for index in row['depends']), 'invalid GBT dependency index')
            result[aliases[row['txid']]] = [aliases.get(ordered[i - 1], ordered[i - 1]) for i in row['depends']]
    return result


def observe_block(rpc, miner, names, ids, signed, canary):
    blockhash = rpc('generateblock', miner, [ids[name] for name in names])['hash']
    block = rpc('getblock', blockhash, 3)
    rows = block['tx'][1:]
    require([row['txid'] for row in rows] == [ids[name] for name in names], 'unexpected block contents')
    aliases = {ids[name]: name for name in names}
    parents = {name: [aliases[v['txid']] for v in row['vin'] if v['txid'] in aliases]
               for name, row in zip(names, rows)}
    result = {}
    for name, row in zip(names, rows):
        require(row['hash'] == signed[name]['hash'], 'confirmed wtxid changed')
        fee = sum(sats(v['prevout']['value']) for v in row['vin']) - sum(sats(v['value']) for v in row['vout'])
        require(fee == sats(row['fee']), 'confirmed prevouts disagree with Core fee')
        size = row['vsize']
        children = [other for other in names if name in parents[other]]
        fee_size = size >= canary['vsize'] and fee * canary['vsize'] < canary['fee_sat'] * size
        result[name] = {'txid': row['txid'], 'wtxid': row['hash'], 'weight_wu': row['weight'],
                        'vsize': size, 'fee_sat': fee, 'in_block_parents': parents[name],
                        'in_block_children': children, 'meets_fee_and_size': fee_size,
                        'meets_fee_size_and_has_no_in_block_neighbors': bool(fee_size and not parents[name] and not children)}
    return {'block_hash': blockhash, 'height': block['height'], 'transactions': result}


def benchmark(rpc):
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32m', wallet=True)
    change = rpc('getnewaddress', '', 'bech32m', wallet=True)
    dest, program = p2mr_destination(rpc, change)
    rpc('generatetoaddress', 105, miner)
    coins = rpc('listunspent', 101, wallet=True)
    require(len(coins) >= 2, 'two independent mature coinbase outputs required')
    parent, change_coin = spend(rpc, coins[0], change, 2000)
    payment, _ = spend(rpc, change_coin, dest, 500)
    canary_tx, _ = spend(rpc, coins[1], miner, 1000)
    require(payment['vout'][0]['scriptPubKey']['hex'] == program, 'P2MR funding output mismatch')
    signed = {'parent': parent, 'payment': payment, 'canary': canary_tx}
    ids = {name: tx['txid'] for name, tx in signed.items()}
    canary_entry = rpc('getmempoolentry', ids['canary'])
    bid = {'vsize': canary_tx['vsize'], 'fee_sat': sats(canary_entry['fees']['base'])}
    require(bid['vsize'] == canary_entry['vsize'] and bid['fee_sat'] == 1000, 'canary bid mismatch')
    require(payment['vsize'] == bid['vsize'], 'expected equal-size signed payment and canary')
    initial_edges = template_edges(rpc, ids)
    require(initial_edges == {'parent': [], 'canary': [], 'payment': ['parent']}, 'initial GBT topology')
    initial_parents = rpc('getmempoolentry', ids['payment'])['depends']
    require(initial_parents == [ids['parent']], 'initial mempool topology')
    fork = rpc('getbestblockhash')
    together = observe_block(rpc, miner, ['parent', 'payment'], ids, signed, bid)
    rpc('invalidateblock', together['block_hash'])
    require(rpc('getbestblockhash') == fork and set(rpc('getrawmempool')) == set(ids.values()), 'failed to restore common fixture')
    parent_only = observe_block(rpc, miner, ['parent'], ids, signed, bid)
    remaining_edges = template_edges(rpc, ids)
    later_parents = rpc('getmempoolentry', ids['payment'])['depends']
    require(remaining_edges == {'canary': [], 'payment': []} and later_parents == [], 'post-parent topology')
    separate = observe_block(rpc, miner, ['payment'], ids, signed, bid)
    confirmed_bid = observe_block(rpc, miner, ['canary'], ids, signed, bid)
    paid = confirmed_bid['transactions']['canary']
    require((paid['fee_sat'], paid['vsize']) == (bid['fee_sat'], bid['vsize']), 'signed canary bid did not settle')
    a, b = (layout['transactions']['payment'] for layout in (together, separate))
    for field in ('txid', 'wtxid', 'fee_sat', 'weight_wu', 'vsize', 'meets_fee_and_size'):
        require(a[field] == b[field], f'paired payment changed: {field}')
    require(a['meets_fee_and_size'] and a['in_block_parents'] == ['parent'], 'same-block control failed')
    require(together['transactions']['parent']['in_block_children'] == ['payment'], 'child edge missing')
    require(not a['meets_fee_size_and_has_no_in_block_neighbors'] and b['meets_fee_size_and_has_no_in_block_neighbors'], 'standalone classification failed')
    require(parent_only['height'] == together['height'] == separate['height'] - 1, 'misaligned branches')
    return {'core': rpc('getnetworkinfo')['subversion'], 'network': 'regtest', 'fork': fork,
            'p2mr_script_pubkey': program, 'signed_canary_bid': bid,
            'template_parents_before': initial_edges, 'template_parents_after_parent': remaining_edges,
            'payment_mempool_parent_txids_before': initial_parents, 'payment_mempool_parent_txids_after': later_parents,
            'same_block': together, 'prior_block': parent_only, 'payment_next_block': separate,
            'canary_confirmation': confirmed_bid,
            'scope': 'Standalone here means no parent or child in this block. Explicitly selected blocks and one node establish transaction dependencies and exact fees. Peer relay, alternate mempool packages, miner motive, P2MR spend validation and confidence coverage were not measured.'}


def main():
    with node() as rpc:
        report = benchmark(rpc)
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUTPUT.parent, suffix='.tmp', delete=False) as tmp:
        stage = Path(tmp.name)
        try:
            json.dump(report, tmp, indent=2, sort_keys=True)
            tmp.write('\n')
        except BaseException:
            stage.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(stage.read_bytes()) == report, 'dataset round-trip failed')
        stage.replace(OUTPUT)
    finally:
        stage.unlink(missing_ok=True)
    for key in ('same_block', 'payment_next_block'):
        print(json.dumps({key: report[key]['transactions']['payment']}, sort_keys=True))
    print('PASS', OUTPUT.relative_to(ROOT))


if __name__ == '__main__':
    main()
