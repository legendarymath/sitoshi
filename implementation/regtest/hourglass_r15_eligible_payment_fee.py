"""Measure R15's joint size and fee predicate on transactions observed over regtest P2P."""

import base64
import hashlib
import http.client
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/hourglass_r15_eligible_payment_fee.json'
SATOSHIS = 100_000_000
CANARY_RATE = 4
MIN_VSIZE = 141
STAT_FIELDS = ['txs', 'total_weight', 'totalfee', 'minfeerate', 'mintxsize', 'maxtxsize']


def sats(amount):
    exact = Decimal(amount) * SATOSHIS
    assert exact == exact.to_integral_value(), amount
    return int(exact)


def wait_for(description, predicate, timeout=90):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if predicate():
            return
        time.sleep(0.2)
    raise TimeoutError(description)


def port_numbers(count):
    with ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(count)]
        for sock in sockets:
            sock.bind(('127.0.0.1', 0))
        return [sock.getsockname()[1] for sock in sockets]


@contextmanager
def node(directory, rpc_port, peer_port):
    directory.mkdir()
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind') or 'bitcoind'
    args = [binary, '-regtest', '-server', '-listen=1', '-listenonion=0', '-discover=0',
            '-dnsseed=0', '-fixedseeds=0', '-connect=0', '-acceptnonstdtxn=1',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-printtoconsole=0',
            f'-datadir={directory}', f'-rpcport={rpc_port}', f'-port={peer_port}',
            f'-bind=127.0.0.1:{peer_port}']
    process = subprocess.Popen(args)
    cookie = directory / 'regtest/.cookie'

    def rpc(method, *params, wallet=False):
        token = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params})
        connection = http.client.HTTPConnection('127.0.0.1', rpc_port, timeout=60)
        try:
            connection.request('POST', '/wallet/bench' if wallet else '/', body,
                               {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            reply = json.loads(connection.getresponse().read(), parse_float=Decimal)
        finally:
            connection.close()
        if reply['error'] is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def ready():
        if process.poll() is not None:
            raise RuntimeError(f'bitcoind exited with status {process.returncode}')
        try:
            return rpc('getblockchaininfo')['chain'] == 'regtest'
        except (OSError, RuntimeError, http.client.HTTPException):
            return False

    try:
        wait_for('regtest RPC startup', ready)
        yield rpc
    finally:
        if process.poll() is None:
            try:
                rpc('stop')
            except (OSError, RuntimeError, http.client.HTTPException):
                process.terminate()
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def p2mr_script():
    # One TapLeaf containing OP_TRUE. Only the serialized funding output is tested.
    tag = hashlib.sha256(b'TapLeaf').digest()
    leaf = hashlib.sha256(tag + tag + bytes.fromhex('c00151')).hexdigest()
    return '5220' + leaf


def signed_payment(rpc, coin, address, script, target_vsize, fee_sat):
    inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
    payment = Decimal(sats(coin['amount']) - fee_sat) / SATOSHIS
    padding = 16
    for _ in range(3):
        assert 1 <= padding <= 75, padding
        outputs = [{address: format(payment, '.8f')}, {'data': '42' * padding}]
        raw = rpc('createrawtransaction', inputs, outputs)
        signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
        assert signed['complete'], signed
        tx = rpc('decoderawtransaction', signed['hex'])
        assert tx['vout'][0]['scriptPubKey']['hex'] == script
        if tx['vsize'] == target_vsize:
            return signed['hex'], tx['txid']
        padding += target_vsize - tx['vsize']
    raise AssertionError(f'Could not produce a signed {target_vsize}-vB transaction')


def measure_block(miner, observer, pay_to, coins, reward_address, large_kind, offset):
    small_kind = 'taproot' if large_kind == 'p2mr' else 'p2mr'
    plans = [(small_kind, MIN_VSIZE - 1, 285 - offset),
             (large_kind, MIN_VSIZE, CANARY_RATE * MIN_VSIZE + offset)]
    submitted = {}
    for kind, size, fee in plans:
        address, script = pay_to[kind]
        raw, txid = signed_payment(miner, next(coins), address, script, size, fee)
        assert miner('sendrawtransaction', raw) == txid
        submitted[txid] = (kind, size, fee)

    wait_for('both payments to reach the observer over P2P',
             lambda: submitted.keys() <= set(observer('getrawmempool')))
    entries = {txid: observer('getmempoolentry', txid) for txid in submitted}
    assert all(entry['depends'] == [] for entry in entries.values())
    block_hash = miner('generateblock', reward_address, list(submitted))['hash']
    wait_for('observer to connect the measured block',
             lambda: observer('getbestblockhash') == block_hash)
    block = observer('getblock', block_hash, 3)
    assert {tx['txid'] for tx in block['tx'][1:]} == set(submitted)
    rows = []
    for tx in block['tx'][1:]:
        txid = tx['txid']
        kind, size, expected_fee = submitted[txid]
        assert all(vin['prevout']['height'] < block['height'] for vin in tx['vin'])
        fee = sum(sats(vin['prevout']['value']) for vin in tx['vin']) - sum(sats(out['value']) for out in tx['vout'])
        assert fee == expected_fee == sats(entries[txid]['fees']['base'])
        assert tx['vsize'] == size == entries[txid]['vsize']
        assert tx['vout'][0]['scriptPubKey']['hex'] == pay_to[kind][1]
        rows.append({'txid': txid, 'output_kind': kind, 'payment_script': pay_to[kind][1],
                     'seen_before_mining': True, 'unconfirmed_parents': entries[txid]['depends'],
                     'weight_wu': tx['weight'], 'vsize': size, 'fee_sat': fee})

    # All rows were observed before mining and independently spend confirmed coins.
    eligible = [row for row in rows if row['vsize'] >= MIN_VSIZE]
    assert len(eligible) == 1
    lowest = min(eligible, key=lambda row: Fraction(row['fee_sat'], row['vsize']))
    saved_fee, saved_size = lowest['fee_sat'], lowest['vsize']
    for rate in range(2, 1001):
        direct = any(row['fee_sat'] < rate * row['vsize'] for row in eligible)
        assert direct == (saved_fee < rate * saved_size)
    qualifies = saved_fee < CANARY_RATE * saved_size
    assert qualifies == (offset < 0)
    stats = observer('getblockstats', block_hash, STAT_FIELDS)
    assert stats == miner('getblockstats', block['height'], STAT_FIELDS)
    assert stats['totalfee'] == sum(row['fee_sat'] for row in rows)
    return {'block_hash': block_hash, 'height': block['height'], 'large_output': large_kind,
            'large_fee_offset_sat': offset, 'core_block_stats': stats, 'transactions': rows,
            'eligible_minimum': {'txid': lowest['txid'], 'fee_sat': saved_fee, 'vsize': saved_size},
            'strict_fee_and_size_match': qualifies}


def benchmark(miner, observer, miner_peer_port):
    miner('createwallet', 'bench')
    reward = miner('getnewaddress', '', 'bech32m', wallet=True)
    tap_address = miner('getnewaddress', '', 'bech32m', wallet=True)
    tap_script = miner('getaddressinfo', tap_address, wallet=True)['scriptPubKey']
    mr_script = p2mr_script()
    pay_to = {'taproot': (tap_address, tap_script),
              'p2mr': (miner('decodescript', mr_script)['address'], mr_script)}
    observer('addnode', f'127.0.0.1:{miner_peer_port}', 'onetry')
    wait_for('regtest peer handshake', lambda: any(p['version'] > 0 for p in observer('getpeerinfo')))
    tip = miner('generatetoaddress', 120, reward)[-1]
    wait_for('observer initial chain sync', lambda: observer('getbestblockhash') == tip)
    # Ensure both nodes have left initial download before timing-independent relay checks.
    wait_for('nodes to finish initial download', lambda: all(not rpc('getblockchaininfo')['initialblockdownload'] for rpc in (miner, observer)))
    spendable = [coin for coin in miner('listunspent', 101, wallet=True) if coin['spendable']]
    assert len(spendable) >= 12
    coins = iter(spendable)
    cases = []
    for kind in ('taproot', 'p2mr'):
        group = [measure_block(miner, observer, pay_to, coins, reward, kind, offset)
                 for offset in (-1, 0, 1)]
        assert all(row['core_block_stats'] == group[0]['core_block_stats'] for row in group)
        assert [row['strict_fee_and_size_match'] for row in group] == [True, False, False]
        cases.extend(group)
    return {'core': observer('getnetworkinfo')['subversion'], 'network': 'regtest',
            'acceptnonstdtxn': True, 'canary_rate_sat_per_vb': CANARY_RATE,
            'minimum_payment_vsize': MIN_VSIZE, 'integer_rate_replay_range': [2, 1000],
            'scope': 'One connected observer, independent confirmed inputs, fixed canary price. Both nodes permit nonstandard transactions. P2MR is tested as a funding output. This measures local relay and the R15 fee predicate. Miner receipt, canary selection, rolling price calibration and confirmation depth are outside the fixture.',
            'cases': cases}


def main():
    miner_rpc, miner_peer, observer_rpc, observer_peer = port_numbers(4)
    with tempfile.TemporaryDirectory(prefix='r15-eligible-') as tmp, ExitStack() as stack:
        miner = stack.enter_context(node(Path(tmp) / 'miner', miner_rpc, miner_peer))
        observer = stack.enter_context(node(Path(tmp) / 'observer', observer_rpc, observer_peer))
        report = benchmark(miner, observer, miner_peer)
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        temporary = Path(output.name)
        json.dump(report, output, indent=2, sort_keys=True)
        output.write('\n')
    try:
        assert json.loads(temporary.read_text(encoding='utf-8')) == report
        temporary.replace(DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    for row in report['cases']:
        print(json.dumps({key: row[key] for key in ('large_output', 'large_fee_offset_sat', 'core_block_stats', 'strict_fee_and_size_match')}))
    print('PASS', DATASET.relative_to(ROOT))


if __name__ == '__main__':
    main()
