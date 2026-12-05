"""Measure stock Core template pickup for available P2PK withdrawals on regtest."""

import hashlib
import json
import os
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'hourglass_canary_mining_fee_floor.json'
SAT = 100_000_000
FEES = {'canary': 400, 'high_fee_control': 4000}
# Public regtest fixture. Secret scalar 1 corresponds to the compressed generator.
SOURCE_KEY = '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
DEST_KEY = '02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5'
BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fixture_wif():
    payload = b'\xef' + (1).to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    encoded = ''
    while number:
        number, digit = divmod(number, 58)
        encoded = BASE58[digit] + encoded
    return encoded


def rpc_arg(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


@contextmanager
def node(datadir, floor_sat_vb):
    datadir.mkdir(parents=True, exist_ok=True)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *common]
    floor_btc_kvb = Decimal(floor_sat_vb * 1000) / SAT
    args = [os.environ.get('BITCOIND', 'bitcoind'), *common, '-server=1',
            '-listen=0', '-networkactive=0', '-discover=0', '-persistmempool=0',
            '-minrelaytxfee=0.00001000', f'-blockmintxfee={floor_btc_kvb:.8f}',
            '-printtoconsole=0']
    proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)

    def rpc(method, *params):
        reply = subprocess.run([*cli, method, *map(rpc_arg, params)],
                               text=True, capture_output=True, timeout=90)
        if reply.returncode:
            raise RuntimeError(f'{method} failed: {reply.stderr.strip()}')
        raw = reply.stdout.strip()
        if raw.startswith(('{', '[')):
            return json.loads(raw, parse_float=Decimal)
        return raw

    try:
        deadline = time.monotonic() + 60
        while True:
            if proc.poll() is not None:
                raise RuntimeError(f'bitcoind exited during startup: {proc.returncode}')
            try:
                require(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
                break
            except RuntimeError:
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.15)
        yield rpc
    finally:
        if proc.poll() is None:
            try:
                proc.terminate()
                proc.wait(timeout=45)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
                raise RuntimeError('bitcoind did not shut down cleanly')
        require(proc.returncode == 0, f'bitcoind exit status {proc.returncode}')


def make_fixture(rpc):
    source = rpc('getdescriptorinfo', f'pk({SOURCE_KEY})')['descriptor']
    dest = rpc('getdescriptorinfo', f'wpkh({DEST_KEY})')['descriptor']
    address, = rpc('deriveaddresses', dest)
    blocks = rpc('generatetodescriptor', 102, source)
    require(len(blocks) == 102, 'coinbase maturity setup incomplete')
    withdrawals = {}
    for label, block_hash in zip(FEES, blocks[:2]):
        coinbase = rpc('getblock', block_hash, 2)['tx'][0]
        output = coinbase['vout'][0]
        require(output['scriptPubKey']['hex'] == '21' + SOURCE_KEY + 'ac', 'expected bare P2PK')
        sats = int(output['value'] * SAT)
        require(sats > SAT, 'fixture must withdraw more than 1 BTC')
        outpoint = {'txid': coinbase['txid'], 'vout': output['n']}
        payout = Decimal(sats - FEES[label]) / SAT
        raw = rpc('createrawtransaction', [outpoint], [{address: f'{payout:.8f}'}])
        signed = rpc('signrawtransactionwithkey', raw, [fixture_wif()])
        require(signed['complete'], f'{label}: incomplete signature')
        tx = rpc('decoderawtransaction', signed['hex'])
        require(tx['vout'][0]['scriptPubKey']['type'] == 'witness_v0_keyhash', 'unexpected payout script')
        withdrawals[label] = {'raw': signed['hex'], 'txid': tx['txid'], 'vsize': tx['vsize'],
                              'prevout': outpoint, 'input_sat': sats, 'fee_sat': FEES[label]}
    return blocks[-1], address, withdrawals


def mine_case(rpc, floor, parent, address, withdrawals):
    require(rpc('getbestblockhash') == parent, 'parent differs across trials')
    require(rpc('getrawmempool') == [], 'unexpected initial mempool')
    expected_ids = {tx['txid'] for tx in withdrawals.values()}
    require(len(expected_ids) == len(withdrawals), 'fixture txids overlap')
    for label, tx in withdrawals.items():
        admission, = rpc('testmempoolaccept', [tx['raw']])
        require(admission['allowed'], f'{label}: admission failed: {admission}')
        require(rpc('sendrawtransaction', tx['raw']) == tx['txid'], 'txid changed')
        entry = rpc('getmempoolentry', tx['txid'])
        require(entry['vsize'] == tx['vsize'], 'mempool vsize differs from decoded vsize')
        require(entry['fees']['base'] * SAT == tx['fee_sat'], 'mempool fee differs from signed fee')
        require(entry['fees']['modified'] == entry['fees']['base'] and not entry['depends'],
                'unexpected fee delta or unconfirmed ancestor')
    before = sorted(rpc('getrawmempool'))
    require(set(before) == expected_ids, 'candidates missing at parent')
    mined_hash, = rpc('generatetoaddress', 1, address)
    block = rpc('getblock', mined_hash, 1)
    require(block['previousblockhash'] == parent, 'unexpected mined parent')
    actual = set(block['tx'][1:])
    after = sorted(rpc('getrawmempool'))
    require(set(after) == expected_ids - actual, 'unexpected mempool after mining')
    # Fees are well clear of either threshold. The high-fee payment is a positive
    # control even in the trial where the lower-fee payment stays in the mempool.
    expected_labels = ['canary', 'high_fee_control'] if floor == 1 else ['high_fee_control']
    require(actual == {withdrawals[k]['txid'] for k in expected_labels},
            f'floor {floor}: unexpected mined txids {sorted(actual)}')
    return {'blockmintxfee_sat_vb': floor, 'parent': parent, 'mined_block': mined_hash,
            'mempool_at_parent': before, 'mined_noncoinbase_txids': block['tx'][1:],
            'included': {k: v['txid'] in actual for k, v in withdrawals.items()},
            'mempool_after': after}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-pickup-') as temp:
        seed = Path(temp) / 'seed'
        with node(seed, 1) as rpc:
            core = rpc('getnetworkinfo')['subversion']
            parent, address, withdrawals = make_fixture(rpc)
        trials = []
        for floor in (1, 10):
            trial_dir = Path(temp) / f'floor-{floor}'
            shutil.copytree(seed, trial_dir)
            with node(trial_dir, floor) as rpc:
                trials.append(mine_case(rpc, floor, parent, address, withdrawals))
    require(trials[0]['mempool_at_parent'] == trials[1]['mempool_at_parent'], 'mempools differ')
    dataset = {'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'bitcoin_core': core,
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'relay_floor_sat_vb': 1, 'trials': trials,
               'withdrawals': {k: {f: x for f, x in v.items() if f != 'raw'}
                               for k, v in withdrawals.items()},
               'scope': 'Stock Core regtest, mature P2PK coinbases paid to P2WPKH, private nodes, independent transactions and ample block space. Measures configured fee selection with known availability. Miner population shares, network propagation and Hourglass activation are outside this fixture.'}
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(dataset, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent,
                                     delete=False) as handle:
        handle.write(payload)
        staged = Path(handle.name)
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == dataset, 'dataset round trip failed')
        staged.replace(OUTPUT)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'bitcoin_core': core, 'included_by_floor_sat_vb':
                      {t['blockmintxfee_sat_vb']: t['included'] for t in trials}}))
    print('PASS', OUTPUT.relative_to(ROOT))


if __name__ == '__main__':
    main()
