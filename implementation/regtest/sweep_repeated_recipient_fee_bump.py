"""Reconcile a reviewed 0102-style output list with a mined Core fee bump."""
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_repeated_recipient_fee_bump.json'
VERIFY = 'python3 implementation/regtest/sweep_repeated_recipient_fee_bump.py'
SEQUENCE = 0xfffffffd


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sat(btc):
    value = Decimal(str(btc)) * 100_000_000
    check(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


def unsigned(point, outputs):
    # One native SegWit input. All counts and script lengths fit one CompactSize byte.
    txid, index = point
    wire = bytearray(struct.pack('<iB', 2, 1))
    wire.extend(bytes.fromhex(txid)[::-1] + struct.pack('<IBI', index, 0, SEQUENCE))
    check(len(outputs) < 253, 'output count outside fixture')
    wire.append(len(outputs))
    for script, amount in outputs:
        raw = bytes.fromhex(script)
        check(len(raw) < 253, 'script outside fixture')
        wire.extend(struct.pack('<QB', amount, len(raw)) + raw)
    wire.extend(struct.pack('<I', 0))
    return wire.hex()


def output_rows(tx):
    return [(v['scriptPubKey']['hex'], sat(v['value'])) for v in tx['vout']]


def review(tx, point, funding_sat, intended, change_script, approved_fee):
    inputs = [(v['txid'], v['vout'], v['sequence']) for v in tx['vin']]
    if (tx['version'], tx['locktime'], inputs) != (2, 0, [(*point, SEQUENCE)]):
        return False
    rows = output_rows(tx)
    if len(rows) != len(intended) or sum(s == change_script for s, _ in rows) != 1:
        return False
    for (script, amount), (expected_script, approved_amount) in zip(rows, intended):
        if script != expected_script or amount <= 0:
            return False
        if script != change_script and amount != approved_amount:
            return False
    return funding_sat - sum(amount for _, amount in rows) == approved_fee


def trial(rpc):
    for wallet in ('payer', 'receiver'):
        rpc('createwallet', wallet)
    mining = rpc('getnewaddress', '', 'bech32', wallet='payer')
    rpc('generatetoaddress', 101, mining)
    coin = rpc('listunspent', 101, wallet='payer')[0]
    point = (coin['txid'], coin['vout'])
    prevout = rpc('gettxout', *point)
    funding = sat(prevout['value'])
    check(prevout['coinbase'] and funding == sat(coin['amount']), 'funding receipt mismatch')
    addresses = [rpc('getnewaddress', '', 'bech32', wallet='receiver') for _ in range(2)]
    recipients = [rpc('getaddressinfo', a, wallet='receiver')['scriptPubKey'] for a in addresses]
    change_address = rpc('getrawchangeaddress', 'bech32', wallet='payer')
    change_info = rpc('getaddressinfo', change_address, wallet='payer')
    change = change_info['scriptPubKey']
    check(change_info['ismine'] and change_info['ischange'], 'payer did not identify internal change')
    first, second = recipients
    check(len({first, change, second}) == 3, 'fixture requires distinct scripts')
    intended = [(first, 7000), (change, None), (second, 11000), (first, 7000)]

    def candidate(fee, shift=0):
        rows = [(first, 7000 + shift), (change, funding - 25000 - fee),
                (second, 11000), (first, 7000 - shift)]
        raw = unsigned(point, rows)
        return raw, rpc('decoderawtransaction', raw)

    _, control = candidate(5000, shift=1)
    check(sum(v for s, v in output_rows(control) if s == first) == 14000, 'bad control total')
    check(not review(control, point, funding, intended, change, 5000), 'review lost individual amounts')
    releases = {}
    for name, fee in [('original', 1000), ('replacement', 5000)]:
        raw, decoded = candidate(fee)
        check(review(decoded, point, funding, intended, change, fee), 'unsigned review failed')
        signed = rpc('signrawtransactionwithwallet', raw, wallet='payer')
        check(signed['complete'], 'Core left an input unsigned')
        tx = rpc('decoderawtransaction', signed['hex'])
        check(review(tx, point, funding, intended, change, fee), 'signed outputs differ from review')
        txid = rpc('sendrawtransaction', signed['hex'])
        check(txid == tx['txid'] and rpc('getrawmempool') == [txid], 'unexpected mempool contents')
        entry = rpc('getmempoolentry', txid)
        observed_fee = sat(entry['fees']['base'])
        check(observed_fee == fee, 'mempool fee differs from approval')
        releases[name] = {'txid': txid, 'wtxid': tx['hash'], 'fee_sat': observed_fee,
                          'weight_wu': tx['weight'], 'outputs': output_rows(tx)}
        if name == 'replacement':
            released_hex = signed['hex']

    blockhash = rpc('generatetoaddress', 1, mining)[0]
    block = rpc('getblock', blockhash, 2)
    mined_ids = [tx['txid'] for tx in block['tx'][1:]]
    replacement = releases['replacement']
    check(mined_ids == [replacement['txid']], 'block did not contain the expected replacement alone')
    mined = block['tx'][1]
    check(mined['hash'] == replacement['wtxid'], 'mined witness identity differs')
    check(rpc('getrawtransaction', mined['txid'], False, blockhash) == released_hex, 'mined bytes differ')
    check(review(mined, point, funding, intended, change, 5000), 'mined transaction fails approval')
    stats = rpc('getblockstats', block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == blockhash and stats['totalfee'] == replacement['fee_sat'], 'block fee mismatch')

    receipt = rpc('gettransaction', mined['txid'], wallet='receiver')
    check(receipt['confirmations'] == 1 and receipt['blockhash'] == blockhash, 'stale receiving wallet')
    address_scripts = dict(zip(addresses, recipients))
    received = sorted((d['vout'], address_scripts[d['address']], sat(d['amount']))
                      for d in receipt['details'] if d['category'] == 'receive')
    expected = [(i, script, amount) for i, (script, amount) in enumerate(intended) if script != change]
    check(received == expected, 'receiver entries differ from reviewed positions, scripts or amounts')
    totals = [sat(rpc('getreceivedbyaddress', a, 1, wallet='receiver')) for a in addresses]
    check(totals == [14000, 11000] and sum(totals) == sat(receipt['amount']), 'recipient total mismatch')
    return {'schema': 'sitoshi/repeated-recipient-fee-bump/1', 'verify_cmd': VERIFY,
            'core_version': rpc('getnetworkinfo')['version'], 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'funding': {'txid': point[0], 'vout': point[1], 'sat': funding}, 'change_script': change,
            'releases': releases, 'blockhash': blockhash, 'mined_non_coinbase_txids': mined_ids,
            'mined_fee_sat': stats['totalfee'], 'receiver_vout_script_sat': received,
            'confirmed_sat_by_address': dict(zip(addresses, totals)), 'balanced_one_sat_control': 'refused before signing',
            'scope': 'Stock Core P2WPKH signatures and receiving-wallet accounting. Change comes from a trusted payer wallet. The 0102 PQ signer, seed recovery and device display require separate evidence.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-repeated-recipient-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        cli = os.environ.get('BITCOIN_CLI', 'bitcoin-cli')
        daemon = os.environ.get('BITCOIND', 'bitcoind')
        node = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0'])

        def rpc(method, *args, wallet=None):
            command = [cli, *common, '-rpcwait', '-rpcwaittimeout=30']
            if wallet:
                command.append('-rpcwallet=' + wallet)
            command.extend([method, *(a if isinstance(a, str) else json.dumps(a) for a in args)])
            result = subprocess.run(command, capture_output=True, text=True, timeout=90)
            if result.returncode:
                raise RuntimeError(method + ' failed: ' + result.stderr.strip())
            value = result.stdout.strip()
            if value.startswith(('{', '[')) or method == 'getreceivedbyaddress':
                return json.loads(value, parse_float=Decimal)
            return value

        try:
            data = trial(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    payload = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, prefix=DATASET.stem, delete=False) as stream:
        stage = Path(stream.name)
        stream.write(payload)
    try:
        os.replace(stage, DATASET)
    finally:
        stage.unlink(missing_ok=True)
    print(json.dumps({'dataset': DATASET.relative_to(ROOT).as_posix(), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'confirmed_sat_by_address': data['confirmed_sat_by_address'], 'receiver_vout_script_sat': data['receiver_vout_script_sat'],
                      'mined_fee_sat': data['mined_fee_sat'], 'core_version': data['core_version']}))


if __name__ == '__main__':
    main()
