"""Measure which Core 28 interfaces retain a sweep replacement's input amounts."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_replacement_prevout_availability.json'
VERIFY = 'python3 implementation/regtest/sweep_replacement_prevout_availability.py'
COIN = 100_000_000
WALLET = 'prevout_benchmark'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    amount = Decimal(str(value)) * COIN
    require(amount == amount.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(amount)


def btc(amount):
    return format(Decimal(amount) / COIN, '.8f')


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for directory in (Path('/workspace/sitoshi'), Path('/opt'), Path('/workspace')):
        for pattern in ('bin/' + name, 'bitcoin*/bin/' + name):
            for candidate in sorted(directory.glob(pattern)):
                if os.access(candidate, os.X_OK):
                    return str(candidate)
    raise FileNotFoundError(name)


@contextmanager
def core():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-prevouts-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        proc = subprocess.Popen([daemon, *opts, '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0', '-fallbackfee=0.00020000'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=False):
            args = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
            route = ['-rpcwallet=' + WALLET] if wallet else []
            result = subprocess.run([cli, *opts, *route, method, *args], capture_output=True, text=True, timeout=45)
            if result.returncode:
                raise RuntimeError(method + ': ' + result.stderr.strip())
            raw = result.stdout.strip()
            try:
                return json.loads(raw, parse_float=Decimal)
            except json.JSONDecodeError:
                return raw or None

        try:
            deadline = time.monotonic() + 45
            while True:
                try:
                    rpc('getblockchaininfo')
                    break
                except RuntimeError:
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (RuntimeError, subprocess.TimeoutExpired):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def coin_record(output):
    return {'amount_sat': sats(output['value']), 'script_hex': output['scriptPubKey']['hex']}


def packet_records(rpc, psbt, points):
    decoded = rpc('decodepsbt', psbt)
    require(len(decoded['inputs']) == len(points), 'PSBT input count changed')
    records = []
    for point, txin, entry in zip(points, decoded['tx']['vin'], decoded['inputs']):
        require(all(txin[k] == point[k] for k in ('txid', 'vout')), 'PSBT outpoint changed')
        found = None
        if 'witness_utxo' in entry:
            utxo = entry['witness_utxo']
            found = {'amount_sat': sats(utxo['amount']), 'script_hex': utxo['scriptPubKey']['hex']}
        if 'non_witness_utxo' in entry:
            parent = entry['non_witness_utxo']
            require(parent['txid'] == point['txid'], 'PSBT funding txid mismatch')
            other = coin_record(parent['vout'][point['vout']])
            require(found is None or found == other, 'PSBT funding evidence disagrees')
            found = other
        records.append(found)
    return records


def signed(rpc, packet):
    processed = rpc('walletprocesspsbt', packet, wallet=True)
    final = rpc('finalizepsbt', processed['psbt'])
    require(final['complete'], 'wallet did not finalize the fixture')
    return final['hex']


def run(rpc):
    node = rpc('getnetworkinfo')
    require(node['version'] // 10000 == 28, 'requires Bitcoin Core 28.x')
    rpc('createwallet', WALLET)

    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)

    miner, first, extra, recipient = [address() for _ in range(4)]
    rpc('generatetoaddress', 101, miner)
    funding = rpc('sendmany', '', {first: '1.00000000', extra: '1.00000000'}, wallet=True)
    rpc('generatetoaddress', 1, miner)
    utxos = rpc('listunspent', 1, 9999999, [first, extra], wallet=True)
    by_address = {u['address']: u for u in utxos}
    require(len(utxos) == 2 and set(by_address) == {first, extra}, 'funding outputs missing')
    points = [{'txid': funding, 'vout': by_address[a]['vout']} for a in (first, extra)]
    require(all(u['txid'] == funding for u in utxos), 'unexpected funding transaction')
    expected = [coin_record(rpc('gettxout', funding, p['vout'], False)) for p in points]
    original_fee, replacement_fee = 2000, 6000
    original_packet = rpc('createpsbt', points[:1], [{recipient: btc(expected[0]['amount_sat'] - original_fee)}], 0, True)
    original = signed(rpc, original_packet)
    output_amount = sum(c['amount_sat'] for c in expected) - replacement_fee
    blank = rpc('createpsbt', points, [{recipient: btc(output_amount)}], 0, True)
    require(packet_records(rpc, blank, points) == [None, None], 'fresh fixture unexpectedly has funding data')
    saved = rpc('walletprocesspsbt', blank, False, wallet=True)['psbt']
    require(packet_records(rpc, saved, points) == expected, 'saved wallet evidence incomplete')
    replacement = signed(rpc, saved)
    tx = rpc('decoderawtransaction', replacement)
    require([{k: i[k] for k in ('txid', 'vout')} for i in tx['vin']] == points, 'signed inputs differ from reviewed inputs')
    signed_output_sat = sum(sats(out['value']) for out in tx['vout'])
    require(signed_output_sat == output_amount, 'signed output amount changed')

    def observe(state):
        tip = rpc('getbestblockhash')
        sources = {
            'saved_psbt': packet_records(rpc, saved, points),
            'fresh_utxoupdatepsbt': packet_records(rpc, rpc('utxoupdatepsbt', blank), points),
        }
        for label, include_pool in [('chain_utxos', False), ('mempool_adjusted_utxos', True)]:
            records = []
            for point in points:
                item = rpc('gettxout', point['txid'], point['vout'], include_pool)
                if item is not None:
                    require(item['bestblock'] == tip, 'gettxout returned a different tip')
                records.append(None if item is None else coin_record(item))
            sources[label] = records
        evidence = {}
        for label, records in sources.items():
            require(all(actual is None or actual == known for actual, known in zip(records, expected)), label + ' returned incorrect funding evidence')
            fee = None
            if all(record is not None for record in records):
                fee = sum(record['amount_sat'] for record in records) - signed_output_sat
                require(fee == replacement_fee, label + ' computed a different fee')
            evidence[label] = {'input_amounts_sat': [None if r is None else r['amount_sat'] for r in records], 'computed_fee_sat': fee}
        admission = rpc('testmempoolaccept', [replacement])[0]
        require(admission['txid'] == tx['txid'] and rpc('getbestblockhash') == tip, 'admission identity or tip changed')
        base = sats(admission['fees']['base']) if admission['allowed'] else None
        require(base is None or base == replacement_fee, 'admission fee disagrees with signed amounts')
        return {'state': state, 'tip': tip, 'sources': evidence, 'allowed': admission['allowed'], 'core_base_fee_sat': base, 'reject_reason': admission.get('reject-reason')}

    rows = [observe('before_original_relay')]
    original_id = rpc('sendrawtransaction', original)
    require(rpc('getrawmempool') == [original_id], 'original must be the only pending transaction')
    rows.append(observe('original_in_mempool'))
    block = rpc('generatetoaddress', 1, miner)[0]
    require(original_id in rpc('getblock', block)['tx'], 'original was not mined')
    rows.append(observe('original_confirmed'))
    require([r['allowed'] for r in rows] == [True, True, False], 'unexpected replacement admission sequence')
    require('missing' in (rows[-1]['reject_reason'] or '').lower(), 'confirmed conflict did not fail for a missing input')
    for label, presence in [('saved_psbt', [True, True, True]), ('chain_utxos', [True, True, False]), ('mempool_adjusted_utxos', [True, False, False])]:
        for row, first_present in zip(rows, presence):
            amounts = row['sources'][label]['input_amounts_sat']
            require([v is not None for v in amounts] == [first_present, True], row['state'] + ' unexpected ' + label + ' availability')
    return {'result': 'PASS', 'core': node['subversion'], 'verify_cmd': VERIFY, 'input_order': ['shared_with_original', 'additional_confirmed_input'], 'outpoints': points, 'original_txid': original_id, 'replacement_txid': tx['txid'], 'replacement_wtxid': tx['hash'], 'replacement_vsize': tx['vsize'], 'replacement_output_sat': signed_output_sat, 'original_fee_sat': original_fee, 'replacement_fee_sat': replacement_fee, 'states': rows, 'scope': 'SIT-BIP-0102 wallet fee review using ordinary Taproot key-path payments on one isolated receiver. Saved funding records were checked against both confirmed coins before relay. Fresh PSBT coverage is measured independently in each state.'}


def main():
    with core() as rpc:
        result = run(rpc)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        tmp = Path(output.name)
        json.dump(result, output, indent=2)
        output.write('\n')
    try:
        require(json.loads(tmp.read_text()) == result, 'dataset round trip failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'core': result['core'], 'states': [{'state': r['state'], 'allowed': r['allowed'], 'reject_reason': r['reject_reason'], 'fees_sat': {k: v['computed_fee_sat'] for k, v in r['sources'].items()}} for r in result['states']]}))


if __name__ == '__main__':
    main()
