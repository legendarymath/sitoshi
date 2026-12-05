"""Check an absolute wallet fee authorization across Core mempool replacements.

The approval file represents a trusted owner record. Each request runs in a
fresh process. The host supplies the proposed unsigned transaction. Bitcoin
Core supplies transaction decoding, Taproot signing, relay policy and mining.
"""
import hashlib
import json
import socket
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_absolute_fee_ceiling_restart.json'
VERIFY = 'python3 implementation/regtest/sweep_absolute_fee_ceiling_restart.py'
COIN = 100_000_000
RBF_SEQUENCE = 0xfffffffd


def sat(amount):
    exact = Decimal(str(amount)) * COIN
    if exact != exact.to_integral_value():
        raise ValueError('fractional satoshi')
    return int(exact)


def btc(amount_sat):
    return format(Decimal(amount_sat) / COIN, '.8f')


def rpc(node, method, *args, wallet=None, wait=False):
    cmd = ['bitcoin-cli', '-regtest', '-datadir=' + node['directory'],
           '-rpcport=' + str(node['port'])]
    if wait:
        cmd.extend(['-rpcwait', '-rpcwaittimeout=30'])
    if wallet:
        cmd.append('-rpcwallet=' + wallet)
    cmd.extend([method, *(v if isinstance(v, str) else json.dumps(v) for v in args)])
    result = subprocess.run(cmd, text=True, capture_output=True, timeout=50)
    if result.returncode:
        raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
    value = result.stdout.strip()
    if value.startswith(('{', '[')):
        return json.loads(value, parse_float=Decimal)
    return value


def review(request):
    node = request['node']
    approval_path = Path(request['approval'])
    calls = 0

    def refuse(reason, fee=None):
        return {'outcome': reason, 'absolute_fee_sat': fee, 'sign_rpc_calls': calls}

    if not approval_path.is_file():
        return refuse('fresh approval required')
    approval = json.loads(approval_path.read_text())
    funding = rpc(node, 'decoderawtransaction', request['funding_hex'])
    if funding['txid'] != approval['funding_txid']:
        return refuse('funding transaction mismatch')
    prev = funding['vout'][approval['vout']]
    tx = rpc(node, 'decoderawtransaction', request['unsigned_hex'])
    if tx['version'] != 2 or tx['locktime'] != 0 or len(tx['vin']) != 1:
        return refuse('transaction frame changed')
    vin = tx['vin'][0]
    expected = (funding['txid'], prev['n'], RBF_SEQUENCE)
    if (vin.get('txid'), vin.get('vout'), vin.get('sequence')) != expected:
        return refuse('approved input changed')
    if vin['scriptSig']['hex'] or vin.get('txinwitness'):
        return refuse('expected an unsigned input')
    outputs = tx['vout']
    scripts = [out['scriptPubKey']['hex'] for out in outputs]
    if scripts != [approval['recipient_script'], approval['change_script']]:
        return refuse('output scripts changed')
    if sat(outputs[0]['value']) != approval['recipient_sat']:
        return refuse('recipient amount changed')
    fee = sat(prev['value']) - sum(sat(out['value']) for out in outputs)
    if not 0 <= fee <= approval['fee_ceiling_sat']:
        return refuse('outside absolute fee ceiling', fee)
    prevout = {'txid': funding['txid'], 'vout': prev['n'],
               'amount': btc(sat(prev['value'])), 'scriptPubKey': prev['scriptPubKey']['hex']}
    calls += 1
    signed = rpc(node, 'signrawtransactionwithwallet', request['unsigned_hex'],
                 [prevout], wallet='owner')
    if not signed['complete']:
        raise RuntimeError('Core did not complete the authorized signature')
    return {'outcome': 'signed', 'absolute_fee_sat': fee,
            'sign_rpc_calls': calls, 'signed_hex': signed['hex']}


def fresh_review(node, approval_path, funding_hex, unsigned_hex):
    request = {'node': node, 'approval': str(approval_path),
               'funding_hex': funding_hex, 'unsigned_hex': unsigned_hex}
    run = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--review'],
                         input=json.dumps(request), text=True, capture_output=True, timeout=60)
    if run.returncode:
        raise RuntimeError(run.stderr.strip())
    return json.loads(run.stdout)


def trial(node, directory):
    assert rpc(node, 'getblockchaininfo', wait=True)['chain'] == 'regtest'
    version = rpc(node, 'getnetworkinfo')['version']
    for wallet in ('owner', 'receiver'):
        rpc(node, 'createwallet', wallet)
    miner = rpc(node, 'getnewaddress', '', 'bech32m', wallet='owner')
    rpc(node, 'generatetoaddress', 101, miner)
    deposit = rpc(node, 'getnewaddress', '', 'bech32m', wallet='owner')
    recipient = rpc(node, 'getnewaddress', '', 'bech32m', wallet='receiver')
    change = rpc(node, 'getrawchangeaddress', 'bech32m', wallet='owner')
    funding_sat, payment_sat, ceiling = 200_000, 70_000, 4_000
    funding_id = rpc(node, 'sendtoaddress', deposit, btc(funding_sat), wallet='owner')
    funding_block = rpc(node, 'generatetoaddress', 1, miner)[0]
    funding_hex = rpc(node, 'getrawtransaction', funding_id, False, funding_block)
    funding = rpc(node, 'decoderawtransaction', funding_hex)
    deposit_script = rpc(node, 'getaddressinfo', deposit, wallet='owner')['scriptPubKey']
    matches = [out for out in funding['vout'] if out['scriptPubKey']['hex'] == deposit_script]
    assert len(matches) == 1 and sat(matches[0]['value']) == funding_sat
    index = matches[0]['n']
    approval = {'funding_txid': funding_id, 'vout': index,
                'recipient_script': rpc(node, 'getaddressinfo', recipient, wallet='receiver')['scriptPubKey'],
                'change_script': rpc(node, 'getaddressinfo', change, wallet='owner')['scriptPubKey'],
                'recipient_sat': payment_sat, 'fee_ceiling_sat': ceiling}
    approval_path = directory / 'original-approval.json'
    approval_bytes = json.dumps(approval, sort_keys=True).encode()
    approval_path.write_bytes(approval_bytes)
    inputs = [{'txid': funding_id, 'vout': index, 'sequence': RBF_SEQUENCE}]

    def candidate(fee, payment=payment_sat):
        outputs = [{recipient: btc(payment)}, {change: btc(funding_sat - payment - fee)}]
        return rpc(node, 'createrawtransaction', inputs, outputs, 0, True)

    rows = []
    for fee in (1_000, 2_500, ceiling):
        result = fresh_review(node, approval_path, funding_hex, candidate(fee))
        assert (result['outcome'], result['absolute_fee_sat'], result['sign_rpc_calls']) == ('signed', fee, 1)
        signed_hex = result.pop('signed_hex')
        decoded = rpc(node, 'decoderawtransaction', signed_hex)
        accepted = rpc(node, 'testmempoolaccept', [signed_hex])[0]
        assert accepted['allowed'], accepted
        txid = rpc(node, 'sendrawtransaction', signed_hex)
        assert txid == decoded['txid'] and rpc(node, 'getrawmempool') == [txid]
        entry = rpc(node, 'getmempoolentry', txid)
        assert sat(entry['fees']['base']) == fee
        rows.append(dict(result, txid=txid, wtxid=decoded['hash'], weight_wu=decoded['weight'],
                         mempool_fee_sat=sat(entry['fees']['base'])))
    controls = {}
    for name, path, raw, expected, expected_fee in (
        ('one_sat_above', approval_path, candidate(ceiling + 1), 'outside absolute fee ceiling', ceiling + 1),
        ('missing_record_at_ceiling', directory / 'absent.json', candidate(ceiling), 'fresh approval required', None),
        ('recipient_plus_one', approval_path, candidate(ceiling, payment_sat + 1), 'recipient amount changed', None),
    ):
        result = fresh_review(node, path, funding_hex, raw)
        assert result == {'outcome': expected, 'absolute_fee_sat': expected_fee, 'sign_rpc_calls': 0}, result
        controls[name] = result
    assert approval_path.read_bytes() == approval_bytes
    block_hash = rpc(node, 'generatetoaddress', 1, miner)[0]
    block = rpc(node, 'getblock', block_hash, 1)
    assert block['tx'][1:] == [rows[-1]['txid']]
    mined_hex = rpc(node, 'getrawtransaction', rows[-1]['txid'], False, block_hash)
    assert mined_hex == signed_hex
    mined = rpc(node, 'decoderawtransaction', mined_hex)
    assert mined['hash'] == rows[-1]['wtxid']
    stats = rpc(node, 'getblockstats', block['height'], ['blockhash', 'totalfee'])
    wallet_fee = -sat(rpc(node, 'gettransaction', mined['txid'], wallet='owner')['fee'])
    assert stats['blockhash'] == block_hash and stats['totalfee'] == wallet_fee == ceiling
    return {'schema': 'sitoshi/sweep-absolute-fee-ceiling-restart/1', 'verify_cmd': VERIFY,
            'core_version': version, 'approval': approval, 'funding_block': funding_block,
            'funding_hex': funding_hex, 'signed_and_relayed': rows, 'refusals': controls,
            'mined_hex': mined_hex, 'mined_block': block_hash, 'wallet_fee_sat': wallet_fee,
            'block_fee_sat': stats['totalfee'], 'exact_released_witness_mined': True,
            'scope': 'Core Taproot wallet, one confirmed input, fixed output scripts and a trusted approval file. Each review process starts fresh. R5 signing, physical storage rollback and owner interaction are outside this fixture.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-absolute-fee-') as temp:
        directory = Path(temp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = {'directory': temp, 'port': port}
        daemon = subprocess.Popen(['bitcoind', '-regtest', '-datadir=' + temp, '-rpcport=' + str(port),
                                   '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002',
                                   '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            data = trial(node, directory)
        finally:
            if daemon.poll() is None:
                daemon.terminate()
                try:
                    daemon.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()
    encoded = (json.dumps(data, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as output:
        output.write(encoded)
        staging = Path(output.name)
    staging.replace(DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(encoded).hexdigest(),
                      'relayed_fees_sat': [row['mempool_fee_sat'] for row in data['signed_and_relayed']],
                      'controls': data['refusals'], 'mined_fee_sat': data['block_fee_sat'],
                      'core_version': data['core_version']}))


if __name__ == '__main__':
    if sys.argv[1:] == ['--review']:
        print(json.dumps(review(json.load(sys.stdin))))
    else:
        main()
