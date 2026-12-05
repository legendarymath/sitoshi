"""Measure a split-wallet Taproot sweep with a detached host approval on regtest."""
import base64
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
from decimal import Decimal

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sit_bip_0103_split_wallet_approval.json'
UNIT = Decimal(100_000_000)
DEPOSIT = 1_000_000
CAP = 2_000
ALGORITHM = 'ML-DSA-44'
DOMAIN = b'Sitoshi/benchmark/split-wallet-host-approval/v1\x00'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sat(value):
    exact = Decimal(str(value)) * UNIT
    check(exact == exact.to_integral_value(), 'non-integral satoshi amount')
    return int(exact)


def btc(amount):
    return format(Decimal(amount) / UNIT, '.8f')


def encode(value):
    if isinstance(value, str):
        return value
    return json.dumps(value, separators=(',', ':'))


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.args = ['-regtest', '-datadir=' + str(directory), f'-rpcport={port}']
        self.process = None

    def rpc(self, method, *args, wallet=None):
        cmd = ['bitcoin-cli', *self.args, '-rpcwait', '-rpcwaittimeout=20']
        if wallet is not None:
            cmd.append('-rpcwallet=' + wallet)
        result = subprocess.run([*cmd, method, *map(encode, args)], capture_output=True, text=True, timeout=60)
        check(result.returncode == 0, f'{method} failed: {result.stderr.strip()}')
        output = result.stdout.strip()
        try:
            return json.loads(output, parse_float=Decimal)
        except json.JSONDecodeError:
            return output

    def __enter__(self):
        self.process = subprocess.Popen(['bitcoind', *self.args, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.00002000', '-printtoconsole=0'])
        try:
            check(self.rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
        except BaseException:
            self.close()
            raise
        return self

    def close(self):
        if self.process and self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=20)
            finally:
                if self.process.poll() is None:
                    self.process.kill()
                    self.process.wait()

    def __exit__(self, *_):
        self.close()


class ReviewError(ValueError):
    pass


def review(decoded, anchors, destination_script):
    tx = decoded['tx']
    if len(tx['vin']) != len(anchors) or len(decoded['inputs']) != len(anchors):
        raise ReviewError('input count')
    if len(tx['vout']) != 1 or tx['vout'][0]['scriptPubKey']['hex'] != destination_script:
        raise ReviewError('destination')
    message = bytearray(DOMAIN + bytes.fromhex(tx['txid']) + len(anchors).to_bytes(4, 'little'))
    total = 0
    for vin, metadata, anchor in zip(tx['vin'], decoded['inputs'], anchors, strict=True):
        if (vin['txid'], vin['vout']) != (anchor['txid'], anchor['vout']):
            raise ReviewError('outpoint')
        prev = metadata.get('witness_utxo')
        if prev is None:
            raise ReviewError('missing prevout')
        value = sat(prev['amount'])
        script = bytes.fromhex(prev['scriptPubKey']['hex'])
        if (value, script.hex()) != (anchor['value_sat'], anchor['script']):
            raise ReviewError('unconfirmed prevout data')
        total += value
        message.extend(value.to_bytes(8, 'little') + len(script).to_bytes(4, 'little') + script)
    fee = total - sat(tx['vout'][0]['value'])
    if not 0 <= fee <= CAP:
        raise ReviewError('fee cap')
    message.extend(CAP.to_bytes(8, 'little'))
    return bytes(message), fee


def must_refuse(decoded, anchors, destination_script, expected):
    try:
        review(decoded, anchors, destination_script)
    except ReviewError as exc:
        check(str(exc) == expected, f'expected {expected}, got {exc}')
        return
    raise RuntimeError(f'accepted control: {expected}')


def wire_bytes(psbt):
    return len(base64.b64decode(psbt, validate=True))


def exercise(node):
    rpc = node.rpc
    owners = ('left', 'right')
    for name in ('miner', *owners):
        rpc('createwallet', name)
    mining_address = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, mining_address)
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet=name) for name in owners]
    funding_id = rpc('sendmany', '', {addr: btc(DEPOSIT) for addr in addresses}, wallet='miner')
    funding_block, = rpc('generatetoaddress', 1, mining_address)
    funding = rpc('getrawtransaction', funding_id, True, funding_block)
    anchors = []
    for address in addresses:
        out, = [item for item in funding['vout'] if item['scriptPubKey'].get('address') == address]
        check(out['scriptPubKey']['type'] == 'witness_v1_taproot' and sat(out['value']) == DEPOSIT, 'funding output')
        anchors.append({'txid': funding_id, 'vout': out['n'], 'value_sat': DEPOSIT, 'script': out['scriptPubKey']['hex']})
    inputs = [{'txid': a['txid'], 'vout': a['vout']} for a in anchors]
    destination = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    script = rpc('getaddressinfo', destination, wallet='miner')['scriptPubKey']

    def unsigned(fee):
        return rpc('createpsbt', inputs, [{destination: btc(2 * DEPOSIT - fee)}])

    blank = unsigned(CAP)
    must_refuse(rpc('decodepsbt', blank), anchors, script, 'missing prevout')
    over = rpc('utxoupdatepsbt', unsigned(CAP + 1))
    must_refuse(rpc('decodepsbt', over), anchors, script, 'fee cap')
    ready = rpc('utxoupdatepsbt', blank)
    reviewed = rpc('decodepsbt', ready)
    message, fee = review(reviewed, anchors, script)
    check(fee == CAP and sat(reviewed['fee']) == fee, 'review and Core fee disagree')
    with oqs.Signature(ALGORITHM) as signer:
        public_key = signer.generate_keypair()
        signature = signer.sign(message)
    check(len(public_key) == 1312 and len(signature) == 2420, 'ML-DSA-44 wire sizes')
    sizes = {'unsigned': wire_bytes(blank), 'with_prevouts': wire_bytes(ready)}
    partials = []
    with oqs.Signature(ALGORITHM) as verifier:
        def check_receipt(decoded):
            candidate, candidate_fee = review(decoded, anchors, script)
            check(candidate_fee == fee and candidate == message, 'review changed')
            check(verifier.verify(candidate, signature, public_key), 'receipt failed verification')

        check_receipt(reviewed)
        for index, name in enumerate(owners):
            result = rpc('walletprocesspsbt', ready, True, 'DEFAULT', False, False, wallet=name)
            part = result['psbt']
            decoded = rpc('decodepsbt', part)
            signed = [i for i, item in enumerate(decoded['inputs']) if item.get('taproot_key_path_sig')]
            check(signed == [index], f'{name} signed unexpected inputs: {signed}')
            check(not rpc('finalizepsbt', part)['complete'], 'one wallet completed the spend')
            check_receipt(decoded)
            sizes[name + '_partial'] = wire_bytes(part)
            partials.append(part)
        finals = []
        for label, order in [('left_right', partials), ('right_left', partials[::-1])]:
            merged = rpc('combinepsbt', order)
            check_receipt(rpc('decodepsbt', merged))
            final = rpc('finalizepsbt', merged)
            check(final['complete'], f'{label} incomplete')
            sizes[label + '_merged'] = wire_bytes(merged)
            finals.append(final['hex'])
        check(finals[0] == finals[1], 'merge order changed final wire bytes')
        allowed, = rpc('testmempoolaccept', [finals[0]])
        check(allowed['allowed'], f'admission failed: {allowed}')
        txid = rpc('sendrawtransaction', finals[0])
        block, = rpc('generatetoaddress', 1, mining_address)
        mined = rpc('getrawtransaction', txid, True, block)
        check(mined['hex'] == finals[0] and txid == reviewed['tx']['txid'], 'mined spend identity')
        witness_sizes = [[len(bytes.fromhex(x)) for x in vin['txinwitness']] for vin in mined['vin']]
        check(witness_sizes == [[64], [64]], 'expected two Taproot DEFAULT key-path signatures')
        mined_message, mined_fee = review({'tx': mined, 'inputs': reviewed['inputs']}, anchors, script)
        check(verifier.verify(mined_message, signature, public_key), 'mined payment differs from approval')
        height = rpc('getblockheader', block)['height']
        stats = rpc('getblockstats', height, ['blockhash', 'txs', 'totalfee'])
        check(stats == {'blockhash': block, 'txs': 2, 'totalfee': mined_fee} and mined_fee == fee, 'block fee reconciliation')
    return {'schema': 'sitoshi/0103/split-wallet-approval/1', 'core_version': rpc('getnetworkinfo')['version'], 'algorithm': ALGORITHM, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'funding_block': funding_block, 'confirmed_prevouts': anchors, 'block': block, 'txid': txid, 'wtxid': mined['hash'], 'review_message_hex': message.hex(), 'approval_public_key_hex': public_key.hex(), 'detached_signature_hex': signature.hex(), 'mined_tx_hex': mined['hex'], 'psbt_bytes': sizes, 'final_tx_bytes': len(bytes.fromhex(mined['hex'])), 'weight_wu': mined['weight'], 'vsize': mined['vsize'], 'schnorr_witness_item_bytes': witness_sizes, 'detached_approval_bytes': len(signature), 'mined_fee_sat': mined_fee, 'refused_before_signing': ['missing prevout', 'fee cap'], 'merge_orders_byte_identical': True, 'scope': 'Two stock Core descriptor wallets and one host ML-DSA approval over the unsigned transaction ID, confirmed input amounts and scripts, and fee cap. The receipt framing is specific to this transport benchmark. Core enforces the two Schnorr signatures. Lifetime reservations and physical signer persistence require their own evidence.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-split-wallet-') as directory:
        with Node(directory) as node:
            result = exercise(node)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        path = Path(output.name)
        try:
            json.dump(result, output, indent=2, sort_keys=True)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(path.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), **{k: result[k] for k in ('psbt_bytes', 'weight_wu', 'mined_fee_sat', 'merge_orders_byte_identical')}}))


if __name__ == '__main__':
    main()
