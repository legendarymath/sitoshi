"""Measure the wallet impact of the proposed Hourglass version marker on a saved child.

Run from the repository root. Requires stock bitcoind on PATH or BITCOIND set.
All keys are public test fixtures used only on a private, disconnected regtest.
"""

import base64
from contextlib import contextmanager
from datetime import datetime, timezone
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/hourglass_presigned_recovery_chain.json'
SAT = 100_000_000
DEPOSIT = 50_000_000
FEE = 2_000
BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def test_wif(scalar):
    payload = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    encoded = ''
    while number:
        number, digit = divmod(number, 58)
        encoded = BASE58[digit] + encoded
    return encoded


@contextmanager
def isolated_core():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'Set BITCOIND to the RunPod bitcoind executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-presigned-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-discover=0', '-acceptnonstdtxn=0', '-printtoconsole=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}',
                f'-datadir={directory}']
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest' / '.cookie'
        opener = build_opener(ProxyHandler({}))

        def rpc(method, *params):
            token = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
            req = Request(f'http://127.0.0.1:{port}/', data=body, headers={
                'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            try:
                with opener.open(req, timeout=60) as response:
                    reply = json.load(response)
            except HTTPError as error:
                reply = json.loads(error.read())
            if reply.get('error'):
                raise RuntimeError(f'{method} failed: {reply["error"]}')
            return reply['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                require(process.poll() is None, 'Private regtest node exited during startup')
                try:
                    chain = rpc('getblockchaininfo')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.2)
            require(chain['chain'] == 'regtest' and chain['blocks'] == 0, 'Expected a fresh regtest')
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def little(value, size):
    return value.to_bytes(size, 'little')


def unsigned(version, txid, index, outputs):
    # Every fixture transaction has one input, an empty scriptSig and short output scripts.
    raw = little(version, 4) + b'\x01' + bytes.fromhex(txid)[::-1] + little(index, 4)
    raw += b'\x00' + b'\xff' * 4 + bytes([len(outputs)])
    for value, script_hex in outputs:
        script = bytes.fromhex(script_hex)
        require(len(script) < 253, 'Output script exceeds fixture serializer')
        raw += little(value, 8) + bytes([len(script)]) + script
    return (raw + little(0, 4)).hex()


def sign(rpc, raw, key, prevouts=()):
    result = rpc('signrawtransactionwithkey', raw, [key], list(prevouts), 'ALL')
    require(result['complete'], 'Incomplete fixture signature')
    return result['hex'], rpc('decoderawtransaction', result['hex'])


def address_and_script(rpc, key):
    descriptor = rpc('getdescriptorinfo', f'wpkh({key})')['descriptor']
    address, = rpc('deriveaddresses', descriptor)
    return address, rpc('validateaddress', address)['scriptPubKey']


def retarget_saved_child(raw, old_txid, new_txid):
    data = bytes.fromhex(raw)
    require(data[4:7] == bytes.fromhex('000101'), 'Expected witness serialization and one input')
    require(data[7:39] == bytes.fromhex(old_txid)[::-1], 'Unexpected saved outpoint')
    require(data[39:43] == little(0, 4), 'Expected parent output zero')
    return (data[:7] + bytes.fromhex(new_txid)[::-1] + data[39:]).hex()


def block_with(rpc, address, raw, txid):
    block_hash = rpc('generateblock', address, [raw])['hash']
    block = rpc('getblock', block_hash, 1)
    require(block['tx'][1:] == [txid], 'Explicit block did not confirm exactly the supplied spend')
    return {'hash': block_hash, 'height': block['height'], 'confirmed_txid': txid}


def measure(rpc):
    withdrawal_key, recovery_key = test_wif(1), test_wif(2)
    miner, payout_script = address_and_script(rpc, withdrawal_key)
    _, recovery_script = address_and_script(rpc, recovery_key)
    require(payout_script != recovery_script, 'Fixture requires separate signers')
    generator_pubkey = '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
    p2pk = '21' + generator_pubkey + 'ac'
    first = rpc('generatetoaddress', 101, miner)[0]
    coinbase = rpc('getblock', first, 2)['tx'][0]
    coin, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == payout_script]
    balance = int(Decimal(str(coin['value'])) * SAT)
    funding = unsigned(2, coinbase['txid'], coin['n'], [(DEPOSIT, p2pk), (balance - DEPOSIT - FEE, payout_script)])
    funding_raw, funded = sign(rpc, funding, withdrawal_key)
    block_with(rpc, miner, funding_raw, funded['txid'])
    deposit = rpc('gettxout', funded['txid'], 0)
    require(deposit['scriptPubKey']['hex'] == p2pk and Decimal(str(deposit['value'])) * SAT == DEPOSIT,
            'Confirmed P2PK deposit mismatch')

    parent_outputs = [(DEPOSIT - FEE, recovery_script)]
    old_raw, old = sign(rpc, unsigned(2, funded['txid'], 0, parent_outputs), withdrawal_key)
    child_outputs = [(DEPOSIT - 2 * FEE, payout_script)]
    saved_unsigned = unsigned(2, old['txid'], 0, child_outputs)
    old_prev = {'txid': old['txid'], 'vout': 0, 'scriptPubKey': recovery_script,
                'amount': format(Decimal(DEPOSIT - FEE) / SAT, '.8f')}
    saved_raw, saved = sign(rpc, saved_unsigned, recovery_key, [old_prev])
    original_package = rpc('testmempoolaccept', [old_raw, saved_raw])
    require([r.get('txid') for r in original_package] == [old['txid'], saved['txid']]
            and all(r.get('allowed') is True for r in original_package),
            f'Original pre-signed package failed its control: {original_package}')
    require(rpc('getrawmempool') == [], 'Baseline must leave the original outpoint unconfirmed')

    marked_raw, marked = sign(rpc, unsigned(4, funded['txid'], 0, parent_outputs), withdrawal_key)
    require((old['version'], marked['version']) == (2, 4), 'Unexpected parent versions')
    require(old['vout'] == marked['vout'] and old['locktime'] == marked['locktime'], 'Parent payment changed')
    for field in ('txid', 'vout', 'sequence'):
        require(old['vin'][0][field] == marked['vin'][0][field], f'Parent input {field} changed')
    require(old['txid'] != marked['txid'], 'Expected distinct parent transaction IDs')
    parent_block = block_with(rpc, miner, marked_raw, marked['txid'])
    require(rpc('gettxout', old['txid'], 0) is None and rpc('gettxout', marked['txid'], 0) is not None,
            'Expected only the marked parent output to exist')

    stale, = rpc('testmempoolaccept', [saved_raw])
    require(stale.get('allowed') is False and 'missing' in stale.get('reject-reason', '').lower(),
            f'Expected an unavailable original input: {stale}')
    copied_raw = retarget_saved_child(saved_raw, old['txid'], marked['txid'])
    copied = rpc('decoderawtransaction', copied_raw)
    require(copied['vin'][0]['txinwitness'] == saved['vin'][0]['txinwitness'] and copied['vout'] == saved['vout'],
            'Retargeting changed the saved witness or payment')
    copied_result, = rpc('testmempoolaccept', [copied_raw])
    reason = copied_result.get('reject-reason', '').lower()
    require(copied_result.get('allowed') is False and ('script' in reason or 'signature' in reason),
            f'Expected script verification to reject the copied signature: {copied_result}')

    fresh_raw, fresh = sign(rpc, unsigned(2, marked['txid'], 0, child_outputs), recovery_key)
    require(fresh['txid'] == copied['txid'] and fresh['hash'] != copied['hash'],
            'Recovery signer must change only the witness of the retargeted transaction')
    restored, = rpc('testmempoolaccept', [fresh_raw])
    require(restored.get('allowed') is True, f'Freshly signed recovery rejected: {restored}')
    recovery_block = block_with(rpc, miner, fresh_raw, fresh['txid'])
    final_coin = rpc('gettxout', fresh['txid'], 0)
    require(final_coin['scriptPubKey']['hex'] == payout_script
            and Decimal(str(final_coin['value'])) * SAT == DEPOSIT - 2 * FEE, 'Final payout mismatch')

    return {'schema_version': 1, 'proposal': 'sit-bip-0401-exposed-key-rate-limit',
            'bitcoin_core': rpc('getnetworkinfo')['subversion'], 'chain': 'regtest',
            'acceptnonstdtxn': False, 'sighash': 'ALL', 'modeled_tagged_deposit_sat': DEPOSIT,
            'parent_fee_sat': FEE, 'recovery_fee_sat': FEE, 'final_payment_sat': DEPOSIT - 2 * FEE,
            'original_v2_package_admission': original_package, 'marked_v4_parent_block': parent_block,
            'saved_child_after_parent_change': stale, 'retargeted_child_with_saved_witness': copied_result,
            'retargeted_child_with_fresh_witness': restored, 'recovery_block': recovery_block,
            'original_parent_txid': old['txid'], 'marked_parent_txid': marked['txid'],
            'retargeted_txid': copied['txid'], 'saved_signature_wtxid_after_retarget': copied['hash'],
            'fresh_signature_wtxid_after_retarget': fresh['hash'],
            'scope': 'One two-key P2PK-to-P2WPKH recovery chain using SIGHASH_ALL. The P2PK deposit is designated tagged by the fixture. Stock Core supplies signature checks, package admission and confirmations. Hourglass activation and tag enforcement are outside this run.'}


def main():
    with isolated_core() as rpc:
        result = measure(rpc)
    result['measured_at_utc'] = datetime.now(timezone.utc).isoformat()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        pending = Path(output.name)
        json.dump(result, output, indent=2, sort_keys=True, allow_nan=False)
        output.write('\n')
    try:
        require(json.loads(pending.read_text(encoding='utf-8')) == result, 'Dataset readback failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps(result, indent=2))
    print('PASS benchmarks/hourglass_presigned_recovery_chain.json')


if __name__ == '__main__':
    main()
