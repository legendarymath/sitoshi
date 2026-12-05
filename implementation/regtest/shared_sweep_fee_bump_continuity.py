"""Measure offline approval continuity for two fee bumps of the same sweep.

Core enforces the Taproot signatures. A host-side ML-DSA receipt covers the
reviewed txid and ordered confirmed prevouts. Its encoding is a test fixture.
Run from the checkout with Python 3, liboqs-python and bitcoind on PATH.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'shared_sweep_fee_bump_continuity.json'
COIN = 100_000_000
INPUTS = 8
BASE_FEE = 2_000
TOTAL_FEE = 10_000


def sats(value):
    exact = Decimal(str(value)) * COIN
    assert exact == exact.to_integral_value()
    return int(exact)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


@contextmanager
def node(directory):
    directory.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind missing from PATH and BITCOIND')
    args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002',
            '-printtoconsole=0', f'-rpcport={port}', f'-datadir={directory}']
    proc = subprocess.Popen(args)
    cookie = directory / 'regtest' / '.cookie'
    def rpc(method, *params, wallet=None):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        url = f'http://127.0.0.1:{port}/' + (f'wallet/{wallet}' if wallet else '')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'sweep', 'method': method, 'params': params}).encode()
        request = urllib.request.Request(url, data=body, headers={
            'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(request, timeout=60) as reply:
                result = json.load(reply, parse_float=Decimal)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result.get('error'):
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']
    try:
        deadline = time.monotonic() + 60
        while True:
            if proc.poll() is not None:
                raise RuntimeError(f'bitcoind exited with {proc.returncode}')
            try:
                assert rpc('getblockchaininfo')['chain'] == 'regtest'
                break
            except (OSError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.15)
        yield rpc
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def sign(rpc, wallet, inputs, address, amount):
    raw = rpc('createrawtransaction', inputs, {address: btc(amount)})
    signed = rpc('signrawtransactionwithwallet', raw, wallet=wallet)
    assert signed['complete'], signed.get('errors')
    return signed['hex'], rpc('decoderawtransaction', signed['hex'])


def review(tx, prevouts, destination_script, fee_limit):
    # The signer knows the confirmed prevouts and approves one exact recipient.
    keys = [(v['txid'], v['vout']) for v in tx['vin']]
    assert len(keys) == len(prevouts) and set(keys) == set(prevouts)
    assert len(tx['vout']) == 1
    out = tx['vout'][0]
    assert out['scriptPubKey']['hex'] == destination_script
    ordered = [prevouts[key] for key in keys]
    fee = sum(p['sats'] for p in ordered) - sats(out['value'])
    if not 0 <= fee <= fee_limit:
        raise ValueError('fee outside approval')
    record = {'domain': 'Sitoshi/regtest/sweep-fee-review/1', 'txid': tx['txid'],
              'confirmed_prevouts': ordered, 'fee_sat': fee}
    wire = json.dumps(record, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(wire).digest(), fee


def signatures(tx):
    sigs = []
    for vin in tx['vin']:
        witness = vin['txinwitness']
        assert len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64
        sigs.append(witness[0])
    return sigs


def mine_case(rpc, miner, txids):
    assert set(rpc('getrawmempool')) == set(txids)
    fees = [sats(rpc('getmempoolentry', txid)['fees']['base']) for txid in txids]
    block_hash, = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', block_hash, 2)
    mined = block['tx'][1:]
    assert [tx['txid'] for tx in mined] == txids
    assert sum(fees) == TOTAL_FEE
    rows = [{'txid': tx['txid'], 'wtxid': tx['hash'], 'fee_sat': fee,
             'vsize': tx['vsize'], 'weight': tx['weight']} for tx, fee in zip(mined, fees)]
    return mined, {'block_hash': block_hash, 'transactions': rows,
                   'total_fee_sat': sum(fees), 'total_vbytes': sum(tx['vsize'] for tx in mined)}


def trial(cpfp, rbf):
    for name in ('owners', 'recipient'):
        cpfp('createwallet', name)
    def address(wallet):
        return cpfp('getnewaddress', '', 'bech32m', wallet=wallet)
    miner = address('owners')
    blocks = cpfp('generatetoaddress', 101, miner)
    deposits = [address('owners') for _ in range(INPUTS)]
    assert len(set(deposits)) == INPUTS
    funding = cpfp('sendmany', '', dict.fromkeys(deposits, btc(1_000_000)), wallet='owners')
    blocks += cpfp('generatetoaddress', 1, miner)
    for block_hash in blocks:
        assert rbf('submitblock', cpfp('getblock', block_hash, 0)) is None
    tip = cpfp('getbestblockhash')
    assert tip == rbf('getbestblockhash')
    funding_tx = cpfp('getrawtransaction', funding, True, tip)
    prevouts, inputs = {}, []
    for out in funding_tx['vout']:
        spk = out['scriptPubKey']
        if spk.get('address') not in deposits:
            continue
        index = out['n']
        for rpc in (cpfp, rbf):
            coin = rpc('gettxout', funding, index)
            assert coin['scriptPubKey']['hex'] == spk['hex'] and coin['value'] == out['value']
        prevouts[funding, index] = {'txid': funding, 'vout': index,
                                    'sats': sats(out['value']), 'script': spk['hex']}
        inputs.append({'txid': funding, 'vout': index, 'sequence': 0xfffffffd})
    assert len(inputs) == len({p['script'] for p in prevouts.values()}) == INPUTS
    total = sum(p['sats'] for p in prevouts.values())
    dest = address('recipient')
    script = cpfp('getaddressinfo', dest, wallet='recipient')['scriptPubKey']
    first_raw, first = sign(cpfp, 'owners', inputs, dest, total - BASE_FEE)
    bump_raw, bump = sign(cpfp, 'owners', inputs, dest, total - TOTAL_FEE)
    assert first['txid'] != bump['txid']
    assert [v['vout'] for v in first['vin']] == [v['vout'] for v in bump['vin']]
    original, fee = review(first, prevouts, script, BASE_FEE)
    assert fee == BASE_FEE
    try:
        review(bump, prevouts, script, BASE_FEE)
    except ValueError as exc:
        assert str(exc) == 'fee outside approval'
    else:
        raise AssertionError('old fee limit authorized the replacement')
    replacement, fee = review(bump, prevouts, script, TOTAL_FEE)
    assert fee == TOTAL_FEE
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        original_sig = signer.sign(original)
        assert signer.verify(original, original_sig, pk)
        assert not signer.verify(replacement, original_sig, pk)
        replacement_sig = signer.sign(replacement)
        for rpc in (cpfp, rbf):
            assert rpc('sendrawtransaction', first_raw) == first['txid']
        assert rbf('sendrawtransaction', bump_raw) == bump['txid']
        child_raw, child = sign(cpfp, 'recipient', [{'txid': first['txid'], 'vout': 0}],
                                address('recipient'), total - TOTAL_FEE)
        assert cpfp('sendrawtransaction', child_raw) == child['txid']
        a, a_report = mine_case(cpfp, miner, [first['txid'], child['txid']])
        b, b_report = mine_case(rbf, miner, [bump['txid']])
        assert [r['fee_sat'] for r in a_report['transactions']] == [BASE_FEE, TOTAL_FEE - BASE_FEE]
        assert sats(a[1]['vout'][0]['value']) == sats(b[0]['vout'][0]['value']) == total - TOTAL_FEE
        for mined, cap, approval, old_ok, report in (
                (a[0], BASE_FEE, original_sig, True, a_report),
                (b[0], TOTAL_FEE, replacement_sig, False, b_report)):
            digest, _ = review(mined, prevouts, script, cap)
            retained = signer.verify(digest, original_sig, pk)
            assert retained == old_ok and signer.verify(digest, approval, pk)
            changes = sum(x != y for x, y in zip(signatures(first), signatures(mined), strict=True))
            assert changes == (0 if old_ok else INPUTS)
            report.update(original_ml_dsa_approval_valid=retained, changed_owner_schnorr_signatures=changes,
                          approval_message_sha256=digest.hex(), ml_dsa_approval_bytes=len(approval))
    return {'schema': 'sitoshi/shared-sweep-fee-bump/1', 'common_tip': tip,
            'core_version': cpfp('getnetworkinfo')['subversion'], 'liboqs_version': oqs.oqs_version(),
            'input_count': len(inputs), 'original_txid': first['txid'], 'recipient_cpfp': a_report,
            'sender_rbf': b_report, 'scope': 'Core Taproot key-path spends and host-side ML-DSA review receipt',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-sweep-fees-') as work:
        with node(Path(work) / 'cpfp') as cpfp, node(Path(work) / 'rbf') as rbf:
            result = trial(cpfp, rbf)
    payload = json.dumps(result, sort_keys=True, indent=2) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as f:
        f.write(payload)
    os.replace(f.name, DATASET)
    print(payload, end='')


if __name__ == '__main__':
    main()
