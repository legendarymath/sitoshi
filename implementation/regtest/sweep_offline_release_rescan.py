"""Measure which offline sweep releases a Bitcoin Core descriptor backup can recover.

The signer uses ordinary Taproot key-path spends. This tests Core wallet history
as a possible evidence source for the 0102 BUMP/NEW decision. It does not run
an 0102 signer or use wallet history as permission to sign a replacement.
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
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_offline_release_rescan.json'
SAT = Decimal(100_000_000)
FEES = {'original': 1_000, 'replacement': 2_000}
PAYMENT = 70_000
INPUT_VALUE = 50_000
INPUT_COUNT = 13


class RpcError(Exception):
    def __init__(self, error):
        self.code = error['code']
        super().__init__(error['message'])


class Core:
    def __init__(self, directory, port):
        self.url = f'http://127.0.0.1:{port}/'
        self.cookie = directory / 'regtest' / '.cookie'
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=None):
        url = self.url if wallet is None else self.url + 'wallet/' + quote(wallet, safe='')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 'sweep', 'method': method, 'params': params}).encode()
        req = Request(url, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            response = self.http.open(req, timeout=60)
        except HTTPError as exc:
            response = exc
        with response:
            reply = json.load(response, parse_float=Decimal)
        if reply['error'] is not None:
            raise RpcError(reply['error'])
        return reply['result']


def sats(value):
    amount = Decimal(value) * SAT
    assert amount == amount.to_integral_value(), amount
    return int(amount)


def btc(amount):
    return format(Decimal(amount) / SAT, '.8f')


def wallet_tx(core, wallet, txid):
    try:
        return core.call('gettransaction', txid, wallet=wallet)
    except RpcError as exc:
        if exc.code != -5:
            raise
        return None


def observe(core, wallet, inputs, ids):
    coins = core.call('listunspent', 1, 9999999, wallet=wallet)
    wallet_coins = {(row['txid'], row['vout']): sats(row['amount']) for row in coins}
    return {
        'tip': core.call('getbestblockhash'),
        'mempool_txids': sorted(core.call('getrawmempool')),
        'funding_sats_still_spendable': [wallet_coins.get((i['txid'], i['vout'])) for i in inputs],
        'wallet_knows_release': {name: wallet_tx(core, wallet, txid) is not None for name, txid in ids.items()},
    }


def restores(core, old, new, backup):
    core.call('unloadwallet', old)
    result = core.call('restorewallet', new, str(backup))
    assert result['name'] == new


def trial(core, directory):
    core.call('createwallet', 'miner')
    core.call('createwallet', 'owner')
    mining = core.call('getnewaddress', '', 'bech32', wallet='miner')
    core.call('generatetoaddress', 101, mining)
    deposits = {core.call('getnewaddress', '', 'bech32m', wallet='owner'): btc(INPUT_VALUE) for _ in range(INPUT_COUNT)}
    assert len(deposits) == INPUT_COUNT
    funding = core.call('sendmany', '', deposits, wallet='miner')
    core.call('generatetoaddress', 1, mining)
    coins = sorted(core.call('listunspent', 1, 9999999, list(deposits), wallet='owner'), key=lambda row: row['vout'])
    assert len(coins) == INPUT_COUNT
    assert all(c['txid'] == funding and c['spendable'] and sats(c['amount']) == INPUT_VALUE for c in coins)
    inputs = [{'txid': funding, 'vout': c['vout'], 'sequence': 0xfffffffd} for c in coins]
    payee = core.call('getnewaddress', '', 'bech32m', wallet='miner')
    change = core.call('getrawchangeaddress', 'bech32m', wallet='owner')
    backup = directory / 'before-release.dat'
    core.call('backupwallet', str(backup), wallet='owner')
    psbts, ids = {}, {}
    for name, fee in FEES.items():
        change_value = INPUT_COUNT * INPUT_VALUE - PAYMENT - fee
        outputs = [{payee: btc(PAYMENT)}, {change: btc(change_value)}]
        psbts[name] = core.call('createpsbt', inputs, outputs, 0, True)
        tx = core.call('decodepsbt', psbts[name])['tx']
        assert [(i['txid'], i['vout'], i['sequence']) for i in tx['vin']] == [(i['txid'], i['vout'], i['sequence']) for i in inputs]
        assert [(o['scriptPubKey']['address'], sats(o['value'])) for o in tx['vout']] == [(payee, PAYMENT), (change, change_value)]
        ids[name] = tx['txid']
    assert len(set(ids.values())) == len(FEES)
    baseline = observe(core, 'owner', inputs, ids)
    assert baseline['wallet_knows_release'] == dict.fromkeys(FEES, False)
    assert baseline['funding_sats_still_spendable'] == [INPUT_VALUE] * INPUT_COUNT
    assert baseline['mempool_txids'] == []

    signed, receipts = {}, {}
    for name, psbt in psbts.items():
        processed = core.call('walletprocesspsbt', psbt, wallet='owner')
        assert processed['complete']
        final = core.call('finalizepsbt', processed['psbt'])
        assert final['complete']
        signed[name] = final['hex']
        tx = core.call('decoderawtransaction', signed[name])
        assert tx['txid'] == ids[name]
        assert all(len(i['txinwitness']) == 1 and len(bytes.fromhex(i['txinwitness'][0])) in (64, 65) for i in tx['vin'])
        admission, = core.call('testmempoolaccept', [signed[name]])
        assert admission['allowed'] and sats(admission['fees']['base']) == FEES[name], admission
        receipts[name] = {'txid': tx['txid'], 'wtxid': tx['hash'], 'raw_bytes': len(bytes.fromhex(signed[name])), 'weight_wu': tx['weight'], 'fee_sat': sats(admission['fees']['base']), 'individually_admissible': True}
    signed_view = observe(core, 'owner', inputs, ids)
    assert signed_view == baseline, (signed_view, baseline)
    restores(core, 'owner', 'offline_restore', backup)
    offline = observe(core, 'offline_restore', inputs, ids)
    assert offline == baseline, (offline, baseline)

    assert core.call('sendrawtransaction', signed['original']) == ids['original']
    block, = core.call('generatetoaddress', 1, mining)
    stats = core.call('getblockstats', block, ['totalfee', 'txs'])
    assert stats == {'totalfee': FEES['original'], 'txs': 2}, stats
    restores(core, 'offline_restore', 'confirmed_restore', backup)
    confirmed = observe(core, 'confirmed_restore', inputs, ids)
    assert confirmed['tip'] == block and confirmed['mempool_txids'] == []
    assert confirmed['funding_sats_still_spendable'] == [None] * INPUT_COUNT
    assert confirmed['wallet_knows_release'] == {'original': True, 'replacement': False}
    recovered = wallet_tx(core, 'confirmed_restore', ids['original'])
    mined = core.call('getrawtransaction', ids['original'], True, block)
    assert recovered['confirmations'] == 1 and recovered['blockhash'] == block
    assert recovered['hex'] == mined['hex'] == signed['original']
    assert mined['hash'] == receipts['original']['wtxid'] and mined['weight'] == receipts['original']['weight_wu']
    assert sats(recovered['fee']) == -FEES['original']
    return {'schema': 'sitoshi/offline-sweep-release-rescan/1', 'core_version': core.call('getnetworkinfo')['version'], 'funding_txid': funding, 'payment_sat': PAYMENT, 'inputs': len(inputs), 'releases': receipts, 'before_signing': baseline, 'after_offline_signing': signed_view, 'restored_before_broadcast': offline, 'same_backup_restored_after_confirmation': confirmed, 'recovered_original_bytes_equal': True, 'mined_fee_sat': stats['totalfee'], 'scope': 'Bitcoin Core descriptor wallet with Taproot key-path spends. Both signed alternatives were returned to the caller. Only the original was broadcast. The observations cover the wallet RPC, mempool and confirmed UTXOs. Device display policy, a separate signer journal and 0102 consensus validation are outside this test.'}


def run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('Set BITCOIND to the Core regtest binary')
    with tempfile.TemporaryDirectory(prefix='sitoshi-offline-release-') as temp:
        directory = Path(temp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1', '-listen=0', '-discover=0', '-dnsseed=0', '-fallbackfee=0.0002', '-printtoconsole=0']
        with subprocess.Popen(args) as node:
            try:
                deadline = time.monotonic() + 45
                while time.monotonic() < deadline:
                    if node.poll() is not None:
                        raise RuntimeError(f'bitcoind exited during startup with {node.returncode}')
                    try:
                        if core.call('getblockchaininfo')['chain'] == 'regtest':
                            break
                    except (FileNotFoundError, ConnectionError, URLError):
                        pass
                    except RpcError as exc:
                        if exc.code != -28:
                            raise
                    time.sleep(0.1)
                else:
                    raise RuntimeError('isolated regtest RPC did not become ready')
                return trial(core, directory)
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


def main():
    result = run()
    result['verify_cmd'] = 'python3 implementation/regtest/sweep_offline_release_rescan.py'
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, prefix='.offline-release-', delete=False) as stream:
        tmp = Path(stream.name)
        try:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(), 'releases': result['releases'], 'offline_restore': result['restored_before_broadcast']['wallet_knows_release'], 'confirmed_restore': result['same_backup_restored_after_confirmation']['wallet_knows_release'], 'exact_mined_bytes_recovered': result['recovered_original_bytes_equal']}, sort_keys=True))


if __name__ == '__main__':
    main()
