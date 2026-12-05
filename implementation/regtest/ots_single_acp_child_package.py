"""Measure the SIT-BIP-0413 recipient's 0x83 sponsorship path on stock Core 28."""
import base64
import hashlib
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
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

SAT = 100_000_000
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/ots_single_acp_child_package.json'


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sats(amount):
    exact = Decimal(str(amount)) * SAT
    check(exact == exact.to_integral_value(), 'fractional satoshi in receipt')
    return int(exact)


@contextmanager
def node(binary):
    with tempfile.TemporaryDirectory(prefix='sitoshi-083-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(directory, 'regtest', '.cookie')
        args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}',
                '-listen=0', '-networkactive=0', '-printtoconsole=0',
                '-fallbackfee=0.00010000', '-minrelaytxfee=0.00001000']
        proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)

        def rpc(method, *params, wallet=None):
            url = f'http://127.0.0.1:{port}/' + (f'wallet/{wallet}' if wallet else '')
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            body = json.dumps({'jsonrpc': '1.0', 'id': 'sitoshi', 'method': method, 'params': params}).encode()
            req = Request(url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=90) as reply:
                    data = json.load(reply, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method} HTTP {exc.code}: {exc.read().decode()}') from exc
            if data.get('error') is not None:
                raise RuntimeError(f'{method}: {data["error"]}')
            return data['result']

        try:
            last = None
            for _ in range(300):
                if proc.poll() is not None:
                    raise RuntimeError(f'bitcoind exited during startup with {proc.returncode}')
                try:
                    info = rpc('getnetworkinfo')
                    break
                except (FileNotFoundError, URLError, RuntimeError) as exc:
                    last = exc
                    time.sleep(0.1)
            else:
                raise RuntimeError(f'RPC startup timed out: {last}')
            check(280000 <= info['version'] < 290000, f'expected Core 28, got {info["subversion"]}')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def address(rpc, wallet):
    return rpc('getnewaddress', '', 'bech32m', wallet=wallet)


def outpoint(prev):
    return {'txid': prev['txid'], 'vout': prev['vout'], 'sequence': 0xfffffffd}


def prevout(tx, index):
    output = tx['vout'][index]
    return {'txid': tx['txid'], 'vout': index, 'scriptPubKey': output['scriptPubKey']['hex'],
            'amount': btc(sats(output['value']))}


def unsigned(rpc, prevs, outputs):
    raw = rpc('createrawtransaction', [outpoint(prev) for prev in prevs], outputs, 0, True)
    # Core 28's constructor chooses the version. Set version 3 before either wallet signs.
    return '03000000' + raw[8:]


def get_signature(tx, index, suffix=None):
    witness = tx['vin'][index]['txinwitness']
    check(len(witness) == 1, 'expected one Taproot key-path witness item')
    sig = bytes.fromhex(witness[0])
    if suffix is not None:
        check(len(sig) == 65 and sig[-1] == suffix, f'expected explicit sighash {suffix:#x}')
    else:
        check(len(sig) == 64, 'expected default Schnorr sponsor signature')
    return sig


def add_recipient_witness(raw, sig):
    # The constructor produced a stripped two-input transaction. Insert the marker,
    # flag and two witness stacks. The sponsor stack starts empty.
    data = bytes.fromhex(raw)
    check(data[:5] == bytes.fromhex('0300000002') and data[-4:] == bytes(4), 'unexpected child layout')
    stacks = bytes([1, len(sig)]) + sig + bytes([0])
    return (data[:4] + bytes([0, 1]) + data[4:-4] + stacks + data[-4:]).hex()


def prepare(rpc):
    for wallet in ('miner', 'owner', 'recipient', 'sponsor'):
        rpc('createwallet', wallet)
    miner = address(rpc, 'miner')
    rpc('generatetoaddress', 101, miner)
    source = address(rpc, 'owner')
    coins = [address(rpc, 'sponsor') for _ in range(2)]
    amounts = {source: btc(SAT), coins[0]: btc(1_000_000), coins[1]: btc(1_500_000)}
    funding_id = rpc('sendmany', '', amounts, wallet='miner')
    rpc('generatetoaddress', 1, miner)
    funding = rpc('decoderawtransaction', rpc('gettransaction', funding_id, wallet='miner')['hex'])
    funded = {v['scriptPubKey'].get('address'): prevout(funding, v['n']) for v in funding['vout']}

    recipient_coin = address(rpc, 'recipient')
    raw = unsigned(rpc, [funded[source]], [{recipient_coin: btc(SAT)}])
    fixed = rpc('signrawtransactionwithwallet', raw, [funded[source]], 'ALL', wallet='owner')
    check(fixed['complete'], 'incomplete parent')
    parent = rpc('decoderawtransaction', fixed['hex'])
    get_signature(parent, 0, 0x01)
    received = prevout(parent, 0)
    pay_to = address(rpc, 'recipient')
    payment = {pay_to: btc(SAT)}
    template = unsigned(rpc, [received], [payment])
    approved = rpc('signrawtransactionwithwallet', template, [received], 'SINGLE|ANYONECANPAY', wallet='recipient')
    check(approved['complete'], 'incomplete recipient signature')
    template_tx = rpc('decoderawtransaction', approved['hex'])
    sig = get_signature(template_tx, 0, 0x83)
    children = []
    for coin, fee in zip(coins, (2000, 8000), strict=True):
        sponsor = funded[coin]
        change = sats(sponsor['amount']) - fee
        outputs = [payment, {address(rpc, 'sponsor'): btc(change)}]
        prevs = [received, sponsor]
        partial = add_recipient_witness(unsigned(rpc, prevs, outputs), sig)
        signed = rpc('signrawtransactionwithwallet', partial, prevs, 'DEFAULT', wallet='sponsor')
        check(signed['complete'], f'incomplete sponsor signature: {signed.get("errors")}')
        child = rpc('decoderawtransaction', signed['hex'])
        check(get_signature(child, 0, 0x83) == sig, 'recipient witness changed')
        get_signature(child, 1)
        check(child['version'] == parent['version'] == 3, 'TRUC version mismatch')
        check(child['vin'][0]['txid'] == parent['txid'] and child['vin'][0]['vout'] == 0, 'recipient prevout changed')
        check(child['vout'][0] == template_tx['vout'][0] and len(child['vout']) == 2, 'recipient output changed')
        check(child['vin'][1]['txid'] == sponsor['txid'] and child['vin'][1]['vout'] == sponsor['vout'], 'wrong sponsor')
        actual = sum(sats(p['amount']) for p in prevs) - sum(sats(v['value']) for v in child['vout'])
        check(actual == fee and sats(child['vout'][1]['value']) == change, 'incorrect fee or change')
        children.append((fee, signed['hex'], child))
    check(children[0][2]['txid'] != children[1][2]['txid'], 'expected distinct children')
    return miner, fixed['hex'], parent, approved['hex'], sig, children


def admit_and_mine(rpc, miner, raw_parent, parent, fee, raw_child, child):
    check(rpc('getrawmempool') == [], 'branch must start with an empty mempool')
    alone = rpc('testmempoolaccept', [raw_parent])[0]
    check(alone.get('allowed') is False, f'unexpected standalone parent admission: {alone}')
    result = rpc('submitpackage', [raw_parent, raw_child])
    check(result.get('package_msg') == 'success', f'package rejected: {result}')
    check(set(rpc('getrawmempool')) == {parent['txid'], child['txid']}, 'package members missing')
    parent_fee = sats(rpc('getmempoolentry', parent['txid'])['fees']['base'])
    child_fee = sats(rpc('getmempoolentry', child['txid'])['fees']['base'])
    check(parent_fee == 0 and child_fee == fee, 'Core mempool fee mismatch')
    block_hash = rpc('generatetoaddress', 1, miner)[0]
    block = rpc('getblock', block_hash, 2)
    txs = block['tx']
    check([t['txid'] for t in txs[1:]] == [parent['txid'], child['txid']], 'mined package mismatch')
    check(txs[1]['hash'] == parent['hash'] and txs[2]['hash'] == child['hash'], 'mined witness ID mismatch')
    return {'fee_sat': child_fee, 'parent_fee_sat': parent_fee, 'child_txid': child['txid'],
            'child_wtxid': child['hash'], 'child_hex': raw_child, 'child_weight_wu': child['weight'],
            'child_vsize': child['vsize'], 'sponsor_change_sat': sats(child['vout'][1]['value']),
            'parent_standalone_reason': alone.get('reject-reason'), 'package_msg': result['package_msg'],
            'mined_block': block_hash, 'mined_height': block['height']}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind executable required')
    with node(binary) as first, node(binary) as second:
        miner, raw_parent, parent, template, sig, children = prepare(first)
        for height in range(1, first('getblockcount') + 1):
            block_hex = first('getblock', first('getblockhash', height), 0)
            check(second('submitblock', block_hex) is None, f'funding chain replay failed at {height}')
        tip = first('getbestblockhash')
        check(second('getbestblockhash') == tip, 'different starting tips')
        rows = [admit_and_mine(rpc, miner, raw_parent, parent, *child)
                for rpc, child in zip((first, second), children, strict=True)]
        report = {'status': 'PASS', 'core': first('getnetworkinfo')['subversion'], 'common_tip': tip,
                  'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'recipient_sighash': '0x83', 'recipient_signature_hex': sig.hex(),
                  'signed_recipient_template_hex': template, 'parent_hex': raw_parent,
                  'parent_txid': parent['txid'], 'parent_weight_wu': parent['weight'],
                  'parent_vsize': parent['vsize'], 'branches': rows,
                  'scope': 'Stock Core 28 Taproot key-path signatures on isolated regtest branches. The fixed parent represents the OTS wallet transaction shape. PQ script validation and R7 wallet ownership rules require separate evidence.'}
    encoded = json.dumps(report, sort_keys=True, indent=2) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as staged:
        staged.write(encoded)
    os.replace(staged.name, DATASET)
    check(json.loads(DATASET.read_text()) == report, 'benchmark dataset readback failed')
    print(json.dumps({'status': 'PASS', 'core': report['core'], 'dataset': 'benchmarks/' + DATASET.name,
                      'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'sighash': '0x83',
                      'recipient_signature_bytes': len(sig), 'parent_weight_wu': parent['weight'],
                      'branches': [{k: r[k] for k in ('fee_sat', 'child_weight_wu', 'mined_block')} for r in rows]}))


if __name__ == '__main__':
    main()
