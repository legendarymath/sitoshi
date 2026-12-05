"""Test fee sponsorship of a pre-signed, relatively locked recovery payment on stock Core."""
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
from contextlib import contextmanager
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path


PRINCIPAL = 50_000_000
BASE_FEE = 1_000
SPONSOR = 20_000
DELAY = 3
MODES = {'ALL': 0x01, 'ALL|ANYONECANPAY': 0x81}
ACP = 'ALL|ANYONECANPAY'
ROOT = Path(__file__).resolve().parents[2]


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def btc(sats):
    return f'{Decimal(sats) / 100_000_000:.8f}'


def sats(amount):
    value = Decimal(str(amount)) * 100_000_000
    require(value == value.to_integral_value(), f'Fractional satoshi: {amount}')
    return int(value)


@contextmanager
def regtest():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        candidates = [p for root in ('/opt', '/workspace', '/workspace/sitoshi', '/usr/local') for p in Path(root).glob('bitcoin*/bin/bitcoind')]
        if len(candidates) != 1:
            raise RuntimeError('Set BITCOIND to the intended RunPod bitcoind binary')
        binary = str(candidates[0])
    with tempfile.TemporaryDirectory(prefix='sitoshi-recovery-rbf-') as name:
        datadir = Path(name)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = datadir / 'regtest' / '.cookie'
        args = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-server=1', '-listen=0', '-networkactive=0', '-acceptnonstdtxn=0', '-fallbackfee=0.00002000', '-printtoconsole=0']
        proc = subprocess.Popen(args)

        def rpc(method, *params, wallet=None, named=None):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'recovery', 'method': method, 'params': params if named is None else named})
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
            try:
                conn.request('POST', '/' if wallet is None else '/wallet/' + wallet, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                response = conn.getresponse()
                raw = response.read()
                try:
                    reply = json.loads(raw)
                except ValueError as exc:
                    raise RuntimeError(f'{method}: HTTP {response.status}: {raw[:200]!r}') from exc
                if reply.get('error'):
                    raise RuntimeError(f'{method}: {reply["error"]}')
                return reply['result']
            finally:
                conn.close()

        try:
            deadline = time.monotonic() + 90
            while True:
                if proc.poll() is not None:
                    log = datadir / 'regtest' / 'debug.log'
                    raise RuntimeError(log.read_text(errors='replace')[-2000:] if log.exists() else f'bitcoind exit {proc.returncode}')
                try:
                    chain = rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError) as exc:
                    if time.monotonic() >= deadline:
                        raise RuntimeError('Core startup timed out') from exc
                    time.sleep(0.15)
            require(chain['chain'] == 'regtest', 'Unexpected chain')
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


def with_witnesses(unsigned, stacks):
    # The two-input template comes directly from createrawtransaction. Both
    # P2WPKH witness stacks contain a DER signature and a compressed key.
    tx = bytes.fromhex(unsigned)
    require(tx[4] == len(stacks) == 2, 'Expected a stripped two-input template')
    wire = bytearray()
    for stack in stacks:
        require(len(stack) == 2, 'Expected a P2WPKH witness')
        wire.append(len(stack))
        for item in stack:
            data = bytes.fromhex(item)
            require(0 < len(data) < 253, 'Expected single-byte CompactSize')
            wire.append(len(data))
            wire.extend(data)
    return (tx[:4] + b'\x00\x01' + tx[4:-4] + wire + tx[-4:]).hex()


def admission(rpc, raw):
    result, = rpc('testmempoolaccept', [raw])
    return {'allowed': result['allowed'], 'reason': result.get('reject-reason', ''), 'details': result.get('reject-details', '')}


def require_script_failure(result):
    require(not result['allowed'] and 'script' in (result['reason'] + result['details']).lower(), f'Expected script failure: {result}')


def run(rpc):
    for wallet in ('miner', 'cold', 'sponsor'):
        rpc('createwallet', wallet)
    miner = rpc('getnewaddress', '', 'bech32', wallet='miner')
    recipient = rpc('getnewaddress', '', 'bech32', wallet='miner')
    cold = rpc('getnewaddress', '', 'bech32', wallet='cold')
    sponsor = rpc('getnewaddress', '', 'bech32', wallet='sponsor')
    rpc('generatetoaddress', 101, miner)
    parent = rpc('sendmany', wallet='miner', named={'dummy': '', 'amounts': {cold: btc(PRINCIPAL), sponsor: btc(SPONSOR)}, 'fee_rate': 2})
    parent_block, = rpc('generatetoaddress', 1, miner)
    funding = rpc('getrawtransaction', parent, True, parent_block)
    height = rpc('getblockheader', parent_block)['height']

    def outpoint(address, amount, sequence):
        out, = [o for o in funding['vout'] if o['scriptPubKey'].get('address') == address]
        require(sats(out['value']) == amount and out['scriptPubKey']['type'] == 'witness_v0_keyhash', 'Unexpected funding output')
        return {'txid': parent, 'vout': out['n'], 'sequence': sequence}

    recovery_input = outpoint(cold, PRINCIPAL, DELAY)
    sponsor_input = outpoint(sponsor, SPONSOR, 0xfffffffd)
    payout = PRINCIPAL - BASE_FEE
    unsigned = rpc('createrawtransaction', [recovery_input], {recipient: btc(payout)})
    originals, witnesses = {}, {}
    for mode, flag in MODES.items():
        signed = rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet='cold')
        require(signed['complete'], f'Cold wallet failed to sign {mode}')
        originals[mode] = signed['hex']
        decoded = rpc('decoderawtransaction', signed['hex'])
        require(decoded['version'] == 2 and decoded['vin'][0]['sequence'] == DELAY, 'Wrong relative lock')
        witnesses[mode] = decoded['vin'][0]['txinwitness']
        require(bytes.fromhex(witnesses[mode][0])[-1] == flag, f'Wrong sighash byte for {mode}')
    rpc('unloadwallet', 'cold')
    require('cold' not in rpc('listwallets'), 'Cold wallet is still loaded')

    def sponsored_pair(amount):
        bare = rpc('createrawtransaction', [recovery_input, sponsor_input], {recipient: btc(amount)})
        partial = rpc('signrawtransactionwithwallet', bare, [], 'ALL', wallet='sponsor')
        require(not partial['complete'], 'Sponsor unexpectedly signed for cold wallet')
        inputs = rpc('decoderawtransaction', partial['hex'])['vin']
        require(not inputs[0].get('txinwitness'), 'Unexpected cold witness from sponsor')
        hot = inputs[1]['txinwitness']
        return {mode: with_witnesses(bare, [saved, hot]) for mode, saved in witnesses.items()}

    candidates = sponsored_pair(payout)
    changed = sponsored_pair(payout - 1)[ACP]
    rpc('generatetoaddress', DELAY - 2, miner)
    early = admission(rpc, originals[ACP])
    require(not early['allowed'] and 'bip68' in early['reason'].lower(), f'Expected relative lock rejection: {early}')
    rpc('generatetoaddress', 1, miner)
    next_height = rpc('getblockcount') + 1
    require(next_height == height + DELAY, 'Wrong maturity height')
    base_controls = {mode: admission(rpc, raw) for mode, raw in originals.items()}
    require(all(r['allowed'] for r in base_controls.values()), f'Original signature controls failed: {base_controls}')
    all_added = admission(rpc, candidates['ALL'])
    payout_changed = admission(rpc, changed)
    require_script_failure(all_added)
    require_script_failure(payout_changed)
    good = admission(rpc, candidates[ACP])
    require(good['allowed'], f'Sponsored recovery failed: {good}')

    original_id = rpc('sendrawtransaction', originals[ACP])
    original_entry = rpc('getmempoolentry', original_id)
    require(set(rpc('getrawmempool')) == {original_id}, 'Original missing before replacement')
    replacement_id = rpc('sendrawtransaction', candidates[ACP])
    require(original_id != replacement_id and set(rpc('getrawmempool')) == {replacement_id}, 'Replacement did not evict original')
    replacement_entry = rpc('getmempoolentry', replacement_id)
    fees = [sats(e['fees']['base']) for e in (original_entry, replacement_entry)]
    require(fees == [BASE_FEE, BASE_FEE + SPONSOR], f'Unexpected mempool fees: {fees}')
    confirmed_hash, = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', confirmed_hash, 2)
    tx, = [t for t in block['tx'] if t['txid'] == replacement_id]
    require(block['height'] == next_height and all(t['txid'] != original_id for t in block['tx']), 'Unexpected confirmation')
    require(tx['vin'][0]['txinwitness'] == witnesses[ACP], 'Confirmed cold witness differs from backup')
    out, = tx['vout']
    require(out['scriptPubKey']['address'] == recipient and sats(out['value']) == payout, 'Confirmed payout mismatch')
    require('cold' not in rpc('listwallets'), 'Cold wallet reloaded')
    return {'core': rpc('getnetworkinfo')['subversion'], 'scope': 'Stock Core regtest, starting at a confirmed P2WPKH recovery output. The saved signature commits to the relative delay. Hourglass tagging, parent relay and activation are outside the fixture.', 'funding_feerate_sat_vB': 2, 'funding_txid': parent, 'funding_height': height, 'delay_blocks': DELAY, 'admission_one_block_early': early, 'originals_at_maturity': base_controls, 'sponsor_added_to_ALL': all_added, 'payout_reduced_one_sat_with_fresh_sponsor_signature': payout_changed, 'sponsor_added_to_ALL_ANYONECANPAY': good, 'original_txid': original_id, 'replacement_txid': replacement_id, 'original_vsize_vB': original_entry['vsize'], 'replacement_vsize_vB': replacement_entry['vsize'], 'original_fee_sat': fees[0], 'replacement_fee_sat': fees[1], 'fee_increase_sat': fees[1] - fees[0], 'confirmed_payout_sat': sats(out['value']), 'confirmed_block': confirmed_hash, 'confirmed_height': block['height'], 'saved_cold_signature_hex': witnesses[ACP][0], 'confirmed_cold_signature_hex': tx['vin'][0]['txinwitness'][0]}


def main():
    with regtest() as rpc:
        report = run(rpc)
    report['measured_at_utc'] = datetime.now(timezone.utc).isoformat()
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target = ROOT / 'benchmarks' / 'hourglass_offline_recovery_rbf.json'
    payload = json.dumps(report, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', dir=target.parent, encoding='utf-8', delete=False) as tmp:
        tmp.write(payload)
    os.replace(tmp.name, target)
    print(payload, end='')
    print('PASS benchmarks/hourglass_offline_recovery_rbf.json')


if __name__ == '__main__':
    main()
