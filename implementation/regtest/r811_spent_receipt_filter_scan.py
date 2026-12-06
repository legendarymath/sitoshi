"""Measure a Bitcoin Core basic-filter search for a spent horizon receipt.

Uses a fresh private regtest node. The receive scripts are wallet-owned P2TR
fixtures. This tests confirmed funding discovery and the depth calculation.
It does not exercise a proposed PQ script interpreter or a signer.
"""

import base64
import hashlib
import http.client
import json
import os
import platform
import shutil
import socket
import subprocess
import tempfile
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'r811_spent_receipt_filter_scan.json'
WINDOW = 1024
FINALITY = 100
RECEIPT_SAT = 1_000_000


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


class RPC:
    def __init__(self, port, datadir):
        self.port = port
        self.cookie = datadir / 'regtest' / '.cookie'

    def call(self, method, *params, wallet=None):
        token = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        path = '/' if wallet is None else '/wallet/' + wallet
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=120)
        try:
            body = json.dumps({'id': 1, 'method': method, 'params': list(params)})
            conn.request('POST', path, body, {'Authorization': 'Basic ' + token,
                                              'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if reply.get('error'):
            raise RuntimeError(f'{method} failed: {reply["error"]}')
        return reply['result']


def await_ready(rpc, proc):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        check(proc.poll() is None, 'private bitcoind exited during startup')
        try:
            info = rpc.call('getblockchaininfo')
        except (OSError, RuntimeError, http.client.HTTPException):
            time.sleep(0.1)
            continue
        check(info['chain'] == 'regtest', 'unexpected chain')
        return
    raise RuntimeError('private RPC startup timed out')


def await_filters(call, height):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        info = call('getindexinfo').get('basic block filter index', {})
        if info.get('synced') and info.get('best_block_height') == height:
            return
        time.sleep(0.1)
    raise RuntimeError('basic filter index did not reach the fixture tip')


def funding_records(call, block_hashes, addresses):
    records = []
    for block_hash in block_hashes:
        block = call('getblock', block_hash, 2)
        for tx in block['tx']:
            for output in tx['vout']:
                address = output['scriptPubKey'].get('address')
                if address in addresses:
                    # Core RPC encodes a BTC amount to at most eight decimals.
                    from decimal import Decimal
                    sat = int(Decimal(str(output['value'])) * 100_000_000)
                    records.append((block['height'], tx['txid'], output['n'], address, sat))
    return sorted(records)


def measure_payloads(call, hashes, preceding_hash):
    previous = bytes.fromhex(call('getblockfilter', preceding_hash)['header'])[::-1]
    rows = []
    for block_hash in hashes:
        raw = bytes.fromhex(call('getblock', block_hash, 0))
        check(sha256d(raw[:80])[::-1].hex() == block_hash, 'unexpected raw block')
        record = call('getblockfilter', block_hash)
        data = bytes.fromhex(record['filter'])
        previous = sha256d(sha256d(data) + previous)
        check(previous[::-1].hex() == record['header'], 'filter header chain mismatch')
        rows.append({'hash': block_hash, 'raw_block_B': len(raw), 'basic_filter_B': len(data)})
    return rows


def run(rpc):
    call = rpc.call
    for name in ('miner', 'restore'):
        call('createwallet', name)
    call('keypoolrefill', WINDOW + 2, wallet='restore')
    external = [d['desc'] for d in call('listdescriptors', wallet='restore')['descriptors']
                if d['active'] and not d['internal'] and d['desc'].startswith('tr(')]
    check(len(external) == 1, 'expected one active external Taproot descriptor')
    descriptor = external[0]
    scan_set = [{'desc': descriptor, 'range': [1, WINDOW]}]
    ordered = call('deriveaddresses', descriptor, [1, WINDOW])
    addresses = set(ordered)
    check(len(addresses) == WINDOW, 'incorrect search window')
    horizon = ordered[-1]
    check(call('getaddressinfo', horizon, wallet='restore')['ismine'], 'horizon key outside keypool')
    miner = call('getnewaddress', '', 'bech32m', wallet='miner')
    check(miner not in addresses, 'miner address overlaps the recovery window')

    def mine(count):
        return call('generatetoaddress', count, miner)

    preceding_hash = mine(105)[-1]
    first_height = call('getblockcount') + 1
    blocks = mine(8)
    fund_tx = call('sendtoaddress', horizon, '0.01000000', wallet='miner')
    fund_hash = mine(1)[0]
    blocks.append(fund_hash)
    fund_block = call('getblock', fund_hash, 2)
    fund_height = fund_block['height']
    tx = next(tx for tx in fund_block['tx'] if tx['txid'] == fund_tx)
    outs = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == horizon]
    check(len(outs) == 1, 'ambiguous receipt outpoint')
    vout = outs[0]['n']
    spend = call('createrawtransaction', [{'txid': fund_tx, 'vout': vout}], [{miner: '0.00999000'}])
    signed = call('signrawtransactionwithwallet', spend, wallet='restore')
    check(signed['complete'], 'receipt spend was not fully signed')
    spend_tx = call('sendrawtransaction', signed['hex'])
    spend_hash = mine(1)[0]
    blocks.append(spend_hash)
    check(spend_tx in call('getblock', spend_hash, 1)['tx'], 'receipt spend missing from next block')
    blocks.extend(mine(FINALITY - 2))
    tip = call('getblockcount')
    check(tip - fund_height + 1 == FINALITY, 'fixture has incorrect depth')
    check(call('gettxout', fund_tx, vout) is None, 'receipt is still unspent')
    await_filters(call, tip)

    expected = [(fund_height, fund_tx, vout, horizon, RECEIPT_SAT)]
    exhaustive = funding_records(call, blocks, addresses)
    check(exhaustive == expected, 'full block scan disagrees with mined fixture')
    scan = call('scanblocks', 'start', scan_set, first_height, tip, 'basic',
                {'filter_false_positives': False})
    check(scan['completed'] and scan['from_height'] == first_height and scan['to_height'] == tip,
          'Core returned a partial scan')
    candidate_list = scan['relevant_blocks']
    candidates = set(candidate_list)
    check(len(candidate_list) == len(candidates) and candidates.issubset(blocks),
          'candidate list contains duplicates or out-of-range blocks')
    check({fund_hash, spend_hash}.issubset(candidates), 'missing funding or spend-side filter hit')
    filtered = funding_records(call, candidate_list, addresses)
    check(filtered == exhaustive, 'candidate blocks recovered different funding records')
    utxo = call('scantxoutset', 'start', scan_set)
    check(utxo['success'] and utxo['height'] == tip and not utxo['unspents'],
          'UTXO-only control found a live receipt or scanned a different tip')

    eligibility = {}
    for view_tip in (tip - 1, tip):
        mature = [r for r in filtered if r[4] >= 330 and view_tip - r[0] + 1 >= FINALITY]
        eligibility[str(view_tip - fund_height + 1)] = bool(mature)
    check(eligibility == {'99': False, '100': True}, 'funding-depth boundary mismatch')
    check(tip - call('getblockheader', spend_hash)['height'] + 1 == 99,
          'spend-side control should still be one confirmation short')
    rows = measure_payloads(call, blocks, preceding_hash)
    for row in rows:
        row['candidate'] = row['hash'] in candidates
    full_B = sum(r['raw_block_B'] for r in rows)
    filter_B = sum(r['basic_filter_B'] for r in rows)
    selected_B = sum(r['raw_block_B'] for r in rows if r['candidate'])
    return {'status': 'PASS', 'core': call('getnetworkinfo')['subversion'],
            'architecture': platform.machine(), 'window_addresses': len(addresses),
            'first_height': first_height, 'last_height': tip, 'blocks_scanned': len(blocks),
            'funding': {'height': fund_height, 'txid': fund_tx, 'vout': vout, 'sat': RECEIPT_SAT},
            'funding_block': fund_hash, 'spend_only_block': spend_hash, 'candidate_blocks': len(candidates),
            'other_candidate_blocks': len(candidates - {fund_hash, spend_hash}),
            'exact_funding_records': len(filtered), 'unspent_matches': len(utxo['unspents']),
            'receipt_meets_depth_by_confirmations': eligibility, 'all_raw_blocks_B': full_B,
            'basic_filters_B': filter_B, 'candidate_raw_blocks_B': selected_B,
            'filters_plus_candidate_blocks_B': filter_B + selected_B,
            'payload_B_saved': full_B - filter_B - selected_B, 'blocks': rows,
            'scope': 'Stock P2TR scripts on a sparse private chain with a trusted local Core index. Byte totals count serialized filter bodies and raw blocks. They exclude RPC and P2P framing, filter-header synchronization and retries. The depth check covers this receipt in the original restore session. No public-network savings or PQ spend cost are inferred.'}


def main():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-receipt-filter-') as directory:
        datadir = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', f'-datadir={datadir}', '-server=1', '-listen=0',
                '-connect=0', '-discover=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
                f'-rpcport={port}', '-blockfilterindex=basic', '-fallbackfee=0.00002000',
                '-printtoconsole=0']
        proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        rpc = RPC(port, datadir)
        try:
            await_ready(rpc, proc)
            result = run(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as stream:
        tmp = stream.name
        try:
            json.dump(result, stream, indent=2)
            stream.write('\n')
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            os.unlink(tmp)
            raise
    try:
        os.replace(tmp, DATASET)
    finally:
        Path(tmp).unlink(missing_ok=True)
    print(json.dumps({k: v for k, v in result.items() if k != 'blocks'}, sort_keys=True))


if __name__ == '__main__':
    main()
