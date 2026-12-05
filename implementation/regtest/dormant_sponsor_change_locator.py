"""Measure compact-filter discovery of a sponsored dormant-wallet commitment."""

import argparse
import base64
import hashlib
import json
import os
import platform
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen


VERIFY = 'python3 implementation/regtest/dormant_sponsor_change_locator.py --output benchmarks/dormant_sponsor_change_locator.json'
SAT = 100_000_000
RATE = 2
MARKER = 1000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def amount(sats):
    return format(Decimal(sats) / SAT, '.8f')


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def call(self, method, *args, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        url = self.url if wallet is None else self.url + '/wallet/' + quote(wallet, safe='')
        data = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': args}).encode()
        req = Request(url, data, {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            with urlopen(req, timeout=90) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(method + ' ' + exc.read().decode(errors='replace')) from exc
        if result['error']:
            raise RuntimeError(method + ' ' + str(result['error']))
        return result['result']

    def address(self, wallet, kind='bech32m'):
        addr = self.call('getnewaddress', '', kind, wallet=wallet)
        script = self.call('getaddressinfo', addr, wallet=wallet)['scriptPubKey']
        return addr, script

    def signed(self, wallet, coin, outputs):
        prev = {'txid': coin['txid'], 'vout': coin['n']}
        raw = self.call('createrawtransaction', [prev], outputs)
        signed = self.call('signrawtransactionwithwallet', raw, wallet=wallet)
        check(signed['complete'], 'wallet could not sign selected input')
        return signed['hex'], self.call('decoderawtransaction', signed['hex'])


def mine_coin(core, address, script):
    block_hash = core.call('generatetoaddress', 1, address)[0]
    tx = core.call('getblock', block_hash, 2)['tx'][0]
    outs = [o for o in tx['vout'] if o['scriptPubKey']['hex'] == script]
    check(len(outs) == 1, 'coinbase fixture missing funded script')
    o = outs[0]
    return {'txid': tx['txid'], 'n': o['n'], 'sats': int(o['value'] * SAT)}


def mine_payment(core, coin, change, miner, *, digest=None, marker=None):
    # Fixed key-path input and fixed output scripts keep vsize stable on repricing.
    def sign(fee):
        change_sat = coin['sats'] - fee - (MARKER if marker else 0)
        outputs = [{change: amount(change_sat)}]
        if digest is not None:
            outputs.append({'data': digest})
        if marker:
            outputs.append({marker: amount(MARKER)})
        return core.signed('sponsor', coin, outputs)

    _, provisional = sign(1000)
    fee = RATE * provisional['vsize']
    raw, tx = sign(fee)
    check(tx['vsize'] * RATE == fee, 'signature framing changed on repricing')
    txid = core.call('sendrawtransaction', raw)
    entry = core.call('getmempoolentry', txid)
    check(entry['fees']['base'] * SAT == fee, 'Core measured a different fee')
    block_hash = core.call('generatetoaddress', 1, miner)[0]
    check(txid in core.call('getblock', block_hash, 1)['tx'], 'payment missing from mined block')
    return {'block': block_hash, 'txid': txid, 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'transaction_bytes': len(bytes.fromhex(raw)), 'fee_sat': fee, 'outputs': len(tx['vout'])}


def wait_for_index(core, height):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        indexes = core.call('getindexinfo')
        if any('block filter' in name and row['synced'] and row['best_block_height'] >= height for name, row in indexes.items()):
            return
        time.sleep(0.1)
    raise RuntimeError('basic block filter index failed to reach fixture tip')


def inspect_blocks(core, hashes, locator, data_script):
    matches = []
    total_bytes = 0
    for block_hash in hashes:
        block = core.call('getblock', block_hash, 2)
        total_bytes += block['size']
        for tx in block['tx']:
            scripts = {o['scriptPubKey']['hex'] for o in tx['vout']}
            if locator in scripts and data_script in scripts:
                matches.append({'txid': tx['txid'], 'block': block_hash})
    return matches, total_bytes


def scan(core, locator, data_script, start, end, full_hashes, expected):
    descriptor = core.call('getdescriptorinfo', 'raw(' + locator + ')')['descriptor']
    scan_result = core.call('scanblocks', 'start', [descriptor], start, end, 'basic', {'filter_false_positives': False})
    check(scan_result['completed'] and scan_result['from_height'] == start and scan_result['to_height'] == end, 'incomplete compact-filter scan')
    candidates = scan_result['relevant_blocks']
    check(len(set(candidates)) == len(candidates) and set(candidates) <= set(full_hashes), 'invalid candidate list')
    actual, candidate_bytes = inspect_blocks(core, candidates, locator, data_script)
    baseline, full_bytes = inspect_blocks(core, full_hashes, locator, data_script)
    target = [{'block': expected['block'], 'txid': expected['txid']}]
    check(actual == baseline == target, 'discovery differs from independently enumerated blocks or mined fixture')
    return {'locator_script_bytes': len(bytes.fromhex(locator)), 'locator_script_hex': locator, 'candidate_blocks': candidates, 'candidate_block_count': len(candidates), 'candidate_serialized_block_bytes': candidate_bytes, 'full_scan_block_count': len(full_hashes), 'full_scan_serialized_block_bytes': full_bytes, 'exact_matches': actual}


def benchmark(core):
    for name in ('owner', 'sponsor'):
        core.call('createwallet', name)
    owner = core.address('owner', 'bech32')
    sponsor = core.address('sponsor')
    miner, _ = core.address('sponsor')
    dormant = mine_coin(core, *owner)
    coins = [mine_coin(core, *sponsor) for _ in range(3)]
    check(len({c['sats'] for c in coins}) == 1, 'unequal starting sponsor amounts')
    core.call('generatetoaddress', 101, miner)
    destination, _ = core.address('owner', 'bech32')
    transfer, _ = core.signed('owner', dormant, [{destination: amount(dormant['sats'] - 1000)}])
    nonce = secrets.token_bytes(32)
    digest = hashlib.sha256(b'Sitoshi/change-locator/1\x00' + nonce + bytes.fromhex(transfer)).hexdigest()
    wrong = hashlib.sha256(b'decoy' + bytes.fromhex(digest)).hexdigest()
    check(wrong != digest, 'decoy digest collision')
    data_script = '6a20' + digest
    locator_address, locator = core.address('sponsor')
    marked_change, marked_change_script = core.address('sponsor')
    marker_address, marker_script = core.address('owner', 'bech32')
    check(len({locator, marked_change_script, marker_script}) == 3, 'fixture scripts overlap')
    start = core.call('getblockcount') + 1
    core.call('generatetoaddress', 8, miner)
    decoy = mine_payment(core, coins[0], locator_address, miner, digest=wrong)
    plain = mine_payment(core, coins[1], locator_address, miner, digest=digest)
    marked = mine_payment(core, coins[2], marked_change, miner, digest=digest, marker=marker_address)
    parent = core.call('getrawtransaction', plain['txid'], 1, plain['block'])
    change_outputs = [o for o in parent['vout'] if o['scriptPubKey']['hex'] == locator]
    check(len(change_outputs) == 1, 'expected one sponsor change output')
    o = change_outputs[0]
    change_coin = {'txid': plain['txid'], 'n': o['n'], 'sats': int(o['value'] * SAT)}
    fresh, _ = core.address('sponsor')
    spend = mine_payment(core, change_coin, fresh, miner)
    core.call('generatetoaddress', 8, miner)
    end = core.call('getblockcount')
    wait_for_index(core, end)
    full_hashes = [core.call('getblockhash', h) for h in range(start, end + 1)]
    by_change = scan(core, locator, data_script, start, end, full_hashes, plain)
    by_marker = scan(core, marker_script, data_script, start, end, full_hashes, marked)
    check({decoy['block'], spend['block']} <= set(by_change['candidate_blocks']), 'missing wrong-digest or spent-prevout filter match')
    check(core.call('gettxout', plain['txid'], o['n']) is None, 'sponsor change still unspent')
    check(core.call('gettxout', dormant['txid'], dormant['n']) is not None, 'dormant coin was spent')
    check(core.call('testmempoolaccept', [[transfer][0]])[0]['allowed'], 'original owner transfer no longer eligible')
    output_delta = {field: marked[field] - plain[field] for field in ('weight_wu', 'vsize', 'transaction_bytes', 'fee_sat', 'outputs')}
    check(output_delta['outputs'] == 1 and output_delta['fee_sat'] == RATE * output_delta['vsize'], 'unpaired marker cost')
    return {'schema': 'sitoshi/dormant-sponsor-change-locator/1', 'result': 'PASS', 'core': core.call('getnetworkinfo')['subversion'], 'chain': core.call('getblockchaininfo')['chain'], 'machine': platform.machine(), 'height_range_inclusive': [start, end], 'commitment_digest': digest, 'comparison_feerate_sat_vb': RATE, 'owner_marker_value_sat': MARKER, 'plain': plain, 'marked': marked, 'marked_minus_plain': output_delta, 'sponsor_change_search': by_change, 'owner_marker_search': by_marker, 'wrong_digest_control': decoy, 'spend_only_control': spend, 'dormant_coin_unspent': True, 'owner_transfer_mempool_eligible': True, 'scope': 'Full-history Core regtest with a synchronized basic filter index and a supplied search interval. The lookup receives a script and the expected digest. The sponsor must communicate its change script and use it in the mined payment. Candidate block bytes count serialized block sizes, excluding filters, indexes and RPC framing. Candidate frequency is specific to this fixture, which deliberately reuses the locator for a decoy. Discovery establishes where matching outputs appeared. The owner still needs the original opening material. This checks neither migration priority nor authorization.', 'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind missing from PATH; set BITCOIND to the installed executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-change-locator-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(datadir, port)
        args = [binary, '-regtest', '-datadir=' + tmp, '-server=1', '-daemon=0', '-listen=0', '-networkactive=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-blockfilterindex=basic', '-printtoconsole=0']
        with subprocess.Popen(args, stdout=subprocess.DEVNULL) as proc:
            try:
                deadline = time.monotonic() + 45
                while time.monotonic() < deadline:
                    if proc.poll() is not None:
                        raise RuntimeError(f'isolated bitcoind exited with {proc.returncode}')
                    try:
                        if core.call('getblockchaininfo')['chain'] == 'regtest':
                            break
                    except (FileNotFoundError, URLError, RuntimeError):
                        pass
                    time.sleep(0.1)
                else:
                    raise RuntimeError('isolated regtest RPC did not start')
                return benchmark(core)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            out.write(report)
        os.replace(out.name, args.output)
    print(report, end='')
