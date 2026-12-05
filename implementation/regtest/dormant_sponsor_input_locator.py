"""Measure spent-input discovery for a sponsored dormant-wallet commitment."""
import hashlib
import json
import os
import platform
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


OUTPUT = Path('benchmarks/dormant_sponsor_input_locator.json')
VERIFY = 'python3 implementation/regtest/dormant_sponsor_input_locator.py'
SAT = Decimal(100_000_000)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def amount(sats):
    return format(Decimal(sats) / SAT, '.8f')


def satoshis(value):
    scaled = Decimal(value) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi in Core output')
    return int(scaled)


def argument(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


class Node:
    def __init__(self, directory):
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        flags = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.cli = [shutil.which('bitcoin-cli') or 'bitcoin-cli', *flags, '-rpcclienttimeout=60']
        self.process = subprocess.Popen([
            shutil.which('bitcoind') or 'bitcoind', *flags, '-server=1', '-listen=0',
            '-connect=0', '-dnsseed=0', '-blockfilterindex=basic', '-txindex=0',
            '-fallbackfee=0.00002000', '-printtoconsole=0'],
            stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=None):
        selector = [] if wallet is None else [f'-rpcwallet={wallet}']
        proc = subprocess.run([*self.cli, *selector, method, *map(argument, args)],
                              capture_output=True, text=True, timeout=75)
        if proc.returncode:
            raise RuntimeError(f'{method}: {proc.stderr.strip()}')
        value = proc.stdout.strip()
        if not value:
            return None
        if value.startswith(('{', '[')):
            return json.loads(value, parse_float=Decimal)
        return value

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'regtest node exited during startup')
            try:
                return self.rpc('getblockchaininfo')
            except RuntimeError:
                time.sleep(0.2)
        raise RuntimeError('regtest RPC startup timed out')

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
            finally:
                try:
                    self.process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


def fund(rpc, address, sats):
    txid = rpc('sendtoaddress', address, amount(sats), wallet='miner')
    funding = rpc('decoderawtransaction', rpc('gettransaction', txid, wallet='miner')['hex'])
    hits = [v for v in funding['vout'] if v['scriptPubKey'].get('address') == address]
    check(len(hits) == 1 and satoshis(hits[0]['value']) == sats, 'unexpected funding output')
    vout = hits[0]
    return {'outpoint': {'txid': txid, 'vout': vout['n']}, 'sats': sats,
            'script': vout['scriptPubKey']['hex']}


def sign(rpc, wallet, coin, outputs):
    raw = rpc('createrawtransaction', [coin['outpoint']], outputs)
    signed = rpc('signrawtransactionwithwallet', raw, wallet=wallet)
    check(signed['complete'], 'wallet did not finish signing')
    admission, = rpc('testmempoolaccept', [signed['hex']])
    check(admission['allowed'], f'transaction admission failed: {admission}')
    return signed['hex']


def mine_commit(rpc, mine_to, coin, digest, change=None):
    outputs = [{'data': digest}]
    if change is not None:
        outputs.append({change: amount(10_000)})
    raw = sign(rpc, 'sponsor', coin, outputs)
    tx = rpc('decoderawtransaction', raw)
    check(len(tx['vin']) == 1 and all(tx['vin'][0][k] == v for k, v in coin['outpoint'].items()),
          'sponsor spent a different input')
    txid = rpc('sendrawtransaction', raw)
    block, = rpc('generatetoaddress', 1, mine_to)
    mined = rpc('getrawtransaction', txid, True, block)
    check(mined['hex'] == raw, 'mined bytes differ from signed bytes')
    scripts = [out['scriptPubKey']['hex'] for out in mined['vout']]
    check(scripts.count('6a20' + digest) == 1, 'mined commitment output mismatch')
    check(len(scripts) == (1 if change is None else 2), 'incorrect change layout')
    fee = coin['sats'] - sum(satoshis(out['value']) for out in mined['vout'])
    check(fee == 1200, 'pair lost its common fee')
    return {'txid': txid, 'block': block, 'digest': digest, 'fee_sat': fee,
            'transaction_bytes': len(bytes.fromhex(raw)), 'weight_wu': mined['weight'],
            'vsize': mined['vsize'], 'output_count': len(scripts)}


def inspect_blocks(rpc, block_hashes, digest):
    total_bytes = 0
    matches = []
    for block_hash in block_hashes:
        block = rpc('getblock', block_hash, 2)
        total_bytes += block['size']
        for tx in block['tx']:
            if any(v['scriptPubKey']['hex'] == '6a20' + digest for v in tx['vout']):
                matches.append({'block': block_hash, 'txid': tx['txid']})
    return {'block_count': len(block_hashes), 'serialized_block_bytes': total_bytes,
            'matches': matches}


def discover(rpc, script, digest, first, last):
    scan = rpc('scanblocks', 'start', [f'raw({script})'], first, last, 'basic')
    check(scan['completed'] and scan['from_height'] == first and scan['to_height'] == last,
          'filter scan did not cover the requested interval')
    candidates = scan['relevant_blocks']
    check(len(candidates) == len(set(candidates)), 'duplicate candidate block')
    result = inspect_blocks(rpc, candidates, digest)
    result.update({'candidate_blocks': candidates, 'locator_script': script,
                   'locator_bytes': len(bytes.fromhex(script))})
    return result


def run(node):
    rpc = node.rpc
    check(node.ready()['chain'] == 'regtest', 'expected isolated regtest')
    for wallet in ('miner', 'owner', 'sponsor'):
        rpc('createwallet', wallet)

    def address(wallet, kind):
        return rpc('getnewaddress', '', kind, wallet=wallet)

    mine_to = address('miner', 'bech32')
    rpc('generatetoaddress', 110, mine_to)
    first = int(rpc('getblockcount')) + 1
    owner = fund(rpc, address('owner', 'bech32'), 1_000_000)
    reused = address('sponsor', 'bech32m')
    exact = fund(rpc, reused, 1200)
    decoy_coin = fund(rpc, reused, 1200)
    larger = fund(rpc, address('sponsor', 'bech32m'), 11_200)
    funding_block, = rpc('generatetoaddress', 1, mine_to)
    transfer = sign(rpc, 'owner', owner, [{address('owner', 'bech32'): amount(995_000)}])

    def opening(nonce):
        return hashlib.sha256(b'Sitoshi/input-locator/fixture/v1' + nonce + bytes.fromhex(transfer)).hexdigest()

    nonces = [os.urandom(32) for _ in range(3)]
    digests = [opening(nonce) for nonce in nonces]
    check(len(set(digests)) == 3, 'fixture digests must differ')
    change = address('sponsor', 'bech32m')
    change_script = rpc('getaddressinfo', change, wallet='sponsor')['scriptPubKey']
    decoy = mine_commit(rpc, mine_to, decoy_coin, digests[0])
    exact_tx = mine_commit(rpc, mine_to, exact, digests[1])
    change_tx = mine_commit(rpc, mine_to, larger, digests[2], change)
    rpc('generatetoaddress', 5, mine_to)
    last = int(rpc('getblockcount'))
    deadline = time.monotonic() + 45
    while True:
        index = rpc('getindexinfo').get('basic block filter index', {})
        if index.get('synced') and index.get('best_block_height', -1) >= last:
            break
        check(time.monotonic() < deadline, 'basic filter index did not reach search tip')
        time.sleep(0.2)

    chain = [rpc('getblockhash', height) for height in range(first, last + 1)]
    cases = {'exact_input': (exact['script'], exact_tx),
             'with_change_input': (larger['script'], change_tx),
             'with_change_output': (change_script, change_tx)}
    full = {tx['txid']: inspect_blocks(rpc, chain, tx['digest']) for tx in (exact_tx, change_tx)}
    searches = {}
    for name, (script, tx) in cases.items():
        result = discover(rpc, script, tx['digest'], first, last)
        expected = [{'block': tx['block'], 'txid': tx['txid']}]
        check(result['matches'] == full[tx['txid']]['matches'] == expected, f'{name}: discovery mismatch')
        searches[name] = result
    candidates = searches['exact_input']['candidate_blocks']
    check(funding_block in candidates and decoy['block'] in candidates,
          'same-script funding or decoy spend missing from filter candidates')
    for coin in (exact, decoy_coin, larger):
        outpoint = coin['outpoint']
        check(rpc('gettxout', outpoint['txid'], outpoint['vout']) is None, 'sponsor prevout remains unspent')
    check(rpc('gettxout', owner['outpoint']['txid'], owner['outpoint']['vout']) is not None,
          'owner coin spent by fixture')
    check(rpc('testmempoolaccept', [transfer])[0]['allowed'], 'owner transfer lost admission')
    return {'schema': 'sitoshi/dormant-sponsor-input-locator/1', 'result': 'PASS',
            'core': rpc('getnetworkinfo')['subversion'], 'machine': platform.machine(),
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'verify_cmd': VERIFY, 'search_interval': [first, last], 'funding_block': funding_block,
            'transactions': {'exact_funding': exact_tx, 'with_change': change_tx, 'decoy': decoy},
            'searches': searches, 'full_scan_by_txid': full,
            'owner_transfer_still_eligible': True,
            'scope': 'Full-history Core regtest with a synchronized basic filter index. Discovery receives only the script, expected digest and height interval. The sponsor must communicate a script from an input actually spent by the mined commitment. Script bytes exclude backup framing. Candidate bytes count serialized blocks, excluding the filter index and RPC transport. The repeated script deliberately creates extra candidates. Fees are fixed fixture inputs. This measures discovery only. Recovery authority, pruned block availability and sponsor input replacement remain separate questions.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-input-locator-') as directory:
        node = Node(directory)
        try:
            result = run(node)
        finally:
            node.close()
    payload = json.dumps(result, indent=2, sort_keys=True) + '\n'
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as out:
        temporary = Path(out.name)
        out.write(payload)
    try:
        os.replace(temporary, OUTPUT)
    finally:
        temporary.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()
