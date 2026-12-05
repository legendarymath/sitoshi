"""Compare raw-descriptor deposit discovery for Taproot and the P2MR carrier."""
import json
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'p2mr_descriptor_branch_discovery.json'
VERIFY = 'python3 implementation/regtest/p2mr_descriptor_branch_discovery.py'
SATOSHIS = 100_000_000


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def unsigned_payment(coin, script, amount_sat):
    # One input, one 34-byte output, final sequence, zero locktime.
    check(len(script) == 34, 'unexpected witness program length')
    prevout = bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', coin['vout'])
    txin = prevout + b'\x00' + b'\xff' * 4
    txout = struct.pack('<Q', amount_sat) + bytes([len(script)]) + script
    return (struct.pack('<I', 2) + b'\x01' + txin + b'\x01' + txout + bytes(4)).hex()


def wait_index(rpc, height, block):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        entries = rpc('getindexinfo').values()
        if any(item['synced'] and item['best_block_height'] == height for item in entries):
            # Heights alone cannot distinguish equal-height branches.
            try:
                return rpc('getblockfilter', block, 'basic')
            except subprocess.CalledProcessError:
                pass
        time.sleep(0.05)
    raise RuntimeError(f'basic filter unavailable for active block {block}')


def observe(rpc, height, block, active, scripts, txids, amount_sat):
    check(rpc('getblockhash', height) == block, 'unexpected active block')
    compact = wait_index(rpc, height, block)
    descriptors = {name: f'raw({script.hex()})' for name, script in scripts.items()}
    queries = {name: [desc] for name, desc in descriptors.items()}
    queries['both'] = list(descriptors.values())
    rows = {}
    for name, query in queries.items():
        expected_blocks = [block] if name in (active, 'both') else []
        candidates = rpc('scanblocks', 'start', query, height, height, 'basic')
        exact = rpc('scanblocks', 'start', query, height, height, 'basic', {'filter_false_positives': True})
        for scan in (candidates, exact):
            check(scan['completed'] and scan['from_height'] == height and scan['to_height'] == height, 'incomplete scan')
        check(set(expected_blocks) <= set(candidates['relevant_blocks']), 'compact filter missed a deposit')
        check(exact['relevant_blocks'] == expected_blocks, f'{name}: wrong exact block match')
        utxos = rpc('scantxoutset', 'start', query)
        check(utxos['success'] and utxos['bestblock'] == block, 'UTXO snapshot tip mismatch')
        found = sorted((u['txid'], u['vout'], u['scriptPubKey'], int(u['amount'] * SATOSHIS)) for u in utxos['unspents'])
        expected = [(txids[active], 0, scripts[active].hex(), amount_sat)] if expected_blocks else []
        check(found == expected, f'{name}: wrong UTXO identity or amount')
        rows[name] = {'filter_candidate_blocks': candidates['relevant_blocks'], 'exact_blocks': exact['relevant_blocks'], 'utxos': [{'txid': t, 'vout': n, 'script_hex': s, 'amount_sat': a} for t, n, s, a in found]}
    return {'active_payment': active, 'height': height, 'block_hash': block, 'basic_filter_bytes': len(bytes.fromhex(compact['filter'])), 'filter_header': compact['header'], 'queries': rows}


def experiment(rpc):
    version = rpc('getnetworkinfo')
    check(version['version'] // 10000 == 28, 'requires Bitcoin Core 28')
    rpc('createwallet', 'discovery')
    miner = rpc('getnewaddress', '', 'bech32', wallet=True)
    taproot = rpc('getnewaddress', '', 'bech32m', wallet=True)
    v1_script = bytes.fromhex(rpc('getaddressinfo', taproot, wallet=True)['scriptPubKey'])
    check(v1_script[:2] == b'\x51\x20' and len(v1_script) == 34, 'expected a Taproot receive address')
    scripts = {'taproot': v1_script, 'p2mr': b'\x52' + v1_script[1:]}
    rpc('generatetoaddress', 101, miner)
    parent = rpc('getbestblockhash')
    height = rpc('getblockcount') + 1
    coin = rpc('listunspent', 100, wallet=True)[0]
    amount_sat = int(coin['amount'] * SATOSHIS) - 10000
    signed, txids = {}, {}
    for name, script in scripts.items():
        result = rpc('signrawtransactionwithwallet', unsigned_payment(coin, script, amount_sat), wallet=True)
        check(result['complete'], 'funding signature incomplete')
        signed[name] = result['hex']
        tx = rpc('decoderawtransaction', signed[name])
        check(len(tx['vin']) == len(tx['vout']) == 1, 'payment shape changed')
        check((tx['vin'][0]['txid'], tx['vin'][0]['vout']) == (coin['txid'], coin['vout']), 'funding outpoint changed')
        check(tx['vout'][0]['scriptPubKey']['hex'] == script.hex() and tx['vout'][0]['value'] * SATOSHIS == amount_sat, 'payment changed')
        txids[name] = tx['txid']
    check(txids['p2mr'] != txids['taproot'], 'version change did not change txid')
    rows = []
    for name in ('taproot', 'p2mr'):
        check(rpc('getbestblockhash') == parent, 'branches must share a parent')
        block = rpc('generateblock', miner, [signed[name]])['hash']
        mined = rpc('getblock', block, 1)
        check(mined['previousblockhash'] == parent and mined['tx'][1:] == [txids[name]], 'branch fixture mismatch')
        rows.append(observe(rpc, height, block, name, scripts, txids, amount_sat))
        if name == 'taproot':
            rpc('invalidateblock', block)
    check(rpc('getblockheader', rows[0]['block_hash'])['confirmations'] == -1, 'first branch is still active')
    return {'result': 'PASS', 'core': version['subversion'], 'verify_cmd': VERIFY, 'scope': 'Receive-side discovery of witness programs. The 32-byte fixture is an opaque payload. Both payments were mined directly on private regtest.', 'common_parent': parent, 'funding_outpoint': {'txid': coin['txid'], 'vout': coin['vout']}, 'amount_sat': amount_sat, 'scripts': {k: v.hex() for k, v in scripts.items()}, 'branches': rows}


def run():
    daemon, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    check(daemon and cli, 'bitcoind and bitcoin-cli must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-p2mr-scan-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-blockfilterindex=basic', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        def rpc(method, *args, wallet=False):
            command = [cli, *flags, '-rpcclienttimeout=45']
            if wallet:
                command.append('-rpcwallet=discovery')
            values = [v if isinstance(v, str) else json.dumps(v) for v in args]
            reply = subprocess.run([*command, method, *values], capture_output=True, text=True, timeout=50)
            if reply.returncode:
                raise subprocess.CalledProcessError(reply.returncode, [cli, method], output=reply.stdout, stderr=reply.stderr)
            raw = reply.stdout.strip()
            try:
                return json.loads(raw, parse_float=Decimal)
            except ValueError:
                return raw
        try:
            subprocess.run([cli, *flags, '-rpcwait', '-rpcwaittimeout=30', 'getblockchaininfo'], check=True, timeout=35, stdout=subprocess.DEVNULL)
            return experiment(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


if __name__ == '__main__':
    record = run()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, suffix='.tmp', delete=False) as output:
        json.dump(record, output, indent=2)
        output.write('\n')
    Path(output.name).replace(DATASET)
    print(json.dumps({'result': record['result'], 'core': record['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'branches': record['branches']}, separators=(',', ':')))
