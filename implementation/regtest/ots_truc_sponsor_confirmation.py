"""Measure Core 28 TRUC admission with the same spend before and after funding confirms."""

import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


TARGETS = (999, 1000, 1001, 2178, 8377, 9999, 10000, 10001)
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks' / 'ots_truc_sponsor_confirmation.json'
SATOSHIS = 100_000_000


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + struct.pack('<H', n)


def tx_output(value, script):
    return struct.pack('<Q', value) + compact(len(script)) + script


def stripped_tx(coins, outputs):
    vin = bytearray()
    for coin in coins:
        vin.extend(bytes.fromhex(coin['txid'])[::-1])
        vin.extend(struct.pack('<IBI', coin['vout'], 0, 0xfffffffd))
    return (struct.pack('<i', 3) + compact(len(coins)) + vin + compact(len(outputs))
            + b''.join(outputs) + bytes(4))


def signed_tx(rpc, coins, outputs, fee_sat):
    require(sum(c['sat'] for c in coins) - sum(v for v, _ in outputs) == fee_sat, 'fee accounting')
    body = stripped_tx(coins, [tx_output(v, s) for v, s in outputs])
    signed = rpc('signrawtransactionwithwallet', body.hex())
    require(signed['complete'], signed.get('errors'))
    tx = rpc('decoderawtransaction', signed['hex'])
    require(tx['version'] == 3 and len(tx['vin']) == len(coins), 'unexpected input layout')
    for vin, coin in zip(tx['vin'], coins):
        require((vin['txid'], vin['vout']) == (coin['txid'], coin['vout']), 'changed prevout')
        witness = vin['txinwitness']
        require(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'expected Taproot DEFAULT')
    require(tx['vsize'] == (tx['weight'] + 3) // 4, 'decoded weight')
    return {'raw': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'],
            'weight': tx['weight'], 'vsize': tx['vsize'], 'fee_sat': fee_sat,
            'first_output_sat': outputs[0][0]}


def payment(rpc, coins, script, target):
    # All ordinary outputs pay the test wallet. A short OP_RETURN supplies the last few bytes.
    # Size arithmetic selects a fixture. Core decodes and measures the signed result independently.
    fee = 4 * target
    total = sum(c['sat'] for c in coins)
    p2tr_bytes = len(tx_output(0, script))
    witness_vbytes = (2 + 66 * len(coins) + 3) // 4
    for count in range(1, target // p2tr_bytes + 1):
        fixed = (4 + len(compact(len(coins))) + 41 * len(coins) + len(compact(count + 1))
                 + count * p2tr_bytes + 4 + witness_vbytes)
        # Empty OP_RETURN serializes as a ten-byte output. A direct push increases it by 1+n.
        extra = target - fixed - 10
        if not 0 <= extra < p2tr_bytes:
            continue
        marker = b'\x6a' if extra == 0 else b'\x6a' + bytes([extra - 1]) + b'B' * (extra - 1)
        first = total - fee - (count - 1) * 1000
        require(first >= 1000, 'insufficient fixture funding')
        outputs = [(first, script)] + [(1000, script)] * (count - 1) + [(0, marker)]
        tx = signed_tx(rpc, coins, outputs, fee)
        require(tx['vsize'] == target, (target, tx['vsize'], tx['weight']))
        return tx
    raise RuntimeError(f'no output layout for {target} vB')


def first_coin(tx):
    return {'txid': tx['txid'], 'vout': 0, 'sat': tx['first_output_sat']}


def probe(rpc, tx):
    answer, = rpc('testmempoolaccept', [tx['raw']])
    require(answer.get('txid') == tx['txid'] and answer.get('wtxid') == tx['wtxid'], answer)
    require(isinstance(answer.get('allowed'), bool), answer)
    if answer['allowed']:
        require(answer['vsize'] == tx['vsize'], answer)
        require(answer['fees']['base'] * SATOSHIS == tx['fee_sat'], answer)
    return {k: answer[k] for k in ('allowed', 'reject-reason', 'reject-details', 'vsize') if k in answer}


def check_admission(answer, expected, target, phase):
    require(answer['allowed'] == expected, (phase, target, answer))
    if not expected:
        # Core 28 can return only this category. Paired transactions and adjacent sizes
        # provide the evidence about the limit, independently of optional diagnostic prose.
        category = answer.get('reject-reason', '').lower().split(',', 1)[0].split(':', 1)[0].strip()
        require(category == 'truc-violation', (phase, target, answer))


def measure(rpc):
    net = rpc('getnetworkinfo')
    require(280000 <= net['version'] < 290000, ('requires Core 28', net['subversion']))
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'requires regtest')
    rpc('createwallet', 'otsbench')
    address = rpc('getnewaddress', '', 'bech32m')
    script = bytes.fromhex(rpc('getaddressinfo', address)['scriptPubKey'])
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'requires P2TR funding')
    rpc('generatetoaddress', 110, address)
    funded = [u for u in rpc('listunspent', 101) if u['spendable'] and u['scriptPubKey'] == script.hex()]
    require(len(funded) >= 2, 'two mature test wallet coins required')
    owner, source = [{'txid': u['txid'], 'vout': u['vout'], 'sat': int(u['amount'] * SATOSHIS)} for u in funded[:2]]
    funding = signed_tx(rpc, [source], [(source['sat'] - 1000, script)], 1000)
    require(rpc('sendrawtransaction', funding['raw']) == funding['txid'], 'funding broadcast')
    sponsor = first_coin(funding)
    funding_depth = lambda: rpc('gettxout', sponsor['txid'], sponsor['vout'])['confirmations']
    owner_depth = rpc('gettxout', owner['txid'], owner['vout'])['confirmations']
    before_depth = funding_depth()
    require(owner_depth >= 101 and before_depth == 0, 'unexpected initial coin depths')
    candidates = {size: payment(rpc, [owner, sponsor], script, size) for size in TARGETS}
    before = {size: probe(rpc, tx) for size, tx in candidates.items()}
    require(set(rpc('getrawmempool')) == {funding['txid']}, 'probe changed mempool')
    funding_block, = rpc('generatetoaddress', 1, address)
    after_depth = funding_depth()
    require(after_depth == 1 and funding['txid'] in rpc('getblock', funding_block)['tx'], 'missing funding confirmation')
    require(rpc('getrawmempool') == [], 'expected empty mempool after mining')
    rows = []
    for size, tx in candidates.items():
        after = probe(rpc, tx)
        check_admission(before[size], size <= 1000, size, 'unconfirmed sponsor')
        check_admission(after, size <= 10000, size, 'confirmed sponsor')
        rows.append({'vsize': size, 'weight': tx['weight'], 'wtxid': tx['wtxid'], 'fee_sat': tx['fee_sat'],
                     'unconfirmed_sponsor': before[size], 'confirmed_sponsor': after})
    parent = candidates[2178]
    require(rpc('sendrawtransaction', parent['raw']) == parent['txid'], 'payment broadcast')
    spend = first_coin(parent)
    child = signed_tx(rpc, [spend], [(spend['sat'] - 5000, script)], 5000)
    check_admission(probe(rpc, child), True, child['vsize'], 'reverse child')
    require(child['vsize'] <= 1000 and child['fee_sat'] * parent['vsize'] > parent['fee_sat'] * child['vsize'], 'child fee control')
    require(rpc('sendrawtransaction', child['raw']) == child['txid'], 'child broadcast')
    entry = rpc('getmempoolentry', child['txid'])
    require(entry['depends'] == [parent['txid']], 'child dependency')
    mined, = rpc('generatetoaddress', 1, address)
    txids = rpc('getblock', mined)['tx']
    require(txids.index(parent['txid']) < txids.index(child['txid']), 'mined dependency order')
    return {'status': 'PASS', 'core': net['subversion'], 'network': 'regtest', 'acceptnonstdtxn': False,
            'proposal': 'sit-bip-0413-position-free-ots-sighash', 'owner_initial_confirmations': owner_depth,
            'sponsor_confirmations': [before_depth, after_depth], 'funding_txid': funding['txid'], 'rows': rows,
            'reverse_arrangement': {'parent_vsize': parent['vsize'], 'parent_fee_sat': parent['fee_sat'],
                                   'child_vsize': child['vsize'], 'child_fee_sat': child['fee_sat'],
                                   'parent_txid': parent['txid'], 'child_txid': child['txid'], 'block': mined},
            'scope': 'Stock Taproot key-path inputs and output padding reproduce total virtual sizes. The parent and child pay individually sufficient fees. Proposed OTS validation and low-fee package submission are outside this fixture.'}


def isolated_run(directory):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    node = subprocess.Popen(['bitcoind', *args, '-listen=0', '-connect=0', '-dnsseed=0', '-acceptnonstdtxn=0', '-printtoconsole=0'])

    def rpc(method, *params):
        values = [p if isinstance(p, str) else json.dumps(p) for p in params]
        reply = subprocess.run(['bitcoin-cli', *args, '-rpcwait', '-rpcwaittimeout=45', method, *values],
                               capture_output=True, text=True, timeout=90)
        require(reply.returncode == 0, (method, reply.stderr.strip(), node.poll()))
        value = reply.stdout.strip()
        try:
            return json.loads(value, parse_float=Decimal)
        except json.JSONDecodeError:
            return value

    try:
        return measure(rpc)
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=30)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-ots-truc-') as directory:
        result = isolated_run(directory)
    wire = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as staged:
        staged.write(wire)
        pending = Path(staged.name)
    try:
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    require(DATASET.read_bytes() == wire, 'dataset readback')
    print(json.dumps({'status': result['status'], 'core': result['core'], 'dataset': 'benchmarks/' + DATASET.name,
                      'sha256': hashlib.sha256(wire).hexdigest(),
                      'admission': [[r['vsize'], r['unconfirmed_sponsor']['allowed'], r['confirmed_sponsor']['allowed']] for r in result['rows']],
                      'reverse_arrangement': result['reverse_arrangement']}, sort_keys=True))


if __name__ == '__main__':
    main()
