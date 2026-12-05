import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal


WALLET = 'ladder-sponsor'
START_SAT = 1_000_000
FEE_PER_RUNG = 1_000
VERIFY_CMD = ('python3 implementation/regtest/dormant_reserve_ladder_marker_relay.py '
              '--output benchmarks/dormant_reserve_ladder_marker_relay.json')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(amount):
    scaled = Decimal(str(amount)) * 100_000_000
    require(scaled == scaled.to_integral_value(), 'fractional satoshi in RPC result')
    return int(scaled)


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.common = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        self.cli = shutil.which('bitcoin-cli')
        daemon = shutil.which('bitcoind')
        require(self.cli and daemon, 'bitcoind and bitcoin-cli required on PATH')
        self.proc = subprocess.Popen([daemon, *self.common, '-server=1', '-listen=0',
                                      '-connect=0', '-dnsseed=0', '-discover=0',
                                      '-acceptnonstdtxn=0', '-datacarrier=1',
                                      '-fallbackfee=0.00010000', '-printtoconsole=0'],
                                     stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=False, wait=False):
        cmd = [self.cli, *self.common, '-rpcconnect=127.0.0.1']
        if wallet:
            cmd.append('-rpcwallet=' + WALLET)
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=40'])
        encoded = [v if isinstance(v, str) else json.dumps(v, separators=(',', ':')) for v in args]
        output = subprocess.check_output([*cmd, method, *encoded], text=True, timeout=55).strip()
        if output.startswith(('{', '[')):
            return json.loads(output, parse_float=Decimal)
        return output

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=20)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()


def marker_script(case, index):
    payload = hashlib.sha256(f'sitoshi/relay-fixture/{case}/{index}'.encode('ascii')).digest()
    return b'\x6a\x20' + payload


def unsigned_tx(prev_txid, prev_vout, markers, change_script, change_sat):
    outputs = [(0, marker) for marker in markers] + [(change_sat, change_script)]
    require(0 < len(outputs) < 253 and change_sat > 0, 'invalid fixture outputs')
    raw = bytearray(struct.pack('<i', 2) + b'\x01')
    raw.extend(bytes.fromhex(prev_txid)[::-1] + struct.pack('<I', prev_vout))
    raw.extend(b'\x00' + struct.pack('<I', 0xfffffffd) + bytes([len(outputs)]))
    for amount, script in outputs:
        require(len(script) < 253, 'fixture needs a longer CompactSize')
        raw.extend(struct.pack('<Q', amount) + bytes([len(script)]) + script)
    raw.extend(struct.pack('<I', 0))
    return raw.hex()


def prepare(node, prev, markers, change_script, change_sat):
    raw = unsigned_tx(*prev, markers, change_script, change_sat)
    signed = node.rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'wallet could not sign sponsor input')
    raw = signed['hex']
    tx = node.rpc('decoderawtransaction', raw)
    require(len(tx['vin']) == 1 and (tx['vin'][0]['txid'], tx['vin'][0]['vout']) == prev,
            'signed input differs from the selected sponsor outpoint')
    require([o['scriptPubKey']['hex'] for o in tx['vout']] ==
            [m.hex() for m in markers] + [change_script.hex()], 'signed scripts differ')
    require([sats(o['value']) for o in tx['vout']] == [0] * len(markers) + [change_sat],
            'signed amounts differ')
    verdict, = node.rpc('testmempoolaccept', [raw])
    require(verdict['txid'] == tx['txid'], 'mempool probe returned another txid')
    record = {'txid': tx['txid'], 'wtxid': tx['hash'], 'bytes': tx['size'],
              'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'allowed': verdict['allowed'],
              'reject_reason': verdict.get('reject-reason'), 'marker_count': len(markers)}
    return raw, record


def mine(node, miner, expected):
    block_hash, = node.rpc('generatetoaddress', 1, miner)
    block = node.rpc('getblock', block_hash, 2)
    observed = [(tx['txid'], tx['hash'], [o['scriptPubKey']['hex'] for o in tx['vout'][:-1]])
                for tx in block['tx'][1:]]
    require(observed == expected, 'mined transaction order, witness or commitment markers differ')
    return {'height': block['height'], 'hash': block_hash, 'marker_transactions': len(expected)}


def measure(node, miner, case, count, stagger, funding, change_script):
    markers = [marker_script(case, i) for i in range(count)]
    fee_budget = count * FEE_PER_RUNG
    batch_raw, batch = prepare(node, funding, markers, change_script, START_SAT - fee_budget)
    if count == 1:
        require(batch['allowed'], f'one-marker control failed: {batch}')
    if not batch['allowed']:
        require('multi-op-return' in (batch['reject_reason'] or '').lower(),
                f'batch failed for an unattributed reason: {batch}')
    require(node.rpc('getrawmempool') == [], 'admission probe unexpectedly changed the mempool')
    steps, blocks, pending = [], [], []
    prev = funding
    balance = START_SAT
    for i, marker in enumerate(markers):
        balance -= FEE_PER_RUNG
        if count == 1:
            raw, step = batch_raw, batch.copy()
        else:
            raw, step = prepare(node, prev, [marker], change_script, balance)
        require(step['allowed'], f'one-marker step {i} failed: {step}')
        txid = node.rpc('sendrawtransaction', raw)
        require(txid == step['txid'], 'submission txid mismatch')
        entry = node.rpc('getmempoolentry', txid)
        require(sats(entry['fees']['base']) == FEE_PER_RUNG, 'unexpected mined-candidate fee')
        expected_ancestors = 1 if stagger else i + 1
        require(entry['ancestorcount'] == expected_ancestors, 'unexpected sponsor ancestry')
        step.update({'fee_sat': FEE_PER_RUNG, 'mempool_ancestors_including_self': expected_ancestors})
        steps.append(step)
        pending.append((txid, step['wtxid'], [marker.hex()]))
        if stagger or i + 1 == count:
            blocks.append(mine(node, miner, pending))
            pending = []
        prev = (txid, 1)
    change = node.rpc('gettxout', *prev)
    require(sats(change['value']) == START_SAT - fee_budget and change['confirmations'] >= 1,
            'confirmed sponsor balance does not reconcile')
    require(change['scriptPubKey']['hex'] == change_script.hex(), 'confirmed change script differs')
    first, last = blocks[0]['height'], blocks[-1]['height']
    # Depth at tip h of a marker confirmed at c is h - c + 1.
    earliest_tip = last + 143 - 1
    latest_tip = first + 1872 - 1
    heights = [b['height'] for b in blocks]
    def all_in_window(tip):
        return all(143 <= tip - height + 1 <= 1872 for height in heights)
    require(all_in_window(earliest_tip) and all_in_window(latest_tip) and
            not all_in_window(earliest_tip - 1) and not all_in_window(latest_tip + 1),
            'common broadcast window endpoints disagree with per-marker depths')
    chain_weight = sum(step['weight_wu'] for step in steps)
    return {'case': case, 'rungs': count, 'funding_outpoint': list(funding),
            'total_fee_sat_each_layout': fee_budget, 'batched_probe': batch,
            'mined_chain': steps, 'blocks': blocks, 'chain_weight_wu': chain_weight,
            'chain_minus_batch_signed_wu': chain_weight - batch['weight_wu'],
            'confirmed_sponsor_change_sat': sats(change['value']),
            'common_broadcast_tip_first': earliest_tip, 'common_broadcast_tip_last': latest_tip,
            'common_broadcast_tip_count': latest_tip - earliest_tip + 1}


def benchmark(node):
    node.rpc('getblockchaininfo', wait=True)
    info = node.rpc('getnetworkinfo')
    node.rpc('createwallet', WALLET)
    def address():
        return node.rpc('getnewaddress', '', 'bech32', wallet=True)
    miner = address()
    node.rpc('generatetoaddress', 101, miner)
    cases = [('single', 1, False), ('two-together', 2, False),
             ('nine-together', 9, False), ('nine-staggered', 9, True)]
    destinations = [address() for _ in cases]
    change_script = bytes.fromhex(node.rpc('getaddressinfo', address(), wallet=True)['scriptPubKey'])
    funding_id = node.rpc('sendmany', '', {a: '0.01000000' for a in destinations}, wallet=True)
    funding_block, = node.rpc('generatetoaddress', 1, miner)
    funding = node.rpc('getrawtransaction', funding_id, True, funding_block)
    rows = []
    for (case, count, stagger), dest in zip(cases, destinations):
        coin, = [o for o in funding['vout'] if o['scriptPubKey'].get('address') == dest]
        require(sats(coin['value']) == START_SAT, 'funding amount mismatch')
        rows.append(measure(node, miner, case, count, stagger, (funding_id, coin['n']), change_script))
    require(rows[0]['chain_minus_batch_signed_wu'] == 0, 'single-rung control differs')
    same, staggered = rows[-2:]
    require(len(same['blocks']) == 1 and len(staggered['blocks']) == 9,
            'nine-rung mining schedules did not differ as intended')
    span = staggered['blocks'][-1]['height'] - staggered['blocks'][0]['height']
    require(same['common_broadcast_tip_count'] - staggered['common_broadcast_tip_count'] == span,
            'window contraction differs from measured confirmation span')
    return {'schema': 'sitoshi/dormant-reserve-ladder-marker-relay/1', 'result': 'PASS',
            'core_version': info['version'], 'core_subversion': info['subversion'],
            'policy_flags': ['-acceptnonstdtxn=0', '-datacarrier=1'], 'cases': rows,
            'scope': 'One isolated Bitcoin Core regtest node. Markers are distinct synthetic 32-byte OP_RETURN payloads. The batch is signed and probed before spending its funding coin. The one-marker chain is submitted, mined and read back. Weight includes signatures and change. The shared depth window applies the DR-3 bounds to observed heights. CR-F opening validation, peer propagation and miner selection under congestion are outside this measurement.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY_CMD}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-ladder-relay-') as directory:
        node = Node(directory)
        try:
            report = benchmark(node)
        finally:
            node.close()
    data = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent,
                                         prefix=args.output.name + '.', delete=False) as tmp:
            tmp.write(data)
            tmp_name = tmp.name
        try:
            os.replace(tmp_name, args.output)
        finally:
            Path(tmp_name).unlink(missing_ok=True)
    print(data, end='')


if __name__ == '__main__':
    main()
