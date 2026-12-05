"""Measure the parent bytes needed to review fee carry into one change output.

The offline reviewer starts with a trusted enrollment and a prior approval of
one parent txid. Core mines ordinary Taproot spends. The reviewer exercises
wallet fee accounting on those bytes. No PQ opcode or hardware is modeled.
"""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sit_bip_0103_parent_carry_receipt.json'
SAT = 100_000_000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_exact(stream, size):
    value = stream.read(size)
    check(len(value) == size, 'truncated transaction')
    return value


def compact_size(stream):
    first = read_exact(stream, 1)[0]
    if first < 253:
        return first
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 4294967296)}[first]
    value = int.from_bytes(read_exact(stream, width), 'little')
    check(value >= minimum, 'nonminimal CompactSize')
    return value


def transaction(raw_hex):
    raw = bytes.fromhex(raw_hex)
    stream = io.BytesIO(raw)
    version = read_exact(stream, 4)
    witness = raw[4:5] == b'\x00'
    if witness:
        check(read_exact(stream, 2) == b'\x00\x01', 'unknown transaction flag')
    body_start = stream.tell()
    inputs = []
    for _ in range(compact_size(stream)):
        txid = read_exact(stream, 32)[::-1].hex()
        vout = int.from_bytes(read_exact(stream, 4), 'little')
        inputs.append(f'{txid}:{vout}')
        read_exact(stream, compact_size(stream))
        read_exact(stream, 4)
    outputs = []
    for _ in range(compact_size(stream)):
        amount = int.from_bytes(read_exact(stream, 8), 'little')
        script = read_exact(stream, compact_size(stream)).hex()
        outputs.append((amount, script))
    body_end = stream.tell()
    if witness:
        for _ in inputs:
            for _ in range(compact_size(stream)):
                read_exact(stream, compact_size(stream))
    locktime = read_exact(stream, 4)
    check(stream.tell() == len(raw), 'trailing transaction bytes')
    stripped = version + raw[body_start:body_end] + locktime
    txid = hashlib.sha256(hashlib.sha256(stripped).digest()).digest()[::-1].hex()
    return txid, inputs, outputs, len(stripped)


def review(request):
    trusted = request['trusted']
    parent, inputs, outputs, _ = transaction(request['parent'])
    check(parent == trusted['approved_parent'], 'parent approval mismatch')
    check(inputs and len(set(inputs)) == len(inputs), 'invalid parent input set')
    deposits = trusted['deposits']
    check(all(key in deposits for key in inputs), 'missing enrolled prevout')
    source_value = sum(deposits[key]['amount_sat'] for key in inputs)
    allowance = sum(deposits[key]['allowance_sat'] for key in inputs)
    parent_fee = source_value - sum(value for value, _ in outputs)
    check(0 <= parent_fee <= allowance, 'parent fee outside allowance')
    change = [i for i, (_, script) in enumerate(outputs) if script == trusted['change_script']]
    check(len(change) == 1, 'expected one identified change output')
    child, child_inputs, child_outputs, _ = transaction(request['child'])
    check(child_inputs == [f'{parent}:{change[0]}'], 'child must spend identified change')
    check(len(child_outputs) == 1 and child_outputs[0][1] == trusted['payee_script'], 'unexpected child destination')
    child_fee = outputs[change[0]][0] - child_outputs[0][0]
    carry = allowance - parent_fee
    check(0 <= child_fee <= carry, 'child fee outside carry')
    return dict(parent_txid=parent, child_txid=child, enrolled_inputs=len(inputs), original_allowance_sat=allowance,
                parent_fee_sat=parent_fee, carry_sat=carry, child_fee_sat=child_fee, remaining_sat=carry-child_fee)


def offline_process(request):
    result = subprocess.run([sys.executable, __file__, '--offline'], input=json.dumps(request),
                            text=True, capture_output=True, timeout=10, check=True)
    return json.loads(result.stdout)


def replay(fixture):
    receipts = {}
    controls = {}
    for layout in ('full', 'stripped'):
        request = dict(trusted=fixture['trusted'], parent=fixture['parents'][layout], child=fixture['child'])
        receipts[layout] = offline_process(request)
        check(receipts[layout]['decision'] == 'accept', f'{layout} receipt failed')
        controls[layout] = offline_process(dict(request, child=fixture['child_one_sat_over']))
        check(controls[layout] == {'decision': 'refuse', 'reason': 'child fee outside carry'}, 'fee boundary')
    check(receipts['full'] == receipts['stripped'], 'receipt layouts disagree')
    trusted = dict(fixture['trusted'], deposits=dict(fixture['trusted']['deposits']))
    del trusted['deposits'][next(iter(trusted['deposits']))]
    controls['absent_prevout'] = offline_process(dict(request, trusted=trusted))
    check(controls['absent_prevout'] == {'decision': 'refuse', 'reason': 'missing enrolled prevout'}, 'prevout provenance')
    return dict(accepted=receipts['full'], controls=controls)


class Node:
    def __init__(self, directory, port):
        self.directory = Path(directory)
        self.url = f'http://127.0.0.1:{port}'

    def rpc(self, method, *params, wallet=None):
        cookie = (self.directory / 'regtest/.cookie').read_bytes().strip()
        path = '/wallet/' + wallet if wallet else '/'
        headers = {'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'}
        body = json.dumps(dict(jsonrpc='1.0', id=1, method=method, params=params)).encode()
        req = urllib.request.Request(self.url + path, data=body, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=20) as response:
                result = json.load(response)
        except urllib.error.HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        check(result['error'] is None, f'{method}: {result["error"]}')
        return result['result']


def btc(sats):
    return f'{sats // SAT}.{sats % SAT:08d}'


def benchmark(node):
    rpc = node.rpc
    for name in ('sender', 'payee'):
        rpc('createwallet', name)
    def sender(method, *args):
        return rpc(method, *args, wallet='sender')
    def address(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)
    miner = address('sender')
    def mine():
        return rpc('generatetoaddress', 1, miner)[0]
    rpc('generatetoaddress', 101, miner)
    destinations = {address('sender'): btc(100000) for _ in range(8)}
    funding = sender('sendmany', '', destinations)
    block = mine()
    funded = rpc('getrawtransaction', funding, True, block)['vout']
    inputs, deposits = [], {}
    for output in funded:
        if output['scriptPubKey'].get('address') in destinations:
            from decimal import Decimal
            sats = Decimal(str(output['value'])) * SAT
            check(sats == 100000, 'enrollment amount')
            index = output['n']
            inputs.append(dict(txid=funding, vout=index))
            deposits[f'{funding}:{index}'] = dict(amount_sat=int(sats), allowance_sat=1285)
    check(len(deposits) == 8, 'funding output count')
    payee = address('payee')
    change = sender('getrawchangeaddress', 'bech32m')
    trusted = dict(deposits=deposits, change_script=sender('getaddressinfo', change)['scriptPubKey'],
                   payee_script=rpc('getaddressinfo', payee, wallet='payee')['scriptPubKey'])
    parent_raw = rpc('createrawtransaction', inputs, [{payee: btc(400000)}, {change: btc(398000)}])
    def sign(unsigned):
        signed = sender('signrawtransactionwithwallet', unsigned)
        check(signed['complete'], 'Core wallet did not finish signing')
        return signed['hex']
    def confirm(signed):
        txid = rpc('sendrawtransaction', signed)
        blockhash = mine()
        header = rpc('getblockheader', blockhash)
        stats = rpc('getblockstats', header['height'], ['blockhash', 'totalfee', 'txs'])
        check(stats['blockhash'] == blockhash and stats['txs'] == 2, 'expected one payment in block')
        tx = rpc('getrawtransaction', txid, True, blockhash)
        check(tx['hex'] == signed, 'mined bytes differ')
        return tx, dict(blockhash=blockhash, height=header['height'], fee_sat=stats['totalfee'], weight_wu=tx['weight'])
    parent, parent_block = confirm(sign(parent_raw))
    trusted['approved_parent'] = parent['txid']
    change_index, = [v['n'] for v in parent['vout'] if v['scriptPubKey']['hex'] == trusted['change_script']]
    def child(fee):
        return rpc('createrawtransaction', [dict(txid=parent['txid'], vout=change_index)], [{payee: btc(398000-fee)}])
    fixture = dict(trusted=trusted, parents=dict(full=parent['hex'], stripped=parent_raw),
                   child=child(8280), child_one_sat_over=child(8281))
    result = replay(fixture)
    verdict = result['accepted']
    check((verdict['parent_fee_sat'], verdict['carry_sat'], verdict['child_fee_sat'], verdict['remaining_sat'])
          == (2000, 8280, 8280, 0), 'unexpected branch accounting')
    child_tx, child_block = confirm(sign(fixture['child']))
    check(child_tx['txid'] == verdict['child_txid'], 'signed child differs from reviewed transaction')
    check((parent_block['fee_sat'], child_block['fee_sat']) == (verdict['parent_fee_sat'], verdict['child_fee_sat']), 'mined fee mismatch')
    full = len(bytes.fromhex(parent['hex']))
    stripped = len(bytes.fromhex(parent_raw))
    check(full == parent['size'] and full + 3 * stripped == parent['weight'] and full > stripped, 'Core serialization mismatch')
    return dict(schema='sitoshi/0103/parent-carry-receipt/1', core_version=rpc('getnetworkinfo')['version'],
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), fixture=fixture,
                offline_replay=result, mined=dict(parent=parent_block, child=child_block),
                parent_receipt_bytes=dict(full=full, stripped=stripped, saved=full-stripped),
                scope='Incremental parent bytes given trusted enrollment, approved parent txid, change and payee scripts. One parent and one designated change output. Stock Core checks Schnorr. Offline review checks fee carry. Device storage, multi-device enforcement and PQ validation are outside the measurement.')


def main():
    exe = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not exe:
        for base in (Path('/workspace/sitoshi'), Path('/opt'), Path('/workspace')):
            exe = next((str(p) for p in sorted(base.glob('bitcoin*/bin/bitcoind')) if os.access(p, os.X_OK)), None)
            if exe:
                break
    check(exe, 'bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='carry-regtest-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        with open(Path(directory) / 'node.log', 'w+') as log:
            proc = subprocess.Popen([exe, '-regtest', '-server', '-listen=0', '-discover=0', '-connect=0',
                                     '-fallbackfee=0.0002', f'-datadir={directory}', f'-rpcport={port}'], stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 30
                while True:
                    if proc.poll() is not None:
                        log.seek(0)
                        raise RuntimeError(log.read()[-1500:])
                    try:
                        info = node.rpc('getblockchaininfo')
                        break
                    except (OSError, RuntimeError):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.1)
                check(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
                data = benchmark(node)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
    payload = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as output:
        temporary = Path(output.name)
    try:
        temporary.write_bytes(payload)
        archived = json.loads(temporary.read_bytes())
        check(replay(archived['fixture']) == archived['offline_replay'], 'archived fixture replay')
        temporary.replace(DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps(dict(dataset=str(DATASET.relative_to(ROOT)), sha256=hashlib.sha256(payload).hexdigest(),
                          parent_receipt_bytes=data['parent_receipt_bytes'], mined=data['mined'], offline=data['offline_replay'])))


if __name__ == '__main__':
    if sys.argv[1:] == ['--offline']:
        try:
            answer = dict(decision='accept', **review(json.load(sys.stdin)))
        except ValueError as exc:
            answer = dict(decision='refuse', reason=str(exc))
        print(json.dumps(answer))
    elif len(sys.argv) == 3 and sys.argv[1] == '--replay':
        record = json.loads(Path(sys.argv[2]).read_bytes())
        check(replay(record['fixture']) == record['offline_replay'], 'archived decisions differ')
        print(json.dumps(record['offline_replay']))
    else:
        check(len(sys.argv) == 1, 'use no arguments or --replay DATASET')
        main()
