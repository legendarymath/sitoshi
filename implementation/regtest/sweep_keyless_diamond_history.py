"""Restore a fee allowance from a stripped transaction DAG and settle on Core regtest.

The enrollment is trusted wallet state. The host supplies an ancestry packet and a
candidate. Each review starts with the pinned coin alone. The fixture wire subset
is version-2 native Taproot, one or two inputs and outputs, and equal eligible
outputs whenever a transaction splits. ML-DSA is an off-chain approval.
"""
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path

import oqs


CAP = 10280
ROUNDS = 8
SAMPLES = 31
SAT = Decimal(100000000)
SEQUENCE = 0xfffffffd
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_keyless_diamond_history.json'


class Refusal(ValueError):
    pass


def require(test, reason):
    if not test:
        raise Refusal(reason)


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def digest(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def wire(inputs, outputs):
    require(len(inputs) in (1, 2) and len(outputs) in (1, 2), 'fixture shape')
    body = bytearray(u32(2) + bytes([len(inputs)]))
    for txhash, index in inputs:
        body.extend(txhash + u32(index) + bytes(1) + u32(SEQUENCE))
    body.extend(bytes([len(outputs)]))
    for value, script in outputs:
        body.extend(u64(value) + bytes([len(script)]) + script)
    return bytes(body) + u32(0)


def parse(raw):
    pos = 0

    def take(n):
        nonlocal pos
        require(pos + n <= len(raw), 'short transaction')
        part = raw[pos:pos + n]
        pos += n
        return part

    require(take(4) == u32(2), 'version')
    count = take(1)[0]
    require(count in (1, 2), 'input count')
    inputs = []
    for _ in range(count):
        inputs.append((take(32), int.from_bytes(take(4), 'little')))
        require(take(5) == bytes(1) + u32(SEQUENCE), 'input framing')
    count = take(1)[0]
    require(count in (1, 2), 'output count')
    outputs = []
    for _ in range(count):
        value = int.from_bytes(take(8), 'little')
        require(0 < value <= 21000000 * 100000000, 'output amount')
        require(take(1) == bytes([34]), 'script length')
        script = take(34)
        require(script[:2] == bytes.fromhex('5120'), 'output script')
        outputs.append((value, script))
    require(take(4) == u32(0) and pos == len(raw), 'transaction end')
    return inputs, outputs


@dataclass(frozen=True)
class Pin:
    outpoint: tuple
    amount: int
    change: frozenset
    domain: bytes


def make_pin(point, amount, change, public):
    scripts = frozenset(change)
    encoded = (b'Sitoshi/regtest/keyless-diamond/enrollment/1' + point[0]
               + u32(point[1]) + u64(amount) + u64(CAP) + bytes([len(scripts)])
               + b''.join(sorted(scripts)) + public)
    return Pin(point, amount, scripts, hashlib.sha256(encoded).digest())


def records(packet):
    require(len(packet) <= 65536, 'archive limit')
    pos = 0
    while pos < len(packet):
        require(pos + 2 <= len(packet), 'short record header')
        size = int.from_bytes(packet[pos:pos + 2], 'little')
        pos += 2
        require(0 < size <= len(packet) - pos, 'short record')
        yield packet[pos:pos + size]
        pos += size


def review(pin, packet, candidate):
    coins = {pin.outpoint: (pin.amount, CAP)}
    parents = {}

    def apply(inputs, outputs):
        amount = budget = 0
        for point in inputs:
            require(point in coins, 'unknown or consumed input')
            value, share = coins.pop(point)
            amount += value
            budget += share
        fee = amount - sum(value for value, _ in outputs)
        require(0 <= fee <= budget, 'fee budget')
        return fee, budget - fee

    for raw in records(packet):
        txhash = digest(raw)
        require(txhash not in parents, 'repeated parent')
        inputs, outputs = parse(raw)
        _, residual = apply(inputs, outputs)
        eligible = [(i, value) for i, (value, script) in enumerate(outputs) if script in pin.change]
        require(eligible, 'terminal archive record')
        values = {value for _, value in eligible}
        require(len(values) == 1 and residual % len(eligible) == 0, 'outside equal-share fixture')
        for index, value in eligible:
            coins[(txhash, index)] = (value, residual // len(eligible))
        parents[txhash] = inputs

    inputs, outputs = parse(candidate)
    fee, residual = apply(inputs, outputs)
    needed = {key for key, _ in inputs}
    for key in reversed(parents):
        require(key in needed, 'unrelated record')
        needed.remove(key)
        needed.update(parent for parent, _ in parents[key])
    require(needed == {pin.outpoint[0]}, 'incomplete ancestry')
    return fee, residual


def archive(inputs, history):
    needed = {key for key, _ in inputs}
    parts = []
    for key in reversed(history):
        if key in needed:
            raw, previous = history[key]
            parts.append(struct.pack('<H', len(raw)) + raw)
            needed.update(parent for parent, _ in previous)
    return b''.join(reversed(parts))


def must_refuse(operation, reason):
    try:
        operation()
    except Refusal as exc:
        if str(exc) == reason:
            return
        raise
    raise AssertionError('accepted control: ' + reason)


@contextmanager
def node():
    binary = shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind is required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-diamond-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        command = [binary, '-regtest', '-server', '-listen=0', '-discover=0', '-dnsseed=0',
                   '-fallbackfee=0.00020000', '-printtoconsole=0', '-datadir=' + datadir,
                   '-rpcport=' + str(port)]
        process = subprocess.Popen(command)
        cookie = Path(datadir) / 'regtest' / '.cookie'

        def call(method, *params, wallet=False):
            url = 'http://127.0.0.1:' + str(port) + ('/wallet/diamond' if wallet else '/')
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            body = json.dumps({'jsonrpc': '1.0', 'id': 'diamond', 'method': method, 'params': params}).encode()
            req = urllib.request.Request(url, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=20) as response:
                    result = json.loads(response.read(), parse_float=Decimal)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(method + ': ' + exc.read().decode()) from exc
            if result['error']:
                raise RuntimeError(str(result['error']))
            return result['result']

        try:
            deadline = time.monotonic() + 30
            while True:
                if process.poll() is not None:
                    raise RuntimeError('isolated bitcoind exited during startup')
                try:
                    call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield call
        finally:
            if process.poll() is None:
                try:
                    call('stop')
                except (OSError, RuntimeError):
                    process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def experiment(call, signer, verifier):
    call('createwallet', 'diamond')

    def wallet(method, *args):
        return call(method, *args, wallet=True)

    def address():
        addr = wallet('getnewaddress', '', 'bech32m')
        script = bytes.fromhex(wallet('getaddressinfo', addr)['scriptPubKey'])
        return addr, script

    miner, _ = address()
    deposit, home = address()
    _, left = address()
    _, right = address()
    _, recipient = address()
    call('generatetoaddress', 101, miner)
    funding = wallet('sendtoaddress', deposit, '0.01000000')
    call('generatetoaddress', 1, miner)
    funding_tx = call('decoderawtransaction', wallet('gettransaction', funding)['hex'])
    matches = [out for out in funding_tx['vout'] if out['scriptPubKey']['hex'] == home.hex()]
    assert len(matches) == 1
    point = (bytes.fromhex(funding)[::-1], matches[0]['n'])
    coin = call('gettxout', funding, point[1])
    amount = int(coin['value'] * SAT)
    assert amount == 1000000 and coin['scriptPubKey']['hex'] == home.hex()
    public = signer.generate_keypair()
    pin = make_pin(point, amount, (home, left, right), public)
    history, rows, blocks, controls = {}, [], [], []

    def publish(kind, round_no, inputs, outputs, expected_fee):
        candidate = wire(inputs, outputs)
        packet = archive(inputs, history)
        fee, residual = review(pin, packet, candidate)
        assert fee == expected_fee
        timings = []
        for _ in range(SAMPLES):
            start = time.thread_time_ns()
            result = review(pin, packet, candidate)
            timings.append(time.thread_time_ns() - start)
            assert result == (fee, residual)
        if kind == 'join' and round_no == ROUNDS:
            last_size = len(history[inputs[-1][0]][0]) + 2
            assert packet.endswith(history[inputs[-1][0]][0])
            must_refuse(lambda: review(pin, packet[:-last_size], candidate), 'unknown or consumed input')
            controls.append('join requires both branch parents')
        if kind == 'left' and round_no == 1:
            value, script = outputs[0]
            over = wire(inputs, [(value - residual - 1, script)])
            must_refuse(lambda: review(pin, packet, over), 'fee budget')
            controls.append('one sibling cannot consume the other share')
        if kind == 'final':
            value, script = outputs[0]
            over = wire(inputs, [(value - 1, script)])
            must_refuse(lambda: review(pin, packet, over), 'fee budget')
            must_refuse(lambda: review(pin, packet[:-1], candidate), 'short record')
            controls.extend(['final fee one satoshi over', 'truncated final archive'])
        prefix = b'Sitoshi/regtest/keyless-diamond/spend/1' + pin.domain + u64(fee)
        approval = signer.sign(prefix + candidate)
        assert verifier.verify(prefix + candidate, approval, public)
        if kind == 'final':
            assert not verifier.verify(prefix + over, approval, public)
            controls.append('approval bound to exact candidate bytes')
        signed = wallet('signrawtransactionwithwallet', candidate.hex())
        assert signed['complete']
        decoded = call('decoderawtransaction', signed['hex'])
        txhash = digest(candidate)
        txid = txhash[::-1].hex()
        assert decoded['txid'] == txid
        assert all(len(vin['txinwitness']) == 1 and len(bytes.fromhex(vin['txinwitness'][0])) == 64 for vin in decoded['vin'])
        assert call('sendrawtransaction', signed['hex']) == txid
        separate = sum(len(archive([item], history)) for item in inputs)
        rows.append({'kind': kind, 'round': round_no, 'txid': txid, 'fee_sat': fee,
                     'residual_sat': residual, 'review_thread_ns_median': statistics.median(timings),
                     'packet_bytes': len(packet), 'separate_input_packet_bytes': separate,
                     'unique_parents': sum(1 for _ in records(packet)), 'weight_wu': decoded['weight'],
                     'approval_bytes': len(approval)})
        history[txhash] = candidate, tuple(inputs)
        return txhash

    def mine(batch):
        block = call('generatetoaddress', 1, miner)[0]
        observed = call('getblock', block, 1)['tx'][1:]
        assert len(observed) == len(batch) and set(observed) == {row['txid'] for row in batch}
        mined = call('getblockstats', block, ['totalfee'])['totalfee']
        assert mined == sum(row['fee_sat'] for row in batch)
        blocks.append({'hash': block, 'fee_sat': mined})

    for round_no in range(1, ROUNDS + 1):
        half = (amount - 300) // 2
        assert 2 * half == amount - 300
        split = publish('split', round_no, [point], [(half, left), (half, right)], 300)
        a = publish('left', round_no, [(split, 0)], [(half - 200, left)], 200)
        b = publish('right', round_no, [(split, 1)], [(half - 200, right)], 200)
        amount = 2 * (half - 200) - 300
        join = publish('join', round_no, [(a, 0), (b, 0)], [(amount, home)], 300)
        point = (join, 0)
        mine(rows[-4:])
    final_fee = CAP - sum(block['fee_sat'] for block in blocks)
    assert final_fee == 2280
    publish('final', ROUNDS, [point], [(amount - final_fee, recipient)], final_fee)
    mine(rows[-1:])
    assert sum(item['fee_sat'] for item in blocks) == CAP
    assert rows[-1]['residual_sat'] == 0 and rows[-1]['unique_parents'] == 4 * ROUNDS
    joins = [row for row in rows if row['kind'] == 'join']
    assert all(row['packet_bytes'] < row['separate_input_packet_bytes'] for row in joins)
    assert len(controls) == 5
    return {'schema': 'sitoshi/regtest/keyless-diamond-history/1', 'core_version': call('getnetworkinfo')['version'],
            'machine': platform.machine(), 'python': platform.python_version(), 'review_samples_per_row': SAMPLES,
            'funding_txid': funding, 'cap_sat': CAP, 'mined_fee_sat': CAP, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'blocks': blocks, 'transactions': rows, 'refusals': controls,
            'scope': 'One independently pinned deposit and fixed change scripts. Every decision replays its ancestry from an empty review cache. Packet sizes include two-byte record lengths and exclude the shared enrollment and candidate. The comparison sends a complete deduplicated archive separately for each input. Review CPU excludes packet construction, ML-DSA and RPC. Bitcoin Core enforces native Taproot signatures. A software wallet coordinates off-chain ML-DSA approvals. Coverage is limited to exact equal splits and this test approval format. Production sweep signers and physical key custody require separate verification.'}


def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions enabled')
    with node() as call, oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        result = experiment(call, signer, verifier)
    payload = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            out.write(payload)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    joins = [r for r in result['transactions'] if r['kind'] == 'join']
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'core_version': result['core_version'], 'mined_fee_sat': result['mined_fee_sat'],
                      'first_join': joins[0], 'last_join': joins[-1], 'final': result['transactions'][-1],
                      'refusals': result['refusals']}, sort_keys=True))


if __name__ == '__main__':
    main()
