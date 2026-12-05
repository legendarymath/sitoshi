"""Measure where a framed sweep funding reader can enforce BIP-141 weight.

The transport supplies a bounded frame and the wallet supplies the expected
stripped txid. Selected deposits use 34-byte P2TR scripts. Returned records
are released only after the complete frame and txid have been checked.
Run directly from the repository with Python 3 and Bitcoin Core on PATH.
"""
import hashlib
import io
import json
import os
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


BLOCK_WEIGHT = 4_000_000
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_funding_weight_preflight.json'
VERIFY = 'python3 implementation/regtest/sweep_funding_weight_preflight.py'


class WeightLimit(ValueError):
    pass


class Frame:
    def __init__(self, stream, length):
        if not 0 < length <= BLOCK_WEIGHT:
            raise ValueError('frame length')
        self.stream = stream
        self.length = length
        self.used = 0

    def take(self, size):
        if size < 0 or size > self.length - self.used:
            raise ValueError('field exceeds frame')
        data = bytearray()
        while len(data) < size:
            part = self.stream.read(size - len(data))
            if not part:
                raise ValueError('short frame')
            self.used += len(part)
            data.extend(part)
        return bytes(data)

    def drain(self, size, digest=None):
        if size > self.length - self.used:
            raise ValueError('field exceeds frame')
        while size:
            part = self.take(min(size, 4096))
            if digest is not None:
                digest.update(part)
            size -= len(part)


def compact(frame, digest=None, first=None):
    prefix = frame.take(1) if first is None else first
    tag = prefix[0]
    suffix = frame.take({253: 2, 254: 4, 255: 8}.get(tag, 0))
    value = int.from_bytes(suffix, 'little') if suffix else tag
    if suffix and value < {253: 253, 254: 65536, 255: 1 << 32}[tag]:
        raise ValueError('noncanonical CompactSize')
    if digest is not None:
        digest.update(prefix + suffix)
    return value


def read_witness(frame, inputs):
    populated = 0
    for _ in range(inputs):
        items = compact(frame)
        if items > frame.length - frame.used:
            raise ValueError('witness count exceeds frame')
        populated += int(items > 0)
        for _ in range(items):
            frame.drain(compact(frame))
    if populated == 0:
        raise ValueError('superfluous witness record')
    return populated


def recover(frame, expected_txid, selected, limit=BLOCK_WEIGHT, *, late_control=False):
    if not 0 < limit <= BLOCK_WEIGHT:
        raise ValueError('weight limit')
    if not 0 < len(selected) <= 1024 or len(set(selected)) != len(selected) or min(selected) < 0:
        raise ValueError('requested outputs')
    wanted = set(selected)
    digest = hashlib.sha256(frame.take(4))
    prefix = frame.take(1)
    witnessed = prefix == b'\x00'
    if witnessed and frame.take(1) != b'\x01':
        raise ValueError('witness flags')
    inputs = compact(frame, digest, None if witnessed else prefix)
    if not 0 < inputs <= (frame.length - frame.used) // 41:
        raise ValueError('input count')
    for _ in range(inputs):
        frame.drain(36, digest)
        frame.drain(compact(frame, digest), digest)
        frame.drain(4, digest)
    outputs = compact(frame, digest)
    if max(wanted) >= outputs or outputs > (frame.length - frame.used) // 9:
        raise ValueError('output count')
    records = {}
    for index in range(outputs):
        amount = frame.take(8)
        digest.update(amount)
        size = compact(frame, digest)
        if index in wanted:
            if size != 34:
                raise ValueError('deposit script width')
            script = frame.take(34)
            if script[:2] != b'\x51\x20':
                raise ValueError('deposit script type')
            digest.update(script)
            records[index] = (int.from_bytes(amount, 'little'), script.hex())
        else:
            frame.drain(size, digest)

    # At the last output, only the four locktime bytes remain in base size.
    # The optional wire marker and flag were consumed but are outside base size.
    output_end = frame.used
    stripped = output_end + 4 - 2 * int(witnessed)
    weight = frame.length + 3 * stripped
    if weight > limit and not late_control:
        raise WeightLimit(weight)
    populated = read_witness(frame, inputs) if witnessed else 0
    digest.update(frame.take(4))
    if frame.used != frame.length:
        raise ValueError('trailing frame bytes')
    if weight > limit:
        raise WeightLimit(weight)
    txid = hashlib.sha256(digest.digest()).digest()[::-1].hex()
    if txid != expected_txid:
        raise ValueError('funding txid')
    return records, weight, output_end, populated


def witness_controls():
    # The first vector contains one empty stack and one stack with an empty item.
    assert read_witness(Frame(io.BytesIO(b'\x00\x01\x00'), 3), 2) == 1
    try:
        read_witness(Frame(io.BytesIO(b'\x00\x00'), 2), 2)
    except ValueError as exc:
        assert str(exc) == 'superfluous witness record'
    else:
        raise AssertionError('all-empty witness section passed')


class ShortReads(io.BytesIO):
    def read(self, size):
        return super().read(min(7, size))


def cs_width(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    return 5 if n <= 0xffffffff else 9


def measure(name, tx):
    raw = bytes.fromhex(tx['hex'])
    weight = tx['weight']
    assert len(raw) == tx['size']
    selected = [v['n'] for v in reversed(tx['vout'])]
    oracle = {v['n']: (int(v['value'] * 100_000_000), v['scriptPubKey']['hex']) for v in tx['vout']}
    stacks = [i.get('txinwitness', []) for i in tx['vin']]
    populated = sum(bool(s) for s in stacks)
    witness_bytes = 0
    if populated:
        for stack in stacks:
            witness_bytes += cs_width(len(stack))
            for item in stack:
                size = len(bytes.fromhex(item))
                witness_bytes += cs_width(size) + size
    stripped = len(raw) - witness_bytes - (2 if populated else 0)
    assert weight == len(raw) + 3 * stripped
    assert (weight + 3) // 4 == tx['vsize']
    if name == 'mixed':
        assert 0 < populated < len(stacks)
    elif name == 'legacy':
        assert populated == 0
    else:
        assert populated == len(stacks)

    refusals = {}
    for method in ('early', 'late'):
        late = method == 'late'
        for limit in (weight, BLOCK_WEIGHT):
            frame = Frame(ShortReads(raw), len(raw))
            records, computed, output_end, observed = recover(frame, tx['txid'], selected, limit, late_control=late)
            assert (records, computed, observed, frame.used) == (oracle, weight, populated, len(raw))
            assert len(raw) - output_end == witness_bytes + 4
        frame = Frame(ShortReads(raw), len(raw))
        try:
            recover(frame, tx['txid'], selected, weight - 1, late_control=late)
        except WeightLimit as exc:
            assert exc.args == (weight,)
            refusals[method] = frame.used
        else:
            raise AssertionError('one-WU-below cap accepted')
    assert refusals == {'early': len(raw) - witness_bytes - 4, 'late': len(raw)}
    wrong_id = ('0' if tx['txid'][0] != '0' else '1') + tx['txid'][1:]
    try:
        recover(Frame(io.BytesIO(raw), len(raw)), wrong_id, selected)
    except ValueError as exc:
        assert str(exc) == 'funding txid'
    else:
        raise AssertionError('incorrect funding identity passed')
    return {'layout': name, 'txid': tx['txid'], 'wtxid': tx['hash'], 'blockhash': tx['blockhash'],
            'inputs': len(stacks), 'populated_witness_stacks': populated, 'selected_outputs': len(selected),
            'frame_bytes': len(raw), 'stripped_bytes': stripped, 'witness_stack_bytes': witness_bytes,
            'core_weight_wu': weight, 'trial_refusal_cap_wu': weight - 1,
            'consumed_before_refusal_bytes': refusals, 'unread_frame_bytes': len(raw) - refusals['early']}


def binaries():
    for directory in (None, Path('/workspace/sitoshi/bitcoin-28.0/bin'), Path('/opt/bitcoin/bin')):
        pair = [shutil.which(tool, path=str(directory) if directory else None) for tool in ('bitcoind', 'bitcoin-cli')]
        if all(pair):
            return pair
    raise RuntimeError('bitcoind and bitcoin-cli are required')


def run_regtest():
    daemon, cli = binaries()
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-preflight-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        process = subprocess.Popen([daemon, *opts, '-listen=0', '-discover=0', '-dnsseed=0', '-fallbackfee=0.0002'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=False, wait=False):
            cmd = [cli, *opts]
            if wait:
                cmd += ['-rpcwait', '-rpcwaittimeout=45']
            if wallet:
                cmd.append('-rpcwallet=funding')
            encoded = [a if isinstance(a, str) else json.dumps(a) for a in args]
            result = subprocess.run([*cmd, method, *encoded], text=True, capture_output=True, timeout=55)
            if result.returncode:
                raise RuntimeError(method + ' failed: ' + result.stderr.strip())
            raw = result.stdout.strip()
            try:
                return json.loads(raw, parse_float=Decimal)
            except json.JSONDecodeError:
                return raw

        try:
            network = rpc('getnetworkinfo', wait=True)
            rpc('createwallet', 'funding')

            def addr(kind):
                return rpc('getnewaddress', '', kind, wallet=True)

            miner = addr('bech32')
            rpc('generatetoaddress', 101, miner)
            layouts = {'legacy': ['legacy'], 'segwit_v0': ['bech32'], 'taproot': ['bech32m'],
                       'mixed': ['legacy', 'bech32', 'bech32m'] * 4}
            deposit = {name: [addr(kind) for kind in kinds] for name, kinds in layouts.items()}
            payouts = {a: '0.01000000' for group in deposit.values() for a in group}
            funding_id = rpc('sendmany', '', payouts, wallet=True)
            block = rpc('generatetoaddress', 1, miner)[0]
            funding = rpc('getrawtransaction', funding_id, True, block)
            positions = {o['scriptPubKey'].get('address'): o['n'] for o in funding['vout']}
            spends = {}
            for name, group in deposit.items():
                inputs = [{'txid': funding_id, 'vout': positions[a]} for a in group]
                total_sat = len(inputs) * 1_000_000 - 10_000
                halves = (total_sat // 2, total_sat - total_sat // 2)
                outputs = [{addr('bech32m'): format(Decimal(sat).scaleb(-8), '.8f')} for sat in halves]
                unsigned = rpc('createrawtransaction', inputs, outputs)
                signed = rpc('signrawtransactionwithwallet', unsigned, wallet=True)
                assert signed['complete']
                spends[name] = rpc('sendrawtransaction', signed['hex'])
            block = rpc('generatetoaddress', 1, miner)[0]
            rows = [measure(name, rpc('getrawtransaction', txid, True, block)) for name, txid in spends.items()]
            return network['subversion'], rows
        finally:
            if process.poll() is None:
                try:
                    rpc('stop')
                    process.wait(timeout=20)
                except (RuntimeError, subprocess.SubprocessError):
                    process.kill()
                    process.wait()


def main():
    witness_controls()
    core, rows = run_regtest()
    report = {'schema': 'sitoshi/sweep-funding-weight-preflight/1', 'result': 'PASS', 'core': core,
              'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Standalone framed wallet reader. Refusal trials use mined bytes and an artificial cap one WU below Core weight. Counts measure parser consumption from the supplied frame. Network traffic and full script validation are outside the measurement.',
              'rows': rows}
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, encoding='utf-8', delete=False) as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
        staged = out.name
    try:
        assert json.loads(Path(staged).read_text()) == report
        os.replace(staged, DATA)
    finally:
        Path(staged).unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': core, 'dataset': str(DATA.relative_to(ROOT)), 'rows': rows}))


if __name__ == '__main__':
    main()
