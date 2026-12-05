"""Measure stock Core admission for lossless encodings of the verified Turn 454 proof."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import zlib
from decimal import Decimal
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
TRIAL = Path('implementation/crypto/stark_proof_backreference_trial.py')
DATASET = ROOT / 'benchmarks/stark_two_stage_relay.json'
RAW_HASH = 'e4f9d1bba4aa022db03f4a241a944f614aeac2e980d938ea15590d2b3bfb075e'
REF_HASH = 'abf5122b071efce3670e787cf2165f2703ab61fd44c034b0f92c603748f29467'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def require(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def sha(data):
    return hashlib.sha256(data).digest()


def proof_wires(scratch):
    # The archived trial publishes digests. Retain the exact buffers it hashes,
    # run its own checks to completion, and keep its output files in scratch.
    impl = scratch / 'implementation'
    shutil.copytree(ROOT / 'implementation', impl, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copytree(ROOT / 'benchmarks', scratch / 'benchmarks')
    for name in ('specs', 'site'):
        if (ROOT / name).is_dir():
            (scratch / name).symlink_to(ROOT / name, target_is_directory=True)
    wanted = {578212: RAW_HASH, 431631: REF_HASH}
    found = {}
    original = hashlib.sha256

    def retain(data=b'', *args, **kwargs):
        digest = original(data, *args, **kwargs)
        if len(data) in wanted and digest.hexdigest() == wanted[len(data)]:
            found[digest.hexdigest()] = bytes(data)
        return digest

    with contextlib.chdir(scratch), contextlib.redirect_stdout(io.StringIO()), patch.object(hashlib, 'sha256', retain):
        try:
            runpy.run_path(str(scratch / TRIAL), run_name='__main__')
        except SystemExit as exc:
            require(exc.code in (None, 0), f'upstream trial exited {exc.code}')
    require(set(found) == set(wanted.values()), 'upstream trial did not emit the two archived proof identities')
    return found[RAW_HASH], found[REF_HASH]


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def push(data):
    n = len(data)
    require(0 < n <= 520, 'fixture chunk outside script element range')
    if n <= 75:
        return bytes([n]) + data
    if n <= 255:
        return b'\x4c' + bytes([n]) + data
    return b'\x4d' + struct.pack('<H', n) + data


def tagged(tag, data):
    prefix = sha(tag.encode())
    return sha(prefix + prefix + data)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    xx = (slope*slope - x - u) % P
    return xx, (slope*(x-xx) - y) % P


def carrier(payload):
    chunks = (payload[i:i+520] for i in range(0, len(payload), 520))
    script = b'\x00\x63' + b''.join(push(chunk) for chunk in chunks) + b'\x68\x51'
    internal = G[0].to_bytes(32, 'big')
    leaf = tagged('TapLeaf', b'\xc0' + field(script))
    k = int.from_bytes(tagged('TapTweak', internal + leaf), 'big')
    require(k < N, 'invalid taproot tweak')
    point, term = G, G
    while k:
        if k & 1:
            point = add(point, term)
        term = add(term, term)
        k >>= 1
    require(point is not None, 'invalid output point')
    program = b'\x51\x20' + point[0].to_bytes(32, 'big')
    control = bytes([0xc0 | (point[1] & 1)]) + internal
    return program, b'\x02' + field(script) + field(control)


def transaction(inputs, output_script, output_sat):
    vin = b''.join(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00\xff\xff\xff\xff' for txid, index, _, _ in inputs)
    body = compact(len(inputs)) + vin + b'\x01' + struct.pack('<Q', output_sat) + field(output_script)
    version, locktime = struct.pack('<I', 2), bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + b''.join(item[3] for item in inputs) + locktime
    return full, 3 * len(stripped) + len(full)


def executable(name, sibling=None):
    path = os.environ.get(name.upper().replace('-', '_')) or shutil.which(name)
    if not path and sibling:
        path = str(Path(sibling).with_name(name))
    require(path and os.access(path, os.X_OK), f'missing executable {name}')
    return path


@contextlib.contextmanager
def regtest(datadir):
    daemon = executable('bitcoind')
    cli = executable('bitcoin-cli', daemon)
    datadir.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
    node = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-disablewallet=1', '-acceptnonstdtxn=0', '-minrelaytxfee=0.00001000', '-printtoconsole=0'])

    def rpc(method, *params):
        # Large transaction hex exceeds the Linux per-argument limit.
        lines = [v if isinstance(v, str) else json.dumps(v, separators=(',', ':')) for v in params]
        result = subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=45', '-stdin', method], input='\n'.join(lines) + ('\n' if lines else ''), capture_output=True, text=True, timeout=90)
        require(result.returncode == 0, f'{method}: {result.stderr[:800]}')
        return json.loads(result.stdout, parse_float=Decimal)

    try:
        require(rpc('getblockchaininfo')['chain'] == 'regtest', 'unexpected chain')
        yield rpc
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=30)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def fund(rpc, program, witness):
    address = rpc('decodescript', program.hex())['address']
    block_hash, = rpc('generatetoaddress', 1, address)
    coinbase = rpc('getblock', block_hash, 2)['tx'][0]
    out, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == program.hex()]
    return coinbase['txid'], out['n'], int(out['value'] * 100000000), witness


def evaluate(rpc, wires):
    destination = b'\x51\x20' + G[0].to_bytes(32, 'big')
    common = fund(rpc, *carrier(b''))
    first = {name: fund(rpc, *carrier(wire)) for name, wire in wires.items()}
    rpc('generatetoaddress', 100, rpc('decodescript', destination.hex())['address'])
    rows = {}
    for name, wire in wires.items():
        inputs = [first[name], common]
        value = sum(v[2] for v in inputs)
        _, weight = transaction(inputs, destination, value)
        vsize = (weight + 3) // 4
        fee = 2 * vsize
        raw, final_weight = transaction(inputs, destination, value - fee)
        decoded = rpc('decoderawtransaction', raw.hex())
        require((final_weight, weight, vsize) == (decoded['weight'], decoded['weight'], decoded['vsize']), name + ' weight mismatch')
        verdict, = rpc('testmempoolaccept', [raw.hex()])
        allowed = verdict['allowed']
        reason = verdict.get('reject-reason')
        require(verdict['txid'] == decoded['txid'], name + ' RPC transaction mismatch')
        require(allowed == (weight <= 400000), (name, weight, reason))
        if allowed:
            require(verdict['fees']['base'] * 100000000 == fee, name + ' fee mismatch')
        else:
            require(reason == 'tx-size', (name, reason))
        rows[name] = dict(payload_bytes=len(wire), payload_sha256=sha(wire).hex(), transaction_bytes=len(raw), weight_wu=weight, vsize=vsize, fee_sat=fee, allowed=allowed, reject_reason=reason, txid=decoded['txid'], wtxid=decoded['hash'])
    require(rows['empty']['allowed'], 'empty control refused')
    require(all(not rows[n]['allowed'] for n in ('raw', 'backreferences')), 'archived oversize controls admitted')
    return rows


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-stark-relay-') as dirname:
        tmp = Path(dirname)
        raw, refs = proof_wires(tmp)
        wires = {'empty': b'', 'raw': raw, 'backreferences': refs}
        for name, source in [('deflate_raw', raw), ('deflate_backreferences', refs)]:
            encoded = zlib.compress(source, level=9)
            require(zlib.decompress(encoded) == source, name + ' round trip')
            wires[name] = encoded
        with regtest(tmp / 'node') as rpc:
            version = rpc('getnetworkinfo')['version']
            rows = evaluate(rpc, wires)
    result = dict(schema='sitoshi/regtest/stark-two-stage-relay/1', core_version=version, zlib_runtime=zlib.ZLIB_RUNTIME_VERSION, compressor='zlib-wrapped DEFLATE level 9', upstream_sha256=sha((ROOT / TRIAL).read_bytes()).hex(), source_sha256=sha(Path(__file__).read_bytes()).hex(), rows=rows, archived_turn392_proof_limits_bytes={'standard_relay': 399279, 'tree_sweep_weight_parity': 3769}, scope='One archived HORS/FRI proof. Two mature coinbase inputs, one output, 520-byte script pushes and standard transaction policy. Core checks the Taproot openings and transaction admission. Proof verification belongs to the upstream prototype. Turn 392 used a different carrier.')
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as f:
        temp = Path(f.name)
        json.dump(result, f, sort_keys=True, indent=2)
        f.write('\n')
    try:
        require(json.loads(temp.read_text()) == result, 'dataset round trip')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(DATASET.read_bytes()).hex(), 'core_version': version, 'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()
