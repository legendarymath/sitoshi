"""Recover the frozen R5.3 witness with Core's BIP174 decoder in a fresh process."""
import base64
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import socket
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
GATE = ROOT / 'specs/drafts/sit_bip_0102_v04_r53_freeze.py'
DATA = ROOT / 'benchmarks/sweep_r53_final_psbt_recovery.json'
MAGIC = b'psbt\xff'
VERIFY = 'python3 implementation/regtest/sweep_r53_final_psbt_recovery.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def core_id(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([prefix]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def sized(data):
    return compact(len(data)) + data


def take(stream, count):
    data = stream.read(count)
    require(len(data) == count, 'truncated PSBT')
    return data


def read_size(stream):
    first = take(stream, 1)[0]
    if first < 253:
        return first
    tail = take(stream, {253: 2, 254: 4, 255: 8}[first])
    value = int.from_bytes(tail, 'little')
    require(compact(value) == bytes([first]) + tail, 'noncanonical CompactSize')
    return value


def unsigned_global(blob):
    # The benchmark writes one global unsigned transaction and no global metadata.
    stream = io.BytesIO(blob)
    require(take(stream, 5) == MAGIC and take(stream, 2) == b'\x01\x00', 'expected PSBT v0 unsigned transaction')
    size = read_size(stream)
    require(10 <= size <= len(blob), 'invalid unsigned transaction size')
    raw = take(stream, size)
    require(take(stream, 1) == b'\x00', 'unexpected global map entry')
    return raw, stream.tell()


def walk_dicts(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk_dicts(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk_dicts(child)


def gate_fixture():
    # The frozen gate prints IDs. Observe complete SegWit preimages at its hash
    # boundary and select only the one identified by its successful restore row.
    original = hashlib.sha256
    candidates = {}

    def observe(data=b'', *args, **kwargs):
        result = original(data, *args, **kwargs)
        if 8 < len(data) <= 6388 and data[4:7] == b'\x00\x01\x0d':
            digest = original(result.digest()).digest()
            candidates[digest[::-1].hex()] = bytes(data)
        return result

    output = io.StringIO()
    paths = [str(GATE.parent), str(ROOT), *sys.path]
    with patch.object(sys, 'path', paths), patch.object(sys, 'argv', [str(GATE)]), contextlib.redirect_stdout(output), patch.object(hashlib, 'sha256', observe):
        try:
            runpy.run_path(str(GATE), run_name='__main__')
        except SystemExit as exc:
            if exc.code not in (None, 0):
                raise
    log = output.getvalue()
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^\{', log):
        try:
            report, _ = decoder.raw_decode(log[start.start():])
        except json.JSONDecodeError:
            continue
        for row in walk_dicts(report):
            if row.get('identical_bytes') is not True or row.get('inputs') != 13:
                continue
            if not all(isinstance(row.get(k), str) and re.fullmatch('[0-9a-fA-F]{64}', row[k]) for k in ('wtxid', 'txid')):
                continue
            witness_id = bytes.fromhex(row['wtxid'])
            base_id = bytes.fromhex(row['txid'])
            for order in (1, -1):
                lookup = witness_id[::order].hex()
                if lookup in candidates:
                    return candidates[lookup], base_id[::order].hex(), lookup
    raise RuntimeError('No complete SegWit transaction matched the frozen gate restore receipt. Gate tail: ' + log[-450:])


def rpc(directory, port, method, *args):
    command = ['bitcoin-cli', '-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port), '-rpcwait', '-rpcwaittimeout=20', '-rpcclienttimeout=20', method, *args]
    return subprocess.run(command, check=True, capture_output=True, text=True, timeout=45).stdout.strip()


@contextlib.contextmanager
def core(directory):
    directory.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    command = ['bitcoind', '-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port), '-rpcbind=127.0.0.1', '-server=1', '-listen=0', '-connect=0', '-disablewallet=1', '-printtoconsole=0']
    with (directory / 'startup.log').open('wb') as log:
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
        try:
            rpc(directory, port, 'getblockchaininfo')
            yield port
        finally:
            if process.poll() is None:
                process.terminate()
            try:
                process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def serialize_stack(stack):
    return compact(len(stack)) + b''.join(sized(bytes.fromhex(item)) for item in stack)


def final_psbt(header, stacks, output_count):
    maps = []
    for stack in stacks:
        field = b'\x01\x08' + sized(serialize_stack(stack)) if stack else b''
        maps.append(field + b'\x00')
    return header + b''.join(maps) + bytes(output_count)


class BackupRefusal(Exception):
    pass


def restore(directory, port, backup, expected_txid, expected_wtxid):
    blob = Path(backup).read_bytes()
    base, _ = unsigned_global(blob)
    require(core_id(base) == expected_txid, 'unsigned transaction identity mismatch')
    decoded = json.loads(rpc(directory, port, 'decodepsbt', base64.b64encode(blob).decode('ascii')))
    require(decoded['tx']['txid'] == expected_txid, 'Core unsigned transaction identity mismatch')
    stacks = [entry.get('final_scriptwitness', []) for entry in decoded['inputs']]
    require(len(stacks) == len(decoded['tx']['vin']), 'input count mismatch')
    if not any(stacks):
        raise BackupRefusal('missing final witness')
    raw = base[:4] + b'\x00\x01' + base[4:-4] + b''.join(map(serialize_stack, stacks)) + base[-4:]
    if core_id(raw) != expected_wtxid:
        raise BackupRefusal('witness identity mismatch')
    sys.stdout.buffer.write(raw)


def benchmark(work):
    raw, txid, wtxid = gate_fixture()
    node = work / 'node'
    with core(node) as port:
        version = json.loads(rpc(node, port, 'getnetworkinfo'))['version']
        tx = json.loads(rpc(node, port, 'decoderawtransaction', raw.hex(), 'true'))
        require((tx['txid'], tx['hash']) == (txid, wtxid), 'Core disagrees with the restore receipt')
        require(len(tx['vin']) == 13 and tx['weight'] == 6388 and tx['size'] == len(raw), 'unexpected frozen fixture')
        unsigned = base64.b64decode(rpc(node, port, 'converttopsbt', raw.hex(), 'true', 'true'), validate=True)
        base, end = unsigned_global(unsigned)
        nin, nout = len(tx['vin']), len(tx['vout'])
        require(unsigned[end:] == bytes(nin + nout), 'Core conversion retained additional fields')
        require(core_id(base) == txid and 3 * len(base) + len(raw) == tx['weight'], 'stripped bytes or weight disagree')
        stacks = [item.get('txinwitness', []) for item in tx['vin']]
        backup = final_psbt(unsigned[:end], stacks, nout)
        changed = [stack.copy() for stack in stacks]
        length, i, j = max((len(item), i, j) for i, stack in enumerate(changed) for j, item in enumerate(stack))
        require(length > 0, 'missing witness item for storage control')
        item = bytearray.fromhex(changed[i][j])
        item[-1] ^= 1
        changed[i][j] = item.hex()
        corrupted = final_psbt(unsigned[:end], changed, nout)
        rows = {}
        for name, blob, refusal in [('finalized', backup, None), ('unsigned_conversion', unsigned, 'missing final witness'), ('changed_witness_byte', corrupted, 'witness identity mismatch')]:
            path = work / (name + '.psbt')
            path.write_bytes(blob)
            command = [sys.executable, str(Path(__file__).resolve()), 'restore', str(node), str(port), str(path), txid, wtxid]
            result = subprocess.run(command, capture_output=True, timeout=60)
            detail = result.stderr.decode(errors='replace').strip()
            if refusal is None:
                require(result.returncode == 0 and result.stdout == raw, 'exact recovery failed: ' + detail)
            else:
                require(result.returncode == 3 and detail == refusal and not result.stdout, 'unexpected control outcome: ' + name + ' ' + detail)
            rows[name] = {'binary_psbt_bytes': len(blob), 'released_bytes': len(result.stdout), 'outcome': refusal or 'exact signed bytes recovered'}
    return {'schema': 'sitoshi/r53-final-psbt-recovery/1', 'verify_cmd': VERIFY, 'gate_source_sha256': hashlib.sha256(GATE.read_bytes()).hexdigest(), 'core_version': version, 'txid': txid, 'wtxid': wtxid, 'inputs': nin, 'outputs': nout, 'weight_wu': tx['weight'], 'stripped_bytes': len(base), 'signed_bytes': len(raw), 'final_psbt_overhead_vs_signed_bytes': len(backup) - len(raw), 'cases': rows, 'scope': 'Frozen gate software fixture. Core decodes transaction and PSBT fields. Recovery assumes an independently retained witness ID. Fee authorization, archive-before-release ordering, and hardware power loss require separate evidence.'}


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'restore':
        try:
            restore(*sys.argv[2:])
        except BackupRefusal as exc:
            print(str(exc), file=sys.stderr)
            return 3
        return 0
    with tempfile.TemporaryDirectory(prefix='sitoshi-r53-psbt-') as tmp:
        report = benchmark(Path(tmp))
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, suffix='.tmp', delete=False) as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATA)
    print(json.dumps({'dataset': str(DATA.relative_to(ROOT)), **report}, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
