"""Measure Core 28 PSBT transport for ordinary native 2-of-2 P2WSH sweep inputs."""
import base64
import hashlib
import io
import json
import os
import socket
import struct
import subprocess
import tempfile
import time
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_psbt_witness_script_transport.json'
VERIFY = 'python3 implementation/regtest/sweep_psbt_witness_script_transport.py'
VALUE = 10_000_000
UTXO = b'\x01'
WSCRIPT = b'\x05'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rpc(port, cookie, path, method, *params):
    token = base64.b64encode(cookie.read_bytes().strip()).decode()
    body = json.dumps({'id': 1, 'method': method, 'params': list(params)}).encode()
    request = Request(f'http://127.0.0.1:{port}/{path}', data=body,
                      headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
    try:
        with urlopen(request, timeout=60) as response:
            result = json.load(response, parse_float=Decimal)
    except HTTPError as exc:
        raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
    require(result['error'] is None, f'{method}: {result["error"]}')
    return result['result']


@contextmanager
def node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-script-transport-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(directory) / 'regtest' / '.cookie'
        binary = os.environ.get('BITCOIND') or 'bitcoind'
        with open(Path(directory) / 'startup.log', 'w+b') as log:
            proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
                                     '-fallbackfee=0.0002', '-printtoconsole=1',
                                     f'-datadir={directory}', f'-rpcport={port}'], stdout=log, stderr=log)
            def call(method, *args):
                return rpc(port, cookie, '', method, *args)
            def wallet(method, *args):
                return rpc(port, cookie, 'wallet/bench', method, *args)
            try:
                deadline = time.monotonic() + 60
                while True:
                    if proc.poll() is not None or time.monotonic() > deadline:
                        log.seek(0)
                        raise RuntimeError(log.read().decode(errors='replace')[-3000:])
                    try:
                        call('getblockchaininfo')
                        break
                    except (FileNotFoundError, URLError, RuntimeError):
                        time.sleep(0.15)
                call('createwallet', 'bench')
                yield call, wallet
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def take(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'truncated PSBT')
    return data


def size(stream):
    marker = take(stream, 1)[0]
    if marker < 253:
        return marker
    tail = take(stream, {253: 2, 254: 4, 255: 8}[marker])
    n = int.from_bytes(tail, 'little')
    require(compact(n) == bytes([marker]) + tail, 'noncanonical CompactSize')
    return n


def field(blob):
    return compact(len(blob)) + blob


def maps(encoded, inputs):
    stream = io.BytesIO(base64.b64decode(encoded, validate=True))
    require(take(stream, 5) == b'psbt\xff', 'wrong PSBT magic')
    result = []
    for _ in range(inputs + 2):  # global map, input maps, one output map
        entries = {}
        while (length := size(stream)):
            key = take(stream, length)
            require(key not in entries, 'duplicate PSBT key')
            entries[key] = take(stream, size(stream))
        result.append(entries)
    require(not stream.read(), 'unexpected PSBT map')
    return result


def serialize(records):
    parts = [b'psbt\xff']
    for entries in records:
        parts.extend(field(k) + field(v) for k, v in entries.items())
        parts.append(b'\x00')
    return b''.join(parts)


@dataclass(frozen=True)
class Coin:
    txid: str
    vout: int
    program: bytes
    script: bytes | None

    def txout(self):
        return struct.pack('<Q', VALUE) + field(self.program)


def descriptor(call, wallet):
    keys = []
    for _ in range(2):
        address = wallet('getnewaddress', '', 'bech32')
        keys.append(bytes.fromhex(wallet('getaddressinfo', address)['pubkey']))
    keys.sort()
    body = 'wsh(sortedmulti(2,' + ','.join(k.hex() for k in keys) + '))'
    desc = call('getdescriptorinfo', body)['descriptor']
    script = b'\x52' + b''.join(b'\x21' + k for k in keys) + b'\x52\xae'
    return desc, call('deriveaddresses', desc)[0], script


def fund(call, wallet, address, script):
    txid = wallet('sendtoaddress', address, '0.10000000')
    tx = call('decoderawtransaction', wallet('gettransaction', txid)['hex'])
    output, = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == address]
    program = bytes.fromhex(output['scriptPubKey']['hex'])
    if script is not None:
        require(program == b'\x00\x20' + hashlib.sha256(script).digest(), 'descriptor commitment differs')
    else:
        require(len(program) == 34 and program[:2] == b'\x51\x20', 'expected native P2TR')
    return Coin(txid, output['n'], program, script)


def inspect(records, coins):
    states = []
    for entries, coin in zip(records[1:-1], coins, strict=True):
        if UTXO not in entries:
            states.append('missing_prevout')
        elif entries[UTXO] != coin.txout():
            states.append('wrong_prevout')
        elif coin.script is None:
            states.append('taproot')
        elif WSCRIPT not in entries:
            states.append('missing_script')
        elif b'\x00\x20' + hashlib.sha256(entries[WSCRIPT]).digest() != coin.program:
            states.append('wrong_script')
        else:
            states.append('authenticated_script')
    return states


def metrics(records, coins):
    states = inspect(records, coins)
    entries = records[1:-1]
    scripts = [m[WSCRIPT] for m in entries if WSCRIPT in m]
    stripped = [records[0], *[{k: v for k, v in m.items() if k != WSCRIPT} for m in entries], records[-1]]
    delta = len(serialize(records)) - len(serialize(stripped))
    require(delta == sum(len(field(WSCRIPT)) + len(field(s)) for s in scripts), 'field-byte readback')
    return {'psbt_bytes': len(serialize(records)), 'input_states': dict(Counter(states)),
            'witness_script_field_bytes': delta, 'script_fields': len(scripts),
            'distinct_script_values': len(set(scripts)),
            'complete_for_fixture_sigop_count': all(s in ('taproot', 'authenticated_script') for s in states)}


def run(call, wallet):
    network = call('getnetworkinfo')
    require(280000 <= network['version'] < 290000, 'requires Bitcoin Core 28.x')
    miner = wallet('getnewaddress', '', 'bech32m')
    call('generatetoaddress', 101, miner)
    templates = [descriptor(call, wallet) for _ in range(4)]
    tap = fund(call, wallet, wallet('getnewaddress', '', 'bech32m'), None)
    repeated = [fund(call, wallet, *templates[0][1:]) for _ in range(4)]
    separate = [fund(call, wallet, *template[1:]) for template in templates[1:]]
    call('generatetoaddress', 1, miner)
    for coin in [tap, *repeated, *separate]:
        live = call('gettxout', coin.txid, coin.vout)
        require(live and live['confirmations'] >= 1 and live['value'] * 100_000_000 == VALUE
                and bytes.fromhex(live['scriptPubKey']['hex']) == coin.program, 'funding receipt mismatch')
    layouts = {'taproot_control': [tap], 'one_script': [tap, repeated[0]],
               'repeated_script': [tap, *repeated], 'distinct_scripts': [tap, repeated[0], *separate]}
    coverage = {'none': [], 'first_descriptor': [templates[0][0]], 'all_descriptors': [t[0] for t in templates]}
    rows, controls = [], []
    for layout, coins in layouts.items():
        refs = [{'txid': c.txid, 'vout': c.vout} for c in coins]
        amount = Decimal(VALUE * len(coins) - 10000) / 100_000_000
        unsigned = call('createpsbt', refs, {miner: format(amount, '.8f')})
        decoded = call('decodepsbt', unsigned)['tx']
        require([(i['txid'], i['vout']) for i in decoded['vin']] == [(c.txid, c.vout) for c in coins], 'input order')
        original = maps(unsigned, len(coins))
        for setup, descriptors in coverage.items():
            updated = call('utxoupdatepsbt', unsigned, descriptors)
            records = maps(updated, len(coins))
            require(records[0][b'\x00'] == original[0][b'\x00'], 'updater changed unsigned transaction')
            require(serialize(records) == base64.b64decode(updated), 'PSBT wire round trip')
            states = inspect(records, coins)
            require('wrong_prevout' not in states and 'wrong_script' not in states, 'Core supplied inconsistent metadata')
            rows.append({'layout': layout, 'descriptors': setup, **metrics(records, coins)})
        for entries, coin in zip(original[1:-1], coins, strict=True):
            entries[UTXO] = coin.txout()
            if coin.script is not None:
                entries[WSCRIPT] = coin.script
        encoded = base64.b64encode(serialize(original)).decode()
        decoded_inputs = call('decodepsbt', encoded)['inputs']
        for entry, coin in zip(decoded_inputs, coins, strict=True):
            if coin.script is not None:
                require(entry['witness_script']['hex'] == coin.script.hex(), 'Core script field readback')
        positive = metrics(original, coins)
        require(positive['complete_for_fixture_sigop_count'] and positive['script_fields'] == len(coins) - 1,
                'complete fixture should qualify')
        negative = []
        if len(coins) > 1:
            for reason, key, value in [('missing_script', WSCRIPT, None), ('wrong_script', WSCRIPT, templates[1][2]),
                                       ('wrong_prevout', UTXO, struct.pack('<Q', VALUE + 1) + field(coins[1].program))]:
                changed = [m.copy() for m in original]
                if value is None:
                    del changed[2][key]
                else:
                    changed[2][key] = value
                observed = inspect(changed, coins)
                require(observed[1] == reason and not metrics(changed, coins)['complete_for_fixture_sigop_count'], reason)
                negative.append(reason)
        controls.append({'layout': layout, 'complete_fixture': positive, 'withheld_controls': negative})
    return {'schema': 'sitoshi/psbt-witness-script-transport/1', 'core': network['subversion'],
            'core_version': network['version'], 'verify_cmd': VERIFY, 'observations': rows, 'controls': controls,
            'scope': 'Unsigned PSBT v0. Confirmed native P2TR key-path fixture and native 2-of-2 P2WSH. Measures script availability and transport. Fee admission and other spending templates are outside this measurement.'}


def main():
    with node() as (call, wallet):
        report = run(call, wallet)
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        json.dump(report, output, indent=2, sort_keys=True)
        output.write('\n')
        temp_path = output.name
    os.replace(temp_path, DATASET)
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'observations': report['observations']}))


if __name__ == '__main__':
    main()
