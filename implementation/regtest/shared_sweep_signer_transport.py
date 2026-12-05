"""Measure full-parent PSBT transport for a four-input SIT-BIP-0103 signer."""
import base64
import hashlib
import io
import json
import os
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'shared_sweep_signer_transport.json'
PSBT = b'psbt\xff'
PACKAGE = b'STP\x01'
DEPOSIT = 1_000_000
SWEEP_FEE = 1_000
SAT = Decimal(100_000_000)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def take(stream, n):
    if n > stream.getbuffer().nbytes - stream.tell():
        raise ValueError('truncated field')
    return stream.read(n)


def number(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    width = {253: 2, 254: 4, 255: 8}[tag]
    raw = take(stream, width)
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([tag]) + raw, 'nonminimal CompactSize')
    return value


def field(data):
    return compact(len(data)) + data


def read_field(stream):
    return take(stream, number(stream))


def maps(raw):
    stream = io.BytesIO(raw)
    require(take(stream, len(PSBT)) == PSBT, 'bad PSBT magic')
    result = []
    while stream.tell() < len(raw):
        entries = {}
        while True:
            key = read_field(stream)
            if not key:
                break
            require(key not in entries, 'duplicate PSBT key')
            entries[key] = read_field(stream)
        result.append(entries)
    require(result and b'\x00' in result[0], 'missing v0 unsigned transaction')
    return result


def encode(scopes):
    # Both transports use the same deterministic PSBT map order.
    body = bytearray(PSBT)
    for scope in scopes:
        for key, value in sorted(scope.items()):
            body.extend(field(key) + field(value))
        body.append(0)
    return bytes(body)


def b64(raw):
    return base64.b64encode(raw).decode('ascii')


def btc(sat):
    return format(Decimal(sat) / SAT, '.8f')


def sats(value):
    amount = Decimal(value) * SAT
    require(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


@contextmanager
def node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-') as directory:
        datadir = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['bitcoind', '-regtest', '-server=1', '-listen=0', '-networkactive=0',
                '-dnsseed=0', '-fallbackfee=0', '-printtoconsole=0',
                f'-rpcport={port}', f'-datadir={datadir}']
        proc = subprocess.Popen(args)
        cookie = datadir / 'regtest' / '.cookie'

        def rpc(method, *args, wallet=None, **named):
            require(not (args and named), 'mixed RPC argument styles')
            endpoint = f'http://127.0.0.1:{port}/' + ('wallet/' + wallet if wallet else '')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method,
                               'params': named if named else list(args)}).encode()
            req = Request(endpoint, body, {'Authorization': 'Basic ' + b64(cookie.read_bytes().strip()),
                                           'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=30) as response:
                    reply = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(method + ' ' + exc.read().decode()) from exc
            if reply.get('error'):
                raise RuntimeError(method + ' ' + str(reply['error']))
            return reply['result']

        try:
            deadline = time.monotonic() + 30
            while True:
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def shape(rpc, scopes):
    tx = rpc('decoderawtransaction', scopes[0][b'\x00'].hex(), False)
    require(len(scopes) == 1 + len(tx['vin']) + len(tx['vout']), 'incorrect PSBT map count')
    return tx, scopes[1:1 + len(tx['vin'])]


def pack(rpc, baseline):
    scopes = maps(baseline)
    require(encode(scopes) == baseline, 'fixture needs canonical PSBT map order')
    tx, inputs = shape(rpc, scopes)
    parents = {}
    for vin, scope in zip(tx['vin'], inputs):
        raw = scope.pop(b'\x00')
        require(parents.setdefault(vin['txid'], raw) == raw, 'inconsistent parent bytes')
    skeleton = encode(scopes)
    records = [field(raw) for raw in parents.values()]
    packet = PACKAGE + field(skeleton) + compact(len(records)) + b''.join(records)
    return packet, skeleton, list(parents.values())


def unpack(rpc, packet):
    stream = io.BytesIO(packet)
    require(take(stream, len(PACKAGE)) == PACKAGE, 'bad package version')
    scopes = maps(read_field(stream))
    tx, inputs = shape(rpc, scopes)
    parent_ids = list(dict.fromkeys(vin['txid'] for vin in tx['vin']))
    require(number(stream) == len(parent_ids), 'wrong parent count')
    parents = {}
    for expected in parent_ids:
        raw = read_field(stream)
        decoded = rpc('decoderawtransaction', raw.hex())
        require(decoded['txid'] == expected, 'funding txid mismatch')
        parents[expected] = raw, decoded['vout']
    require(stream.read(1) == b'', 'trailing package data')
    reviewed = []
    for vin, scope in zip(tx['vin'], inputs):
        require(b'\x00' not in scope, 'parent repeated in skeleton')
        raw, outputs = parents[vin['txid']]
        index = vin['vout']
        require(0 <= index < len(outputs), 'missing funding output')
        prev = outputs[index]
        value = sats(prev['value'])
        script = bytes.fromhex(prev['scriptPubKey']['hex'])
        if b'\x01' in scope:
            require(scope[b'\x01'] == value.to_bytes(8, 'little') + field(script), 'witness UTXO mismatch')
        reviewed.append((vin['txid'], index, value, script.hex()))
        scope[b'\x00'] = raw
    return encode(scopes), tx, reviewed


def rejected(rpc, packet, reason):
    try:
        unpack(rpc, packet)
    except ValueError as exc:
        require(str(exc) == reason, f'unexpected rejection: {exc}')
        return
    raise ValueError('accepted control: ' + reason)


def run_layout(rpc, miner, group_size):
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet='signer') for _ in range(4)]
    scripts = {a: rpc('getaddressinfo', a, wallet='signer')['scriptPubKey'] for a in addresses}
    parents = {}
    expected = []
    for first in range(0, len(addresses), group_size):
        group = addresses[first:first + group_size]
        txid = rpc('sendmany', wallet='funder', dummy='', amounts={a: btc(DEPOSIT) for a in group}, fee_rate=2)
        parent = bytes.fromhex(rpc('gettransaction', txid, wallet='funder')['hex'])
        tx = rpc('decoderawtransaction', parent.hex())
        require(tx['txid'] == txid, 'unexpected funding transaction')
        parents[txid] = parent
        for address in group:
            matches = [o for o in tx['vout'] if o['scriptPubKey']['hex'] == scripts[address]]
            require(len(matches) == 1 and sats(matches[0]['value']) == DEPOSIT, 'deposit mismatch')
            expected.append((txid, matches[0]['n'], DEPOSIT, scripts[address]))
    rpc('generatetoaddress', 1, miner)
    dest = rpc('getnewaddress', '', 'bech32m', wallet='funder')
    dest_script = rpc('getaddressinfo', dest, wallet='funder')['scriptPubKey']
    out_sat = 4 * DEPOSIT - SWEEP_FEE
    unsigned = rpc('createpsbt', [{'txid': p, 'vout': n} for p, n, _, _ in expected], [{dest: btc(out_sat)}])
    annotated = rpc('walletprocesspsbt', unsigned, False, wallet='signer')['psbt']
    scopes = maps(base64.b64decode(annotated, validate=True))
    original_tx, inputs = shape(rpc, scopes)
    require(len(inputs) == 4, 'wrong sweep input count')
    for scope, (parent_id, _, _, _) in zip(inputs, expected):
        scope[b'\x00'] = parents[parent_id]
    baseline = encode(scopes)
    packet, skeleton, distinct = pack(rpc, baseline)
    rebuilt, reviewed_tx, reviewed = unpack(rpc, packet)
    require(rebuilt == baseline and reviewed == expected, 'review round trip failed')
    require(len(reviewed_tx['vout']) == 1, 'unexpected change output')
    out = reviewed_tx['vout'][0]
    require(out['scriptPubKey']['hex'] == dest_script and sats(out['value']) == out_sat, 'destination mismatch')
    fee = sum(row[2] for row in reviewed) - sats(out['value'])
    require(fee == SWEEP_FEE and sats(rpc('decodepsbt', b64(rebuilt))['fee']) == fee, 'fee mismatch')

    # Exercise framing and parent identity before accepting a measurement.
    rejected(rpc, packet[:-1], 'truncated field')
    rejected(rpc, packet + b'\x00', 'trailing package data')
    rejected(rpc, PACKAGE + field(skeleton) + compact(0), 'wrong parent count')
    if len(distinct) > 1:
        swapped = [distinct[1], distinct[0], *distinct[2:]]
        rejected(rpc, PACKAGE + field(skeleton) + compact(len(swapped)) + b''.join(map(field, swapped)), 'funding txid mismatch')

    # This detached host receipt binds the reviewed PSBT for this experiment.
    def approval(raw):
        return hashlib.sha256(b'Sitoshi/signer-transport/v1\x00' + raw).digest()

    with oqs.Signature('ML-DSA-44') as signer:
        public_key = signer.generate_keypair()
        signature = signer.sign(approval(rebuilt))
        require(signer.verify(approval(baseline), signature, public_key), 'approval mismatch')
    processed = rpc('walletprocesspsbt', b64(rebuilt), wallet='signer')
    final = rpc('finalizepsbt', processed['psbt'])
    require(final['complete'], 'incomplete signatures')
    signed = rpc('decoderawtransaction', final['hex'])
    # All four inputs are native Taproot. Requiring empty scriptSigs lets the
    # stripped txid compare the entire reviewed transaction through confirmation.
    require(all(i['scriptSig']['hex'] == '' and len(i['txinwitness']) == 1 for i in signed['vin']), 'unexpected spend path')
    require(signed['txid'] == original_tx['txid'], 'signed transaction changed')
    txid = rpc('sendrawtransaction', final['hex'])
    block = rpc('generatetoaddress', 1, miner)[0]
    mined = rpc('getrawtransaction', txid, True, block)
    require(mined['hex'] == final['hex'] and mined['confirmations'] >= 1, 'confirmation mismatch')

    # Account for every map key, varint and envelope byte independently.
    repeated_fields = sum(len(field(parents[row[0]])) for row in expected)
    unique_fields = sum(len(field(parent)) for parent in distinct)
    envelope = len(PACKAGE) + len(compact(len(skeleton))) + len(compact(len(distinct)))
    require(len(baseline) == len(skeleton) + 4 * len(field(b'\x00')) + repeated_fields, 'baseline accounting')
    require(len(packet) == len(skeleton) + envelope + unique_fields, 'package accounting')
    return {'inputs': 4, 'distinct_parents': len(distinct), 'parent_bytes_each': [len(p) for p in distinct],
            'standard_psbt_B': len(baseline), 'compact_package_B': len(packet), 'saved_B': len(baseline) - len(packet),
            'skeleton_psbt_B': len(skeleton), 'compact_envelope_B': envelope, 'standard_parent_value_fields_B': repeated_fields,
            'compact_parent_value_fields_B': unique_fields, 'reviewed_fee_sat': fee, 'confirmed_weight_WU': mined['weight'],
            'detached_approval_B': len(signature), 'psbt_sha256': hashlib.sha256(rebuilt).hexdigest(),
            'confirmed_txid': txid, 'blockhash': block}


def main():
    with node() as rpc:
        version = rpc('getnetworkinfo')['subversion']
        rpc('createwallet', 'funder')
        rpc('createwallet', 'signer')
        miner = rpc('getnewaddress', '', 'bech32', wallet='funder')
        rpc('generatetoaddress', 101, miner)
        rows = [run_layout(rpc, miner, group) for group in (4, 2, 1)]
        require([r['distinct_parents'] for r in rows] == [1, 2, 4], 'funding layout mismatch')
    data = {'schema_version': 1, 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa', 'core': version,
            'funding_fee_rate_sat_vB': 2, 'verify_cmd': 'python3 implementation/regtest/shared_sweep_signer_transport.py',
            'scope': 'Host-to-signer request bytes for a PSBTv0 workflow requiring full funding transactions. Both encodings include the same Core wallet metadata. Counts exclude base64, the approval reply and device-link framing. Core enforces Taproot on regtest. ML-DSA approves the reconstructed PSBT on the host.', 'layouts': rows}
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUTPUT.parent, delete=False) as tmp:
        json.dump(data, tmp, indent=2)
        tmp.write('\n')
    os.replace(tmp.name, OUTPUT)
    print(json.dumps(rows, indent=2))
    print('PASS', version, OUTPUT)


if __name__ == '__main__':
    main()
