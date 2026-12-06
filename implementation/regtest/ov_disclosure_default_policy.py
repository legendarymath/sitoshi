"""Measure default relay and mined inclusion of OV disclosure carriers on Core regtest.

The 0xc2 leaf is a future-version carrier. The harness signs BIP341 script-path
messages with liboqs and independently checks the witnesses returned by Core.
Core's block acceptance measures backwards compatibility of the carrier.
"""
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from base64 import b64encode
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'ov_disclosure_default_policy.json'
LIMIT = 400_000
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
U32 = lambda n: struct.pack('<I', n)
U64 = lambda n: struct.pack('<Q', n)
I32 = lambda n: n.to_bytes(32, 'big')
H = lambda data: hashlib.sha256(data).digest()
SEQUENCE = b'\xff' * 4


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + U32(n)


def field(data):
    return cs(len(data)) + data


def tagged(tag, data):
    prefix = H(tag.encode('ascii'))
    return H(prefix + prefix + data)


def add(a, b):
    if a is None or b is None:
        return a or b
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if a == b:
        slope = 3 * x * x * pow(2 * y, -1, P)
    else:
        slope = (v - y) * pow((u - x) % P, -1, P)
    nx = (slope * slope - x - u) % P
    return nx, (slope * (x - nx) - y) % P


def mul(n):
    result, base = None, G
    while n:
        if n & 1:
            result = add(result, base)
        base = add(base, base)
        n >>= 1
    return result


def leaf(version, pk):
    # BIP341 NUMS internal point obtained by hashing uncompressed G.
    x = int.from_bytes(H(b'\x04' + I32(G[0]) + I32(G[1])), 'big')
    r = (x**3 + 7) % P
    y = pow(r, (P + 1) // 4, P)
    check(x < P and y * y % P == r, 'invalid internal point')
    internal = (x, y if y % 2 == 0 else P - y)
    script = b'\x20' + H(pk) + b'\x75\x51'
    leaf_hash = tagged('TapLeaf', bytes([version]) + field(script))
    tweak = int.from_bytes(tagged('TapTweak', I32(x) + leaf_hash), 'big')
    check(tweak < N, 'invalid taproot tweak')
    qx, qy = add(internal, mul(tweak))
    return dict(script=script, leaf_hash=leaf_hash, spk=b'\x51\x20' + I32(qx),
                control=bytes([version | (qy & 1)]) + I32(x))


@contextmanager
def core():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-ov-policy-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-networkactive=0',
                '-acceptnonstdtxn=0', '-disablewallet=1', '-printtoconsole=1',
                f'-datadir={datadir}', f'-rpcport={port}']
        cookie = Path(datadir) / 'regtest' / '.cookie'
        def rpc(method, *params):
            data = json.dumps(dict(jsonrpc='1.0', id=1, method=method, params=params)).encode()
            auth = b64encode(cookie.read_bytes().strip()).decode()
            req = Request(f'http://127.0.0.1:{port}/', data=data,
                          headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=90) as response:
                    obj = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read(2048).decode()}') from exc
            check(obj.get('error') is None, str(obj.get('error')))
            return obj['result']
        with (Path(datadir) / 'node.log').open('w+b') as log:
            proc = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
            try:
                deadline = time.monotonic() + 40
                while True:
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        log.seek(0)
                        raise RuntimeError(log.read()[-3000:].decode(errors='replace'))
                    try:
                        info = rpc('getblockchaininfo')
                        break
                    except (FileNotFoundError, URLError, RuntimeError):
                        time.sleep(0.15)
                check(info['chain'] == 'regtest', 'expected private regtest')
                yield rpc
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def address(rpc, spk):
    desc = rpc('getdescriptorinfo', 'rawtr(' + spk[2:].hex() + ')')['descriptor']
    return rpc('deriveaddresses', desc)[0]


def fund(rpc, item):
    block = rpc('generatetoaddress', 1, address(rpc, item['spk']))[0]
    coinbase = rpc('getblock', block, 2)['tx'][0]
    matches = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == item['spk'].hex()]
    check(len(matches) == 1, 'coinbase funding output mismatch')
    out = matches[0]
    item['amount'] = int(out['value'] * 100_000_000)
    item['prev'] = bytes.fromhex(coinbase['txid'])[::-1] + U32(out['n'])


def sighashes(items, output):
    # BIP341 SIGHASH_DEFAULT, script path, key version zero, no annex or CODESEPARATOR.
    prefix = (b'\x00\x00' + U32(2) + U32(0)
              + H(b''.join(i['prev'] for i in items))
              + H(b''.join(U64(i['amount']) for i in items))
              + H(b''.join(field(i['spk']) for i in items))
              + H(SEQUENCE * len(items)) + H(output) + b'\x02')
    return [tagged('TapSighash', prefix + U32(k) + i['leaf_hash'] + b'\x00' + SEQUENCE)
            for k, i in enumerate(items)]


def make_spend(items, suite, dest):
    fee = len(items) * (250_000 if suite else 1000)
    value = sum(i['amount'] for i in items) - fee
    output = U64(value) + field(dest)
    messages = sighashes(items, output)
    other_messages = sighashes(items, U64(value - 1) + field(dest))
    txins = b''.join(i['prev'] + b'\x00' + SEQUENCE for i in items)
    body = cs(len(items)) + txins + b'\x01' + output
    witnesses = []
    for i, msg in zip(items, messages):
        args = [i['signer'].sign(msg), i['pk']] if suite else []
        stack = args + [i['script'], i['control']]
        witnesses.append(cs(len(stack)) + b''.join(map(field, stack)))
    base = U32(2) + body + U32(0)
    raw = U32(2) + b'\x00\x01' + body + b''.join(witnesses) + U32(0)
    return raw, 3 * len(base) + len(raw), messages, other_messages, fee


def run(rpc):
    cases = [('known_leaf_control', 0xc0, None, 1), ('future_leaf_control', 0xc2, None, 1),
             ('uncompressed_one', 0xc2, 'OV-Is', 1), ('compressed_one', 0xc2, 'OV-Is-pkc', 1),
             ('compressed_five', 0xc2, 'OV-Is-pkc', 5), ('compressed_six', 0xc2, 'OV-Is-pkc', 6)]
    dest = leaf(0xc0, b'sitoshi-ov-policy-destination')['spk']
    mining_address = address(rpc, dest)
    pending, rows = [], []
    with ExitStack() as owned:
        for name, ver, suite, count in cases:
            items = []
            for _ in range(count):
                signer = owned.enter_context(oqs.Signature(suite)) if suite else None
                pk = signer.generate_keypair() if signer else b''
                item = dict(leaf(ver, pk), pk=pk, signer=signer)
                fund(rpc, item)
                items.append(item)
            if suite:
                check(len({i['pk'] for i in items}) == count, 'duplicate disclosure key')
            pending.append((name, ver, suite, items))
        rpc('generatetoaddress', 101, mining_address)
        for name, ver, suite, items in pending:
            raw, weight, msgs, others, fee = make_spend(items, suite, dest)
            rawhex = raw.hex()
            decoded = rpc('decoderawtransaction', rawhex)
            check(weight == decoded['weight'], 'independent weight disagrees with Core')
            verdict = rpc('testmempoolaccept', [rawhex])[0]
            check(verdict.get('txid') == decoded['txid'] and type(verdict.get('allowed')) is bool,
                  'missing mempool verdict for fixture')
            if verdict['allowed']:
                check(rpc('sendrawtransaction', rawhex) == decoded['txid'], 'mempool insertion failed')
            block = rpc('generateblock', mining_address, [decoded['txid'] if verdict['allowed'] else rawhex])['hash']
            archived = rpc('getrawtransaction', decoded['txid'], False, block)
            check(archived == rawhex, 'mined witness differs from submitted transaction')
            mined = rpc('decoderawtransaction', archived)
            check(len(mined['vin']) == len(items), 'mined input count mismatch')
            payload_bytes = 0
            if suite:
                with oqs.Signature(suite) as verifier:
                    for txin, item, msg, other in zip(mined['vin'], items, msgs, others):
                        sig, pk, script, control = map(bytes.fromhex, txin['txinwitness'])
                        check(pk == item['pk'] and script == item['script'] and control == item['control'],
                              'commitment or control mismatch')
                        check(verifier.verify(msg, sig, pk), 'mined payment signature failed')
                        check(not verifier.verify(other, sig, pk), 'one-satoshi output change verified')
                        payload_bytes += len(field(sig)) + len(field(pk))
            rows.append(dict(panel=name, suite=suite, leaf_version=hex(ver), inputs=len(items),
                             weight_WU=weight, standard_weight_margin_WU=LIMIT-weight,
                             raw_B=len(raw), disclosed_signature_and_key_fields_B=payload_bytes,
                             fee_sat=fee, mempool_allowed=verdict['allowed'],
                             reject_reason=verdict.get('reject-reason'), reject_details=verdict.get('reject-details'),
                             block_hash=block, wtxid=mined['hash'], exact_mined_bytes=True,
                             pq_signatures_checked=len(items) if suite else 0))
    by_name = {r['panel']: r for r in rows}
    check(rows[0]['weight_WU'] == rows[1]['weight_WU'], 'leaf controls differ in weight')
    check(rows[0]['mempool_allowed'], 'ordinary tapscript positive control failed')
    check(by_name['compressed_six']['disclosed_signature_and_key_fields_B'] == 400_068,
          'six-disclosure payload disagrees with Turn 2329')
    check(by_name['compressed_five']['weight_WU'] <= LIMIT < by_name['compressed_six']['weight_WU'],
          'five/six full-transaction weight boundary changed')
    check(by_name['uncompressed_one']['weight_WU'] > LIMIT, 'uncompressed boundary changed')
    info = rpc('getnetworkinfo')
    return dict(status='PASS', core_version=info['version'], core_subversion=info['subversion'],
                liboqs=oqs.oqs_version(), acceptnonstdtxn=False, relayfee_BTC_per_kvB=str(info['relayfee']),
                standard_weight_limit_WU=LIMIT, panels=rows,
                scope='Isolated unmodified Core, direct coinbase-funded inputs, default standardness enforced. '
                      'The PQ witness is a disclosure fixture on a future leaf. liboqs checks its signatures. '
                      'Core checks the Taproot commitment. This does not measure activated SIT-BIP-0002 policy.')


def main():
    with core() as rpc:
        result = run(rpc)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix=DATASET.stem + '.', delete=False) as out:
        json.dump(result, out, indent=2)
        out.write('\n')
        temp = Path(out.name)
    os.replace(temp, DATASET)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
