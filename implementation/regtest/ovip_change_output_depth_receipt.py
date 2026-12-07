"""Measure Bitcoin Core weight deltas for change at every BIP341 control depth.

The funded leaf uses a SHA256 preimage so stock Core can validate it. Only
weight differences transfer to the PQ model. Its absolute intercept comes
from RT-Q3D.17, not from the stock transaction's witness or policy verdict.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/ovip_change_output_depth_receipt.json'
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
LIMIT = 400000
INTERCEPT = 449
PRICES = (395453, 399000)
FUND_SAT = 1000000
FEE_SAT = 3000
CHANGE_SAT = 250000

def check(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).digest()

def tagged(tag, data):
    prefix = sha(tag.encode())
    return sha(prefix + prefix + data)

def field(data):
    n = len(data)
    check(n <= 65535, 'unsupported vector length')
    return (bytes([n]) if n < 253 else b'\xfd' + struct.pack('<H', n)) + data

def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % FIELD == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (v-y, u-x)
    slope = num * pow(den, -1, FIELD) % FIELD
    z = (slope*slope - x - u) % FIELD
    return z, (slope*(x-z) - y) % FIELD

def tweak_point(tweak):
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3 + 7) % FIELD, (FIELD+1)//4, FIELD)
    check(y*y % FIELD == (x**3 + 7) % FIELD, 'invalid internal key')
    point = (x, FIELD-y if y & 1 else y)
    term = G
    check(tweak < ORDER, 'out-of-range tweak')
    while tweak:
        if tweak & 1:
            point = add(point, term)
        term = add(term, term)
        tweak >>= 1
    check(point is not None, 'infinite output point')
    return point

def leaf_hash(script):
    return tagged('TapLeaf', b'\xc0' + field(script))

def fixture(depth, siblings):
    opening = secrets.token_bytes(32)
    script = b'\xa8\x20' + sha(opening) + b'\x87'
    path = siblings[:depth]
    root = leaf_hash(script)
    for sibling in path:
        root = tagged('TapBranch', min(root, sibling) + max(root, sibling))
    x, y = tweak_point(int.from_bytes(tagged('TapTweak', INTERNAL + root), 'big'))
    control = bytes([0xc0 | (y & 1)]) + INTERNAL + b''.join(path)
    return b'\x51\x20' + x.to_bytes(32, 'big'), (opening, script, control)

def transaction(txid, vout, outputs, witness):
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    txin = bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + b'\xff'*4
    body = b'\x01' + txin + bytes([len(outputs)])
    for value, script in outputs:
        body += struct.pack('<Q', value) + field(script)
    stripped = version + body + locktime
    stack = bytes([len(witness)]) + b''.join(field(item) for item in witness)
    raw = version + b'\x00\x01' + body + stack + locktime
    return raw.hex(), 3*len(stripped) + len(raw)

class Node:
    def __init__(self, datadir, port):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = datadir / 'regtest/.cookie'

    def call(self, method, *params, wallet=False):
        body = json.dumps(dict(jsonrpc='1.0', id='bench', method=method, params=params)).encode()
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        req = Request(self.url + ('/wallet/lab' if wallet else '/'), data=body,
                      headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=90) as response:
                result = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result['error']:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

def run(node):
    rpc = node.call
    version = rpc('getnetworkinfo')['subversion']
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
    rpc('createwallet', 'lab')
    def address(kind):
        return rpc('getnewaddress', '', kind, wallet=True)
    def destination(kind):
        return bytes.fromhex(rpc('getaddressinfo', address(kind), wallet=True)['scriptPubKey'])
    miner = address('bech32')
    recipient = destination('bech32m')
    changes = {'single_p2tr': None, 'p2wpkh_change': destination('bech32'),
               'p2tr_change': destination('bech32m')}
    check([len(recipient), len(changes['p2wpkh_change']), len(changes['p2tr_change'])] == [34,22,34], 'output types')
    rpc('generatetoaddress', 101, miner)
    siblings = [leaf_hash(b'\x6a\x20' + sha(bytes([i]))) for i in range(128)]
    cases = [fixture(d, siblings) for d in range(129)]
    amounts = {rpc('decodescript', spk.hex())['address']: FUND_SAT / 100000000 for spk, _ in cases}
    check(len(amounts) == len(cases), 'funding addresses repeat')
    funding = rpc('sendmany', '', amounts, wallet=True)
    rpc('generatetoaddress', 1, miner)
    decoded = rpc('decoderawtransaction', rpc('gettransaction', funding, wallet=True)['hex'])
    by_script = {v['scriptPubKey']['hex']: v for v in decoded['vout']}
    rows, mine = [], {}
    base_weight = None
    for depth, (spk, witness) in enumerate(cases):
        prev = by_script[spk.hex()]
        check(round(prev['value'] * 100000000) == FUND_SAT, 'funding value')
        for layout, change in changes.items():
            outputs = [(FUND_SAT-FEE_SAT, recipient)] if change is None else [(FUND_SAT-FEE_SAT-CHANGE_SAT, recipient), (CHANGE_SAT, change)]
            raw, weight = transaction(funding, prev['n'], outputs, witness)
            core = rpc('decoderawtransaction', raw)
            admission, = rpc('testmempoolaccept', [raw])
            check(admission.get('allowed') is True, f'{depth} {layout}: {admission}')
            check(core['weight'] == weight and admission['vsize'] == (weight+3)//4, 'Core size mismatch')
            check(round(admission['fees']['base'] * 100000000) == FEE_SAT, 'unexpected fee')
            if base_weight is None:
                check(depth == 0 and change is None, 'baseline ordering')
                base_weight = weight
            delta = core['weight'] - base_weight
            change_wu = 0 if change is None else 4*(8 + len(field(change)))
            check(delta == 32*depth + 2*(len(witness[2]) >= 253) + change_wu, 'weight decomposition')
            overhead = INTERCEPT + delta
            rows.append(dict(depth=depth, layout=layout, core_txid=core['txid'], core_weight_wu=weight,
                             control_bytes=len(witness[2]), delta_wu=delta, core_allowed=True,
                             modeled_ovip_overhead_wu=overhead,
                             modeled_total_wu={str(p): p+overhead for p in PRICES}))
            if depth in (0,128) and layout == 'p2tr_change':
                mine[core['txid']] = (depth, weight, raw)
    for txid, (_, _, raw) in mine.items():
        check(rpc('sendrawtransaction', raw) == txid, 'broadcast txid')
    blockhash, = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', blockhash, 2)
    weights = {tx['txid']: tx['weight'] for tx in block['tx']}
    check(len(mine) == 2 and all(weights.get(k) == v[1] for k,v in mine.items()), 'mined receipts')
    summary = {}
    for layout in changes:
        subset = [r for r in rows if r['layout'] == layout]
        check([r['depth'] for r in subset] == list(range(129)), 'incomplete layout')
        ceiling = LIMIT - max(r['modeled_ovip_overhead_wu'] for r in subset)
        summary[layout] = dict(max_price_covering_all_depths_wu=ceiling,
            first_over_limit_depth={str(p): next((r['depth'] for r in subset if r['modeled_total_wu'][str(p)] > LIMIT), None) for p in PRICES})
    check(summary['single_p2tr'] == {'max_price_covering_all_depths_wu':395453, 'first_over_limit_depth':{'395453':None,'399000':18}}, 'T2412 control failed')
    return dict(status='PASS', core=version, source_sha256=sha(Path(__file__).read_bytes()).hex(),
                core_policy='regtest with acceptnonstdtxn=0', funding_txid=funding, fee_sat=FEE_SAT,
                change_sat=CHANGE_SAT, model_depth_zero_single_output_wu=INTERCEPT, standard_limit_wu=LIMIT,
                scope='Stock Core admits SHA256 script-path spends. PQ totals add measured serialization deltas to the RT-Q3D.17 one-output intercept. No PQ opcode, CPU timing or proposed price is enforced by Core.',
                mined_block=blockhash, mined_p2tr_change=[dict(depth=d,txid=k,weight_wu=w,hex=h) for k,(d,w,h) in mine.items()],
                core_admissions=len(rows), summary=summary, rows=rows)

def main():
    daemon = shutil.which('bitcoind')
    check(daemon is not None, 'bitcoind required on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-change-depth-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(datadir, port)
        args = [daemon, '-regtest', f'-datadir={datadir}', '-listen=0', '-connect=0', '-server=1',
                '-acceptnonstdtxn=0', '-fallbackfee=0.0001', f'-rpcport={port}', '-printtoconsole=0']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic()+60
            while True:
                try:
                    node.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if proc.poll() is not None or time.monotonic() > deadline:
                        raise
                    time.sleep(0.15)
            result = run(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        json.dump(result, out, indent=2)
        out.write('\n')
        pending = out.name
    os.replace(pending, DATA)
    print(json.dumps({k: result[k] for k in ('status','core','core_admissions','mined_block','summary')}))

if __name__ == '__main__':
    main()
