"""SIT-BIP-0501 optional advance rollover. Execute on an isolated stock Core regtest.

The owner approves all outputs with BIP143 ALL|ANYONECANPAY before the sponsor
appends its input. Output i returns the full value of owner input i. The control
witnessScript is PUSH33(K) CHECKSIG. The protected witnessScript is SHA256
PUSH32(SHA256(opening)) EQUALVERIFY PUSH33(K) CHECKSIG. Both outputs use native
v0 P2WSH. The respective witness stacks are [sig01, script] and
[sig01, opening, script]. The spend signature commits to all inputs and outputs.

For this regtest profile K is m/84'/1'/0'/1/i. The 32-byte opening is the
left half of HMAC-SHA512 keyed by the 64-byte backup seed over the exact tag
below, LE32(i), and the serialized original deposit outpoint. Restore obtains
that outpoint from rollover input i. Its ordering and the key index are wallet
conventions. A receiving wallet must retain the index or rediscover it by a
bounded scan. A watch-only wallet needs the opening hash from the signer.
Never fund a previously disclosed script again. A rebroadcast or reorg does
not restore secrecy after witness disclosure. The opt-in rollover itself
requires the original owner to get a valid Bitcoin spend confirmed.

All keys are public test fixtures. The variable-time signer is for regtest only.
"""
import base64
import hashlib
import hmac
import http.client
import json
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from pathlib import Path

P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
HARD = 1 << 31
TAG = b'Sitoshi/0501/regtest/advance-opening/v1\x00'
FEE = 4500
VALUE = 1000000
SEQ = b'\xfd\xff\xff\xff'
ZERO = bytes(32)
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(x):
    return hashlib.sha256(x).digest()


def dh(x):
    return sha(sha(x))


def h160(x):
    return hashlib.new('ripemd160', sha(x)).digest()


def u32(n):
    return struct.pack('<I', n)


def word(n):
    return n.to_bytes(32, 'big')


def size(n):
    check(0 <= n < 253, 'fixture CompactSize range')
    return bytes([n])


def field(x):
    return size(len(x)) + x


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    v, w = b
    if x == v and (y + w) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (w-y) * pow(v-x, -1, P)) % P
    result = (slope*slope - x - v) % P
    return result, (slope*(x-result) - y) % P


def pub(k):
    check(0 < k < N, 'scalar range')
    acc, cur = None, G
    while k:
        if k & 1:
            acc = point_add(acc, cur)
        cur = point_add(cur, cur)
        k >>= 1
    return bytes([2 + (acc[1] & 1)]) + word(acc[0])


def key(seed, branch, i):
    check(len(seed) == 64 and branch in (0, 1) and 0 <= i < HARD, 'fixture derivation')
    node = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k = int.from_bytes(node[:32], 'big')
    check(0 < k < N, 'invalid master')
    for j in (84 + HARD, 1 + HARD, HARD, branch, i):
        data = b'\x00' + word(k) if j >= HARD else pub(k)
        node = hmac.digest(node[32:], data + struct.pack('>I', j), 'sha512')
        tweak = int.from_bytes(node[:32], 'big')
        k = (k + tweak) % N
        check(tweak < N and k != 0, 'invalid BIP32 child in fixed fixture')
    return k


def sign(k, digest, flag):
    z = int.from_bytes(digest, 'big')
    mat = word(k) + word(z % N)
    v, secret = b'\x01'*32, ZERO
    for marker in (b'\x00', b'\x01'):
        secret = hmac.digest(secret, v + marker + mat, 'sha256')
        v = hmac.digest(secret, v, 'sha256')
    while True:
        v = hmac.digest(secret, v, 'sha256')
        nonce = int.from_bytes(v, 'big')
        if 0 < nonce < N:
            r = int.from_bytes(pub(nonce)[1:], 'big') % N
            s = (pow(nonce, -1, N) * (z + r*k)) % N
            if r and s:
                break
        secret = hmac.digest(secret, v + b'\x00', 'sha256')
        v = hmac.digest(secret, v, 'sha256')
    def integer(x):
        data = word(x).lstrip(b'\x00')
        if data[0] & 128:
            data = b'\x00' + data
        return b'\x02' + field(data)
    return b'\x30' + field(integer(r) + integer(min(s, N-s))) + bytes([flag])


def op(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def output(amount, script):
    return struct.pack('<Q', amount) + field(script)


def message(inputs, index, amount, script, outputs, flag):
    check(flag in (1, 129), 'unsupported fixture sighash')
    prev = dh(b''.join(inputs)) if flag == 1 else ZERO
    seqs = dh(SEQ * len(inputs)) if flag == 1 else ZERO
    return dh(VERSION + prev + seqs + inputs[index] + field(script) + struct.pack('<Q', amount)
              + SEQ + dh(b''.join(outputs)) + LOCK + u32(flag))


def transaction(inputs, outputs, stacks):
    check(len(inputs) == len(stacks), 'witness count')
    ins = b''.join(x + b'\x00' + SEQ for x in inputs)
    witnesses = b''.join(size(len(s)) + b''.join(field(x) for x in s) for s in stacks)
    return (VERSION + b'\x00\x01' + size(len(inputs)) + ins + size(len(outputs))
            + b''.join(outputs) + witnesses + LOCK).hex()


def payout(seed, index, origin, locked):
    k = key(seed, 1, index)
    opening = hmac.digest(seed, TAG + u32(index) + origin, 'sha512')[:32]
    script = field(pub(k)) + b'\xac'
    if locked:
        script = b'\xa8' + field(sha(opening)) + b'\x88' + script
    return k, opening, script


def restored(req):
    origin = op(req['origin_txid'], req['origin_vout'])
    k, opening, script = payout(bytes.fromhex(req['seed']), req['index'], origin, req['locked'])
    inputs = [op(req['roll_txid'], req['roll_vout'])]
    outputs = [output(req['amount'] - 1500, bytes.fromhex(req['destination']))]
    digest = message(inputs, 0, req['amount'], script, outputs, 1)
    sig = sign(k, digest, 1)
    stack = [sig, opening, script] if req['locked'] else [sig, script]
    result = {'raw': transaction(inputs, outputs, [stack])}
    if req['locked']:
        changed = bytes([opening[0] ^ 1]) + opening[1:]
        result['changed'] = transaction(inputs, outputs, [[sig, changed, script]])
    return result


def fresh(req):
    child = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--restore'],
                           input=json.dumps(req), text=True, capture_output=True, timeout=30)
    check(child.returncode == 0, 'restore child failed\n' + child.stderr)
    return json.loads(child.stdout)


class Core:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.proc = subprocess.Popen([shutil.which('bitcoind') or 'bitcoind', '-regtest',
            '-datadir=' + directory, '-rpcport=' + str(self.port), '-listen=0', '-dnsseed=0',
            '-discover=0', '-networkactive=0', '-fallbackfee=0.0002', '-printtoconsole=0'],
            stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = 'Basic ' + base64.b64encode(cookie).decode()
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        try:
            conn.request('POST', '/wallet/fixture' if wallet else '/',
                         json.dumps({'id': 1, 'method': method, 'params': args}),
                         {'Authorization': auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply.get('error'):
            raise RuntimeError(method + ' ' + str(reply['error']))
        return reply['result']

    def ready(self):
        for _ in range(200):
            check(self.proc.poll() is None, 'bitcoind exited during startup')
            try:
                self.rpc('getblockchaininfo')
                return
            except (OSError, RuntimeError, ValueError, http.client.HTTPException):
                time.sleep(0.1)
        raise TimeoutError('regtest startup')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
            except Exception:
                self.proc.terminate()
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def sats(value):
    scaled = Decimal(value) * 100000000
    check(scaled == int(scaled), 'fractional satoshi')
    return int(scaled)


def exercise(core):
    rpc = core.rpc
    rpc('createwallet', 'fixture')
    miner = rpc('getnewaddress', wallet=True)
    rpc('generatetoaddress', 101, miner)
    dest = rpc('getaddressinfo', miner, wallet=True)['scriptPubKey']
    def mine():
        block = rpc('generatetoaddress', 1, miner)[0]
        return block, {tx['txid']: tx for tx in rpc('getblock', block, 2)['tx']}
    def admission(raw, expected):
        row = rpc('testmempoolaccept', [raw])[0]
        check(row.get('allowed') is expected, 'unexpected admission ' + str(row))
        return row
    seed = bytes(range(64))
    sponsor_seed = bytes(reversed(seed))
    keys = [key(seed, 0, i) for i in range(2)] + [key(sponsor_seed, 0, 0)]
    pubs = [pub(k) for k in keys]
    amounts = [VALUE, VALUE, FEE]
    payments = {}
    for pk, amount in zip(pubs, amounts):
        desc = rpc('getdescriptorinfo', 'wpkh(' + pk.hex() + ')')['descriptor']
        payments[rpc('deriveaddresses', desc)[0]] = amount / 100000000
    fundid = rpc('sendmany', '', payments, wallet=True)
    _, funded = mine()
    inputs = []
    for pk, amount in zip(pubs, amounts):
        match = [v for v in funded[fundid]['vout'] if v['scriptPubKey']['hex'] == '0014' + h160(pk).hex()]
        check(len(match) == 1 and sats(match[0]['value']) == amount, 'funding output')
        inputs.append(op(fundid, match[0]['n']))
    scripts = [payout(seed, i, inputs[i], bool(i))[2] for i in range(2)]
    programs = [b'\x00\x20' + sha(script) for script in scripts]
    outputs = [output(VALUE, program) for program in programs]
    witnesses = []
    for i, (pk, k) in enumerate(zip(pubs, keys)):
        script = b'\x76\xa9\x14' + h160(pk) + b'\x88\xac'
        if i < 2:
            digest = message([inputs[i]], 0, VALUE, script, outputs, 129)
            witnesses.append([sign(k, digest, 129), pk])
        else:
            digest = message(inputs, i, FEE, script, outputs, 1)
            witnesses.append([sign(k, digest, 1), pk])
    raw = transaction(inputs, outputs, witnesses)
    check(sats(admission(raw, True)['fees']['base']) == FEE, 'sponsor fee')
    rollid = rpc('sendrawtransaction', raw)
    rollblock, records = mine()
    roll = records[rollid]
    check(len(roll['vin']) == 3 and len(roll['vout']) == 2, 'rollover shape')
    positives, controls = [], {}
    for i in range(2):
        coin = rpc('gettxout', rollid, i)
        check(coin['confirmations'] == 1 and sats(coin['value']) == VALUE and
              coin['scriptPubKey']['hex'] == programs[i].hex(), 'confirmed payout mismatch')
        origin = roll['vin'][i]
        req = dict(seed=seed.hex(), index=i, origin_txid=origin['txid'], origin_vout=origin['vout'],
                   locked=bool(i), roll_txid=rollid, roll_vout=i, amount=VALUE, destination=dest)
        res = fresh(req)
        if i:
            cases = {'changed_opening': res['changed'], 'wrong_seed': fresh(dict(req, seed=sponsor_seed.hex()))['raw'],
                     'wrong_index': fresh(dict(req, index=i+1))['raw'],
                     'wrong_origin': fresh(dict(req, origin_vout=roll['vin'][0]['vout']))['raw']}
            for label, candidate in cases.items():
                controls[label] = admission(candidate, False).get('reject-reason', 'rejected')
        check(sats(admission(res['raw'], True)['fees']['base']) == 1500, 'restored spend fee')
        positives.append(res['raw'])
    txids = [rpc('sendrawtransaction', rawtx) for rawtx in positives]
    pending = rpc('getrawtransaction', txids[1], True)
    public_opening = bytes.fromhex(pending['vin'][0]['txinwitness'][1])
    check(len(public_opening) == 32 and scripts[1][2:34] == sha(public_opening), 'mempool disclosure')
    check(public_opening not in bytes.fromhex(raw), 'premature disclosure in rollover')
    spendblock, confirmed = mine()
    rows = [confirmed[t] for t in txids]
    sigsizes = []
    for i, tx in enumerate(rows):
        vin = tx['vin'][0]
        stack = [bytes.fromhex(s) for s in vin['txinwitness']]
        check(vin['txid'] == rollid and vin['vout'] == i and len(stack) == 2+i and
              stack[-1] == scripts[i] and stack[0][-1] == 1, 'confirmed witness mismatch')
        check(len(tx['vout']) == 1 and sats(tx['vout'][0]['value']) == VALUE-1500 and
              tx['vout'][0]['scriptPubKey']['hex'] == dest, 'restored destination')
        sigsizes.append(len(stack[0]))
    weights = [tx['weight'] for tx in rows]
    fixed_delta = len(field(public_opening)) + len(field(scripts[1])) - len(field(scripts[0]))
    check(weights[1]-weights[0] == fixed_delta+sigsizes[1]-sigsizes[0], 'weight reconciliation')
    print(json.dumps(dict(core_version=rpc('getnetworkinfo')['version'], rollover_txid=rollid,
        rollover_block=rollblock, rollover_wu=roll['weight'], confirmed_payout_sat=[VALUE, VALUE],
        sponsor_fee_sat=FEE, restored_txids=txids, restored_block=spendblock, restored_wu=weights,
        signature_bytes=sigsizes, fixed_hashlock_delta_wu=fixed_delta, rejected=controls,
        opening_observed_before_spend_confirmation=True)))


if __name__ == '__main__':
    if sys.argv[1:] == ['--restore']:
        print(json.dumps(restored(json.load(sys.stdin))))
    else:
        with tempfile.TemporaryDirectory(prefix='sit0501-') as directory:
            core = Core(directory)
            try:
                core.ready()
                exercise(core)
            finally:
                core.close()
