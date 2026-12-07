"""Regtest-only receipt for seed discovery followed by fresh ML-DSA-44 authorization.

The fixture uses its own domain-separated child derivation. Stock Core enforces
ECDSA. A separate audit of mined transactions enforces the PQ commitment and
signature. Bounds and address roles are public wallet-profile parameters.
"""
import atexit
import base64
import ctypes as C
import ctypes.util
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal


SUITE = b'ML-DSA-44'
PK, SK, SIG = 1312, 2560, 2420
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
ALG = bytes.fromhex('301006072a8648ce3d020106052b8104000a')
PROFILE = b'Sitoshi/regtest/ML-DSA-44/seed-recovery/v1\x00'
LIMIT = 24
FEE = 10000
SAT = Decimal(100000000)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def run(args, data=None, timeout=45):
    p = subprocess.run(args, input=data, capture_output=True, timeout=timeout)
    if p.returncode:
        raise RuntimeError(f'{Path(args[0]).name} failed: {p.stderr.decode(errors="replace")[-2500:]}')
    return p.stdout


def h(data):
    return hashlib.sha256(data).digest()


def hh(data):
    return h(h(data))


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return cs(len(data)) + data


def sats(amount):
    exact = Decimal(amount) * SAT
    check(exact == int(exact), 'fractional satoshi in RPC result')
    return int(exact)


class PQ:
    def __init__(self):
        self.lib = C.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
        ptr, size = C.c_void_p, C.c_size_t
        self.callback = C.CFUNCTYPE(None, ptr, size)
        def bind(name, result, *args):
            f = getattr(self.lib, name)
            f.restype, f.argtypes = result, list(args)
            return f
        self.new = bind('OQS_SIG_new', ptr, C.c_char_p)
        self.free = bind('OQS_SIG_free', None, ptr)
        self.keypair = bind('OQS_SIG_keypair', C.c_int, ptr, ptr, ptr)
        self.sign_fn = bind('OQS_SIG_sign', C.c_int, ptr, ptr, C.POINTER(size), ptr, size, ptr)
        self.verify_fn = bind('OQS_SIG_verify', C.c_int, ptr, ptr, size, ptr, size, ptr)
        self.set_rng = bind('OQS_randombytes_custom_algorithm', None, self.callback)
        self.reset_rng = bind('OQS_randombytes_switch_algorithm', C.c_int, C.c_char_p)
        self.version = bind('OQS_version', C.c_char_p)().decode()
        self.ctx = self.new(SUITE)
        check(self.ctx, 'liboqs does not provide ML-DSA-44')
        atexit.register(self.free, self.ctx)

    def keys(self, seed):
        # This single-threaded fixture admits exactly one 32-byte keygen draw.
        # Restore the system RNG before any signature operation.
        check(len(seed) == 32, 'keygen seed length')
        draws = []
        @self.callback
        def supply(dest, length):
            draws.append(length)
            if draws == [32]:
                C.memmove(dest, seed, 32)
            else:
                C.memset(dest, 0, length)
        pk, sk = C.create_string_buffer(PK), C.create_string_buffer(SK)
        self.set_rng(supply)
        try:
            rc = self.keypair(self.ctx, pk, sk)
        finally:
            check(self.reset_rng(b'system') == 0, 'restore liboqs system RNG')
        check(rc == 0 and draws == [32], f'unsupported keygen RNG transcript {draws}')
        return pk.raw, sk.raw

    def sign(self, sk, digest):
        out, n = C.create_string_buffer(SIG), C.c_size_t()
        check(self.sign_fn(self.ctx, out, C.byref(n), digest, len(digest), sk) == 0 and n.value == SIG, 'ML-DSA sign')
        return out.raw

    def valid(self, pk, digest, sig):
        return len(pk) == PK and len(sig) == SIG and self.verify_fn(self.ctx, digest, len(digest), sig, len(sig), pk) == 0


def der(tag, data):
    check(len(data) < 128, 'unexpected DER field length')
    return bytes([tag, len(data)]) + data


def derint(n):
    raw = n.to_bytes((n.bit_length() + 7) // 8, 'big')
    return der(2, (b'\x00' if raw[0] >= 128 else b'') + raw)


def pem(scalar):
    inner = der(48, derint(1) + der(4, scalar.to_bytes(32, 'big')))
    info = der(48, b'\x02\x01\x00' + ALG + der(4, inner))
    hdr = b'-----BEGIN ' + b'PRIVATE KEY-----\n'
    ftr = b'-----END ' + b'PRIVATE KEY-----\n'
    return hdr + base64.encodebytes(info) + ftr


def low_s(sig):
    check(len(sig) >= 8 and sig[:1] == b'\x30' and sig[1] == len(sig)-2, 'ECDSA sequence')
    pos, values = 2, []
    for _ in range(2):
        check(pos+2 <= len(sig) and sig[pos] == 2, 'ECDSA integer tag')
        n = sig[pos+1]
        check(0 < n <= 33 and pos+2+n <= len(sig), 'ECDSA integer length')
        value = int.from_bytes(sig[pos+2:pos+2+n], 'big', signed=True)
        check(0 < value < ORDER, 'ECDSA scalar range')
        values.append(value)
        pos += 2+n
    check(pos == len(sig), 'trailing ECDSA bytes')
    r, s = values
    return der(48, derint(r) + derint(min(s, ORDER-s)))


def ecdsa(key, digest):
    with tempfile.NamedTemporaryFile(mode='wb') as f:
        f.write(key)
        f.flush()
        sig = run(['openssl', 'pkeyutl', '-sign', '-inkey', f.name], digest)
    return low_s(sig) + b'\x01'


def parts(value):
    return [value[i:i+80] for i in range(0, len(value), 80)]


def child(pq, seed, branch, index):
    path = bytes([branch]) + u32(index)
    def derive(label, counter=0):
        return hmac.digest(seed, PROFILE + label + path + u32(counter), 'sha256')
    pk, sk = pq.keys(derive(b'pq'))
    counter = 0
    while True:
        scalar = int.from_bytes(derive(b'ec', counter), 'big')
        if 0 < scalar < ORDER:
            break
        counter += 1
    key = pem(scalar)
    spki = run(['openssl', 'ec', '-pubout', '-conv_form', 'compressed', '-outform', 'DER'], key)
    pub = spki[-33:]
    check(pub[0] in (2, 3) and spki == der(48, ALG + der(3, b'\x00' + pub)), 'wrong EC public-key encoding')
    script = b'\x6d'*24 + b'\x20' + h(pk) + b'\x75\x21' + pub + b'\xac'
    return b'\x00\x20' + h(script), script, key, pk, sk


class Node:
    def __init__(self, datadir, port):
        self.options = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]

    def rpc(self, method, *args, wallet=False, wait=False):
        cmd = ['bitcoin-cli', *self.options]
        if wallet:
            cmd.append('-rpcwallet=fixture')
        if wait:
            cmd += ['-rpcwait', '-rpcwaittimeout=30']
        raw = run([*cmd, method, *map(str, args)]).decode().strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except ValueError:
            return raw


def prevout(txid, vout):
    return bytes.fromhex(txid)[::-1] + u32(vout)


def txout(amount, program):
    return u64(amount) + field(program)


def digest(point, script, amount, output):
    seq = u32(0xffffffff)
    return hh(u32(2) + hh(point) + hh(seq) + point + field(script) + u64(amount) + seq + hh(output) + u32(0) + u32(1))


def encode_spend(point, output, items):
    vin = point + b'\x00' + u32(0xffffffff)
    witness = cs(len(items)) + b''.join(map(field, items))
    return (u32(2) + b'\x00\x01\x01' + vin + b'\x01' + output + witness + u32(0)).hex()


def restore(node, pq, seed):
    paths = {}
    for branch in (0, 1):
        for i in range(LIMIT+1):
            program = child(pq, seed, branch, i)[0].hex()
            check(program not in paths, 'duplicate derived program')
            paths[program] = (branch, i)
    descriptors = ['raw(' + program + ')' for program in paths]
    scan = node.rpc('scantxoutset', 'start', json.dumps(descriptors))
    check(scan['success'], 'UTXO scan interrupted')
    destination = child(pq, seed, 1, LIMIT+1)[0]
    sent = []
    for coin in scan['unspents']:
        branch, i = paths[coin['scriptPubKey']]
        program, script, key, pk, sk = child(pq, seed, branch, i)
        check(program.hex() == coin['scriptPubKey'], 'restored program mismatch')
        point = prevout(coin['txid'], coin['vout'])
        amount = sats(coin['amount'])
        output = txout(amount-FEE, destination)
        d = digest(point, script, amount, output)
        pq_sig = pq.sign(sk, d)
        chunks = parts(pk) + parts(pq_sig)
        check(len(chunks) == 48, 'witness framing')
        def wire(ec_sig, body):
            return encode_spend(point, output, [ec_sig, *body, script])
        good_ec = ecdsa(key, d)
        good = wire(good_ec, chunks)
        bad_ec = wire(ecdsa(key, digest(point, script, amount+1, output)), chunks)
        bad_pq = wire(good_ec, parts(pk) + parts(bytes([pq_sig[0]^1]) + pq_sig[1:]))
        def accepted(raw):
            return node.rpc('testmempoolaccept', json.dumps([raw]))[0]['allowed']
        check(accepted(good), 'valid payment failed policy')
        check(not accepted(bad_ec), 'Core accepted wrong classical authorization')
        check(accepted(bad_pq), 'stock Core PQ enforcement control failed')
        txid = node.rpc('sendrawtransaction', good)
        sent.append({'branch': branch, 'index': i, 'txid': txid})
    return sent


def audit(pq, funding, mined, sent):
    by_id = {t['txid']: t for t in mined['tx']}
    indices = set()
    for row in sent:
        tx = by_id[row['txid']]
        check(tx['version'] == 2 and tx['locktime'] == 0 and len(tx['vin']) == len(tx['vout']) == 1, 'mined transaction shape')
        vin, out = tx['vin'][0], tx['vout'][0]
        check(vin['txid'] == funding['txid'] and vin['sequence'] == 0xffffffff and vin['scriptSig']['hex'] == '', 'mined input')
        n = vin['vout']
        check(n not in indices, 'duplicate mined outpoint')
        indices.add(n)
        prev = funding['vout'][n]
        stack = [bytes.fromhex(x) for x in vin['txinwitness']]
        check(len(stack) == 50 and stack[0][-1] == 1, 'mined witness framing or sighash type')
        pk, sig, script = b''.join(stack[1:18]), b''.join(stack[18:-1]), stack[-1]
        check(stack[1:-1] == parts(pk)+parts(sig) and len(pk) == PK and len(sig) == SIG, 'noncanonical signature or key chunks')
        check(len(script) == 93 and script[:25] == bytes([109])*24 + bytes([32]) and script[25:57] == h(pk), 'mined PQ commitment')
        check(script[57:59] == bytes([117,33]) and script[59] in (2,3) and script[-1] == 172, 'mined classical script')
        check(bytes.fromhex(prev['scriptPubKey']['hex']) == bytes([0,32]) + h(script), 'funding output commitment')
        point, amount, paid = prevout(vin['txid'], n), sats(prev['value']), sats(out['value'])
        program = bytes.fromhex(out['scriptPubKey']['hex'])
        check(amount-paid == FEE, 'unexpected mined fee')
        output = txout(paid, program)
        d = digest(point, script, amount, output)
        check(pq.valid(pk, d, sig), 'mined PQ authorization failed')
        check(not pq.valid(pk, digest(point, script, amount+1, output), sig), 'changed funding amount accepted')
        check(not pq.valid(pk, digest(point, script, amount, txout(paid+1, program)), sig), 'changed payment amount accepted')
        check(not pq.valid(pk, d, bytes([sig[0]^1])+sig[1:]), 'changed PQ signature accepted')
    return len(indices)


def main():
    pq = PQ()
    if len(sys.argv) == 4 and sys.argv[1] == 'restore':
        seed = sys.stdin.buffer.read()
        check(len(seed) == 64, 'backup length')
        print(json.dumps(restore(Node(sys.argv[2], sys.argv[3]), pq, seed)))
        return
    seed = secrets.token_bytes(64)
    _, _, key, pk, sk = child(pq, seed, 0, 0)
    d = h(b'regtest signer preflight')
    check(ecdsa(key, d)[-1] == 1 and pq.valid(pk, d, pq.sign(sk, d)), 'preflight signing')
    with tempfile.TemporaryDirectory(prefix='survey_seed_receipt_') as datadir:
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        node = Node(datadir, port)
        proc = subprocess.Popen(['bitcoind', *node.options, '-listen=0', '-networkactive=0', '-dnsseed=0', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            node.rpc('getblockcount', wait=True)
            version = node.rpc('getnetworkinfo')['subversion']
            node.rpc('createwallet', 'fixture')
            miner = node.rpc('getnewaddress', wallet=True)
            node.rpc('generatetoaddress', 101, miner)
            expected = {(0,0), (0,22), (1,1), (1,24)}
            targets = {}
            expected_programs = {}
            for j, path in enumerate(sorted(expected)):
                program = child(pq, seed, *path)[0].hex()
                address = node.rpc('decodescript', program)['address']
                targets[address] = (j+2)/100
                expected_programs[path] = program
            fundid = node.rpc('sendmany', '', json.dumps(targets), wallet=True)
            block = node.rpc('generatetoaddress', 1, miner)[0]
            funding = next(t for t in node.rpc('getblock', block, 2)['tx'] if t['txid'] == fundid)
            sent = json.loads(run([sys.executable, str(Path(__file__).resolve()), 'restore', datadir, str(port)], seed, timeout=100))
            check(len(sent) == len(expected) and {(r['branch'],r['index']) for r in sent} == expected, 'wrong paths recovered')
            tip = node.rpc('generatetoaddress', 1, miner)[0]
            mined = node.rpc('getblock', tip, 2)
            count = audit(pq, funding, mined, sent)
            for row in sent:
                tx = next(t for t in mined['tx'] if t['txid'] == row['txid'])
                prev = funding['vout'][tx['vin'][0]['vout']]
                check(prev['scriptPubKey']['hex'] == expected_programs[row['branch'],row['index']], 'path attributed to wrong coin')
            check(count == 4, 'incomplete mined receipt')
            print(json.dumps({'status':'PASS', 'bitcoin_core':version, 'liboqs':pq.version, 'openssl':run(['openssl','version']).decode().strip(), 'profile':PROFILE.rstrip(b'\x00').decode(), 'scan_inclusive':[0,LIMIT], 'paths':sorted(expected), 'mined_distinct_spends':count, 'verified_mined_pq_signatures':count, 'changed_input_amount_rejections':count, 'changed_payment_amount_rejections':count, 'changed_pq_signature_rejections':count, 'core_wrong_ec_rejections':count, 'core_changed_pq_only_policy_acceptances':count, 'scope':'Private regtest, bounded UTXO discovery, software signer and independent PQ verification.'}, sort_keys=True))
        finally:
            if proc.poll() is None:
                try:
                    node.rpc('stop')
                except (RuntimeError, subprocess.TimeoutExpired):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
