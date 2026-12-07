"""Stock-Core restore and witness receipts. All keys are public regtest fixtures.

Run with python3 and Bitcoin Core on PATH. Each restore subprocess receives the
backup seed, derivation coordinates and public transaction data. It receives no
private child key, previously derived opening, or signing-wallet connection.
"""
import ctypes as c
import ctypes.util
import hashlib
import hmac
import json
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARD = 1 << 31
VALUE = 1000000
SPONSOR = 100000
ROLLOVER_FEE = 4500
SPEND_FEE = 1000
FIXTURE = hashlib.sha512(b'Sitoshi public stock-Core restore receipt v1').digest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def dsha(data):
    return sha(sha(data))


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def item(data):
    require(len(data) < 253, 'fixture exceeds one-byte CompactSize')
    return bytes([len(data)]) + data


def b58check(payload):
    raw = payload + dsha(payload)[:4]
    n = int.from_bytes(raw, 'big')
    digits = ''
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    while n:
        n, rem = divmod(n, 58)
        digits = alphabet[rem] + digits
    return '1' * (len(raw) - len(raw.lstrip(b'\0'))) + digits


class EC:
    """Use the host libcrypto EC API directly. No key-file parser is involved."""
    def __init__(self):
        path = ctypes.util.find_library('crypto')
        require(path, 'libcrypto unavailable')
        self.lib = c.CDLL(path)
        ptr, buf, integer = c.c_void_p, c.c_char_p, c.c_int
        signatures = {
            'OBJ_txt2nid': (integer, [buf]),
            'EC_KEY_new_by_curve_name': (ptr, [integer]),
            'EC_KEY_get0_group': (ptr, [ptr]),
            'EC_KEY_set_private_key': (integer, [ptr, ptr]),
            'EC_KEY_set_public_key': (integer, [ptr, ptr]),
            'BN_bin2bn': (ptr, [buf, integer, ptr]),
            'EC_POINT_new': (ptr, [ptr]),
            'EC_POINT_mul': (integer, [ptr, ptr, ptr, ptr, ptr, ptr]),
            'EC_POINT_point2oct': (c.c_size_t, [ptr, ptr, integer, ptr, c.c_size_t, ptr]),
            'ECDSA_sign': (integer, [integer, buf, integer, ptr, c.POINTER(c.c_uint), ptr]),
            'EC_POINT_free': (None, [ptr]),
            'BN_clear_free': (None, [ptr]),
            'EC_KEY_free': (None, [ptr])}
        for name, (result, args) in signatures.items():
            fn = getattr(self.lib, name)
            fn.restype, fn.argtypes = result, args
        self.curve = self.lib.OBJ_txt2nid(b'secp256k1')
        require(self.curve > 0, 'libcrypto lacks secp256k1')

    def apply(self, scalar, digest=None):
        lib = self.lib
        require(0 < scalar < N, 'secret scalar outside curve order')
        key = lib.EC_KEY_new_by_curve_name(self.curve)
        require(key, 'EC key allocation failed')
        bn = point = None
        try:
            group = lib.EC_KEY_get0_group(key)
            require(group, 'missing EC group')
            point = lib.EC_POINT_new(group)
            bn = lib.BN_bin2bn(scalar.to_bytes(32, 'big'), 32, None)
            require(point and bn, 'EC allocation failed')
            require(lib.EC_POINT_mul(group, point, bn, None, None, None) == 1, 'EC multiplication failed')
            if digest is None:
                out = c.create_string_buffer(33)
                require(lib.EC_POINT_point2oct(group, point, 2, out, 33, None) == 33, 'compressed public key')
                return out.raw
            require(len(digest) == 32, 'BIP143 digest length')
            require(lib.EC_KEY_set_private_key(key, bn) == 1, 'private key setup')
            require(lib.EC_KEY_set_public_key(key, point) == 1, 'public key setup')
            out = c.create_string_buffer(80)
            size = c.c_uint()
            require(lib.ECDSA_sign(0, digest, 32, out, c.byref(size), key) == 1, 'ECDSA signing failed')
            return low_s(out.raw[:size.value])
        finally:
            lib.EC_POINT_free(point)
            lib.BN_clear_free(bn)
            lib.EC_KEY_free(key)


def low_s(der):
    require(len(der) >= 8 and der[0] == 48 and der[1] == len(der) - 2 and der[2] == 2, 'ECDSA sequence')
    end = 4 + der[3]
    require(end + 2 < len(der) and der[end] == 2 and end + 2 + der[end + 1] == len(der), 'ECDSA integer lengths')
    r = int.from_bytes(der[4:end], 'big')
    s = int.from_bytes(der[end+2:], 'big')
    require(0 < r < N and 0 < s < N, 'ECDSA scalar range')
    def integer(x):
        raw = x.to_bytes((x.bit_length() + 7) // 8, 'big')
        return b'\x02' + item((b'\0' if raw[0] & 128 else b'') + raw)
    return b'\x30' + item(integer(r) + integer(min(s, N-s)))


def master(seed):
    raw = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    return int.from_bytes(raw[:32], 'big'), raw[32:]


def child_key(ec, seed, branch, index):
    key, chain = master(seed)
    for i in (84 | HARD, 1 | HARD, 0 | HARD, branch, index):
        prefix = b'\0' + key.to_bytes(32, 'big') if i & HARD else ec.apply(key)
        raw = hmac.digest(chain, prefix + i.to_bytes(4, 'big'), 'sha512')
        tweak = int.from_bytes(raw[:32], 'big')
        key, chain = (key + tweak) % N, raw[32:]
        require(tweak < N and key, 'invalid BIP32 fixture child')
    return key


def opening(seed, index):
    return hmac.digest(seed, b'Sitoshi/regtest/rollover-opening/v1\0' + index.to_bytes(4, 'big'), 'sha256')


def payout(ec, seed, index, locked):
    key = child_key(ec, seed, 1, index)
    secret = opening(seed, index)
    script = (b'\xa8' + item(sha(secret)) + b'\x88' if locked else b'') + item(ec.apply(key)) + b'\xac'
    return key, secret, script


def restore(req):
    seed, index, locked = bytes.fromhex(req['backup']), req['index'], req['locked']
    key, secret, script = payout(ec := EC(), seed, index, locked)
    program = b'\x00\x20' + sha(script)
    if program.hex() != req['funded_program']:
        return {'status': 'derivation does not match funded output'}
    prev = bytes.fromhex(req['txid'])[::-1] + u32(req['vout'])
    sequence = u32(0xfffffffd)
    output = u64(req['amount_sat'] - SPEND_FEE) + item(bytes.fromhex(req['destination_script']))
    preimage = (u32(2) + dsha(prev) + dsha(sequence) + prev + item(script) + u64(req['amount_sat'])
                + sequence + dsha(output) + u32(0) + u32(1))
    sig = ec.apply(key, dsha(preimage)) + b'\x01'
    witness = [sig] + ([secret] if locked else []) + [script]
    raw = (u32(2) + b'\x00\x01\x01' + prev + b'\x00' + sequence + b'\x01' + output
           + bytes([len(witness)]) + b''.join(item(x) for x in witness) + u32(0))
    return {'status': 'signed', 'raw': raw.hex()}


def worker(req):
    proc = subprocess.run([sys.executable, os.path.abspath(__file__), '--restore'], input=json.dumps(req),
                          text=True, capture_output=True, timeout=25)
    require(proc.returncode == 0, 'fresh restore failed: ' + proc.stderr[-1800:])
    return json.loads(proc.stdout)


def btc(sats):
    return format(Decimal(sats) / Decimal(100000000), '.8f')


def sat(amount):
    value = Decimal(amount) * 100000000
    require(value == int(value), 'fractional satoshi')
    return int(value)


def audit(rpc):
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    version = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'sponsor')
    def address():
        return rpc('getnewaddress', '', 'bech32')
    miner = address()
    def mine(txids):
        blockhash = rpc('generatetoaddress', 1, miner)[0]
        block = rpc('getblock', blockhash, 2)
        selected = {tx['txid']: tx for tx in block['tx'] if tx['txid'] in txids}
        require(set(selected) == set(txids), 'expected transaction absent from mined block')
        return blockhash, selected
    rpc('generatetoaddress', 101, miner)
    ec = EC()
    k, chain = master(FIXTURE)
    tprv = b58check(bytes.fromhex('04358394') + bytes(9) + chain + b'\0' + k.to_bytes(32, 'big'))
    owner_addrs, wifs, scripts, payout_addrs = [], [], [], []
    for i in range(2):
        desc = f'wpkh({tprv}/84h/1h/0h/0/{i})'
        checked = desc + '#' + rpc('getdescriptorinfo', desc)['checksum']
        owner_addrs.append(rpc('deriveaddresses', checked)[0])
        owner_key = child_key(ec, FIXTURE, 0, i)
        wifs.append(b58check(b'\xef' + owner_key.to_bytes(32, 'big') + b'\x01'))
        _, _, script = payout(ec, FIXTURE, i, bool(i))
        scripts.append(script)
        payout_addrs.append(rpc('decodescript', '0020' + sha(script).hex())['address'])
    sponsor, change, destination = address(), address(), address()
    funding_id = rpc('sendmany', '', {owner_addrs[0]: btc(VALUE), owner_addrs[1]: btc(VALUE), sponsor: btc(SPONSOR)})
    _, funded = mine([funding_id])
    def findout(tx, addr, expected):
        matches = [o for o in tx['vout'] if o['scriptPubKey'].get('address') == addr]
        require(len(matches) == 1 and sat(matches[0]['value']) == expected, 'funded amount or destination mismatch')
        return matches[0]
    ins = [{'txid': funding_id, 'vout': findout(funded[funding_id], a, v)['n']}
           for a, v in zip(owner_addrs + [sponsor], [VALUE, VALUE, SPONSOR])]
    outputs = {payout_addrs[0]: btc(VALUE), payout_addrs[1]: btc(VALUE), change: btc(SPONSOR - ROLLOVER_FEE)}
    unsigned = rpc('createrawtransaction', ins, outputs)
    partial = rpc('signrawtransactionwithkey', unsigned, wifs)
    require(not partial['complete'], 'sponsor authorization expected')
    signed = rpc('signrawtransactionwithwallet', partial['hex'])
    require(signed['complete'], 'rollover signatures incomplete')
    rollover_id = rpc('sendrawtransaction', signed['hex'])
    rollover_block, mined = mine([rollover_id])
    rollover = mined[rollover_id]
    require(len(rollover['vin']) == 3 and len(rollover['vout']) == 3, 'rollover shape')
    require(2 * VALUE + SPONSOR - sum(sat(o['value']) for o in rollover['vout']) == ROLLOVER_FEE, 'rollover fee')
    findout(rollover, change, SPONSOR - ROLLOVER_FEE)
    destination_script = rpc('getaddressinfo', destination)['scriptPubKey']
    receipts = []
    for i, addr in enumerate(payout_addrs):
        coin = findout(rollover, addr, VALUE)
        req = {'backup': FIXTURE.hex(), 'index': i, 'locked': bool(i), 'funded_program': coin['scriptPubKey']['hex'],
               'amount_sat': sat(coin['value']), 'txid': rollover_id, 'vout': coin['n'], 'destination_script': destination_script}
        bad = worker(dict(req, index=i+1))
        require(bad == {'status': 'derivation does not match funded output'}, 'wrong-index restore accepted')
        good = worker(req)
        require(good['status'] == 'signed', 'expected matching restore')
        check = rpc('testmempoolaccept', [good['raw']])[0]
        require(check['allowed'], 'Core rejected restored spend: ' + str(check))
        txid = rpc('sendrawtransaction', good['raw'])
        rpc('getmempoolentry', txid)
        tx = rpc('getrawtransaction', txid, True)
        require(tx['vin'][0]['txid'] == rollover_id and tx['vin'][0]['vout'] == coin['n'], 'restore outpoint')
        require(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['hex'] == destination_script and sat(tx['vout'][0]['value']) == VALUE-SPEND_FEE, 'restore payout')
        wit = [bytes.fromhex(x) for x in tx['vin'][0]['txinwitness']]
        require(wit[-1] == scripts[i] and len(wit) == 2+i, 'mempool witness shape')
        if i:
            require(wit[1] == opening(FIXTURE, i) and sha(wit[1]) == wit[-1][2:34], 'opening missing from mempool witness')
        receipts.append({'txid': txid, 'wtxid': tx['hash'], 'weight_wu': tx['weight'], 'signature_item_B': len(wit[0]),
                         'script_B': len(wit[-1]), 'opening_B_in_mempool': len(wit[1]) if i else 0})
    spend_block, spends = mine([r['txid'] for r in receipts])
    for r in receipts:
        confirmed = spends[r['txid']]
        require((confirmed['hash'], confirmed['weight']) == (r['wtxid'], r['weight_wu']), 'confirmed witness or weight changed')
    a, b = receipts
    delta = b['weight_wu'] - a['weight_wu']
    normalized = delta - (b['signature_item_B'] - a['signature_item_B'])
    structural = b['script_B'] - a['script_B'] + len(item(opening(FIXTURE, 1)))
    require(normalized == structural == 68, 'serialized witness delta disagrees with Core')
    return {'core': version, 'rollover_txid': rollover_id, 'rollover_block': rollover_block, 'spend_block': spend_block,
            'rollover_fee_sat': ROLLOVER_FEE, 'owner_payout_sat_each': VALUE, 'rollover_wu': rollover['weight'],
            'restored_spends': receipts, 'observed_delta_wu': delta, 'signature_adjusted_delta_wu': normalized,
            'wrong_index_stopped_before_signing': 2, 'scope': 'Public fixture. Stock P2WSH spending and local mempool visibility. PQ recovery and R6.5 block CPU require separate evidence.'}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-restore-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + tmp, '-rpcport=' + str(port)]
        def rpc(method, *args):
            values = [x if isinstance(x, str) else json.dumps(x) for x in args]
            cmd = ['bitcoin-cli', *common, '-rpcwait', '-rpcwaittimeout=30', method, *values]
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            require(p.returncode == 0, method + ': ' + p.stderr.strip())
            raw = p.stdout.strip()
            return json.loads(raw, parse_float=Decimal) if raw.startswith(('[', '{')) else raw
        logfile = Path(tmp) / 'node-console.log'
        with logfile.open('w') as log:
            proc = subprocess.Popen(['bitcoind', *common, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                                     '-server=1', '-fallbackfee=0.0002'], stdout=log, stderr=log)
            try:
                return audit(rpc)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


if __name__ == '__main__':
    if sys.argv[1:] == ['--restore']:
        print(json.dumps(restore(json.load(sys.stdin))))
    else:
        print(json.dumps(run(), sort_keys=True))
