#!/usr/bin/env python3
# Red-Team: exposed-key rate limits (Hourglass-style) must not classify by script template.
# Spends eight scriptPubKey forms that each reveal a secp256k1 key and need one ECDSA
# signature, inside Bitcoin Core regtest blocks built with generateblock (consensus only).
# Compares Core's Solver label (decodescript type) with a key-push classifier.
# Pure-Python ECDSA and legacy sighash; no wallet required.
import base64, glob, hashlib, json, os, secrets, shutil, socket, subprocess, tempfile, time
import urllib.request, urllib.error
from decimal import Decimal

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def padd(a, b):
    if a is None: return b
    if b is None: return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0: return None
    if a == b:
        l = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        l = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (l * l - a[0] - b[0]) % P
    return (x, (l * (a[0] - x) - a[1]) % P)

def pmul(k, pt=G):
    r = None
    while k:
        if k & 1: r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r

def key(label):
    d = int.from_bytes(hashlib.sha256(b'sitoshi-redteam-hourglass/' + label.encode()).digest(), 'big') % N
    return d, pmul(d)

def enc(pt, form):
    x = pt[0].to_bytes(32, 'big'); y = pt[1].to_bytes(32, 'big')
    if form == 'c': return bytes([2 + (pt[1] & 1)]) + x
    if form == 'u': return bytes([4]) + x + y
    return bytes([6 + (pt[1] & 1)]) + x + y

def der_int(v):
    b = v.to_bytes((v.bit_length() + 7) // 8, 'big')
    if b[0] & 0x80: b = bytes([0]) + b
    return bytes([2, len(b)]) + b

def sign(d, z32):
    z = int.from_bytes(z32, 'big')
    while True:
        k = secrets.randbelow(N - 1) + 1
        r = pmul(k)[0] % N
        s = pow(k, N - 2, N) * (z + r * d) % N
        if r and s: break
    if s > N // 2: s = N - s
    body = der_int(r) + der_int(s)
    return bytes([0x30, len(body)]) + body + bytes([1])

def push(b):
    assert len(b) < 0x4c
    return bytes([len(b)]) + b

def varint(n):
    assert n < 0xfd
    return bytes([n])

def ser_tx(prev_txid_hex, vout, script_sig, value, spk):
    return ((2).to_bytes(4, 'little') + varint(1) + bytes.fromhex(prev_txid_hex)[::-1]
            + vout.to_bytes(4, 'little') + varint(len(script_sig)) + script_sig
            + (0xffffffff).to_bytes(4, 'little') + varint(1) + value.to_bytes(8, 'little')
            + varint(len(spk)) + spk + (0).to_bytes(4, 'little'))

def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()

OUT_SPK = bytes([0x51])

def spend(prev_txid, value_in, spk, d, multisig):
    value = value_in - 20000
    z = dsha(ser_tx(prev_txid, 0, spk, value, OUT_SPK) + (1).to_bytes(4, 'little'))
    ss = (bytes([0]) if multisig else b'') + push(sign(d, z))
    return ser_tx(prev_txid, 0, ss, value, OUT_SPK).hex()

def variants(pt):
    c, u, h = enc(pt, 'c'), enc(pt, 'u'), enc(pt, 'h')
    return [
        ('p2pk_compressed', push(c) + bytes([0xac]), False),
        ('p2pk_uncompressed', push(u) + bytes([0xac]), False),
        ('p2pk_hybrid_0x06_0x07', push(h) + bytes([0xac]), False),
        ('p2pk_pushdata1', bytes([0x4c, 33]) + c + bytes([0xac]), False),
        ('p2pk_pushdata2', bytes([0x4d, 33, 0]) + c + bytes([0xac]), False),
        ('nop_prefixed_p2pk', bytes([0x61]) + push(c) + bytes([0xac]), False),
        ('checksigverify_true', push(c) + bytes([0xad, 0x51]), False),
        ('bare_multisig_1of1', bytes([0x51]) + push(c) + bytes([0x51, 0xae]), True),
    ]

def pushes(spk):
    i, out = 0, []
    while i < len(spk):
        op = spk[i]; i += 1
        if 0 < op < 0x4c: n = op
        elif op == 0x4c: n = spk[i]; i += 1
        elif op == 0x4d: n = int.from_bytes(spk[i:i + 2], 'little'); i += 2
        elif op == 0x4e: n = int.from_bytes(spk[i:i + 4], 'little'); i += 4
        else: continue
        out.append(spk[i:i + n]); i += n
    return out

def exposed_key(spk):
    # Proposed rule: any data push that is a 33/65-byte secp256k1 encoding, or a v1 32-byte program.
    if spk[:1] == bytes([0x6a]): return False
    if len(spk) == 34 and spk[0] == 0x51 and spk[1] == 32: return True
    for b in pushes(spk):
        if (len(b) == 33 and b[0] in (2, 3)) or (len(b) == 65 and b[0] in (4, 6, 7)):
            return True
    return False

class RPCError(Exception):
    pass

def free_port():
    s = socket.socket(); s.bind(('127.0.0.1', 0)); p = s.getsockname()[1]; s.close()
    return p

def find_bitcoind():
    p = shutil.which('bitcoind')
    if p: return p
    for pat in ('/usr/local/bin/bitcoind', '/opt/*/bin/bitcoind', '/root/*/bin/bitcoind', '/workspace/**/bin/bitcoind'):
        hits = glob.glob(pat, recursive=True)
        if hits: return hits[0]
    raise SystemExit('FAIL bitcoind not found')

class Node:
    def __init__(self):
        self.dir = tempfile.mkdtemp(prefix='sitoshi-hourglass-')
        self.port = free_port()
        args = [find_bitcoind(), '-regtest', '-datadir=' + self.dir, '-rpcport=%d' % self.port,
                '-port=%d' % free_port(), '-listen=0', '-server=1', '-printtoconsole=0']
        self.proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        deadline = time.time() + 90
        while True:
            if self.proc.poll() is not None:
                raise SystemExit('FAIL bitcoind exited: ' + self.proc.stderr.read().decode()[-500:])
            try:
                self.ver = self.rpc('getnetworkinfo')['subversion']
                break
            except Exception:
                if time.time() > deadline: raise
                time.sleep(0.5)

    def rpc(self, method, *params):
        cookie = open(os.path.join(self.dir, 'regtest', '.cookie')).read().strip()
        req = urllib.request.Request('http://127.0.0.1:%d/' % self.port,
            data=json.dumps({'jsonrpc': '1.0', 'id': 'rt', 'method': method, 'params': list(params)}).encode(),
            headers={'Authorization': 'Basic ' + base64.b64encode(cookie.encode()).decode(),
                     'Content-Type': 'application/json'})
        try:
            body = urllib.request.urlopen(req, timeout=300).read()
        except urllib.error.HTTPError as e:
            body = e.read()
        r = json.loads(body, parse_float=Decimal)
        if r.get('error'): raise RPCError(r['error'])
        return r['result']

    def stop(self):
        try: self.rpc('stop')
        except Exception: pass
        try: self.proc.wait(timeout=60)
        except Exception: self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)

def desc(node, spk):
    d = 'raw(%s)' % spk.hex()
    return d + '#' + node.rpc('getdescriptorinfo', d)['checksum']

def classifier_controls():
    h20 = bytes(range(20)); h32 = bytes(range(32))
    ctl = {
        'p2pkh': (bytes([0x76, 0xa9]) + push(h20) + bytes([0x88, 0xac]), False),
        'p2wpkh': (bytes([0x00]) + push(h20), False),
        'p2sh': (bytes([0xa9]) + push(h20) + bytes([0x87]), False),
        'p2wsh': (bytes([0x00]) + push(h32), False),
        'p2tr': (bytes([0x51]) + push(h32), True),
        'op_return_33B': (bytes([0x6a]) + push(bytes([2]) + h32), False),
    }
    out = {}
    for k, (spk, want) in ctl.items():
        got = exposed_key(spk)
        assert got == want, (k, got)
        out[k] = got
    return out

def main():
    d, pt = key('exposed')
    wd, _ = key('wrong-key')
    vs = variants(pt)
    res = {'classifier_controls': classifier_controls(), 'variants': {}}
    node = Node()
    res['node'] = node.ver
    try:
        coins = []
        for name, spk, ms in vs + [('control_wrong_key', vs[0][1], False)]:
            bh = node.rpc('generatetodescriptor', 1, desc(node, spk))[0]
            cb = node.rpc('getblock', bh, 2)['tx'][0]
            out = cb['vout'][0]
            assert out['scriptPubKey']['hex'] == spk.hex(), name
            coins.append((name, spk, ms, cb['txid'], int(out['value'] * 100000000)))
        sink = desc(node, OUT_SPK)
        node.rpc('generatetodescriptor', 101, sink)
        for name, spk, ms, txid, val in coins:
            raw = spend(txid, val, spk, wd if name == 'control_wrong_key' else d, ms)
            label = node.rpc('decodescript', spk.hex())['type']
            try:
                pol = node.rpc('testmempoolaccept', [raw])[0]
                policy = 'accepted' if pol.get('allowed') else pol.get('reject-reason')
            except RPCError as e:
                policy = 'rpc-error: ' + str(e)[:120]
            try:
                node.rpc('generateblock', sink, [raw]); mined, err = True, None
            except RPCError as e:
                mined, err = False, str(e)[:160]
            res['variants'][name] = {'spk_hex': spk.hex(), 'spk_B': len(spk), 'spend_tx_B': len(raw) // 2,
                'core_solver_type': label, 'key_push_classifier': exposed_key(spk),
                'default_policy': policy, 'mined_with_one_ecdsa_sig': mined, 'block_error': err}
    finally:
        node.stop()
    V = res['variants']
    names = [v[0] for v in vs]
    assert all(V[n]['mined_with_one_ecdsa_sig'] for n in names), V
    assert not V['control_wrong_key']['mined_with_one_ecdsa_sig'], V['control_wrong_key']
    for n in ('p2pk_pushdata1', 'p2pk_pushdata2', 'nop_prefixed_p2pk', 'checksigverify_true', 'bare_multisig_1of1'):
        assert V[n]['core_solver_type'] != 'pubkey', n
    assert V['p2pk_compressed']['core_solver_type'] == 'pubkey'
    assert all(V[n]['key_push_classifier'] for n in names)
    res['template_misses'] = [n for n in names if V[n]['core_solver_type'] != 'pubkey']
    res['policy_rejected_but_block_valid'] = [n for n in names if V[n]['default_policy'] != 'accepted']
    res['scope'] = ('Regtest consensus via generateblock; one key, one ECDSA signature per spend. '
                    'Template = Core Solver PUBKEY type. No mainnet UTXO census; P2PKH reuse is out of scope.')
    print(json.dumps(res, indent=1, default=str))
    print('PASS %d exposed-key forms block-valid, %d escape the pubkey template, key-push classifier flags all, wrong key rejected'
          % (len(names), len(res['template_misses'])))

if __name__ == '__main__':
    main()
