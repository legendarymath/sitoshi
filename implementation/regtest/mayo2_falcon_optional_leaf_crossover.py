"""Measure the cost of preserving a MAYO-2/Falcon spending choice at funding.

Run from the repository with python3 implementation/regtest/mayo2_falcon_optional_leaf_crossover.py.
Synthetic funding, BIP341 output commitments and script-path digests, stock PQ
signatures, and a lab-only key-reference interpreter. OP_RETURN leaves keep the
experiment fail-closed under today's tapscript. Core independently decodes the
transactions. This measures serialized weight, not consensus acceptance or CPU.
"""
import base64
import contextlib
import functools
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import subprocess
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'mayo2_falcon_optional_leaf_crossover.json'
FALCON = 'Falcon-padded-512'
MAYO = 'MAYO-2'
SCHEMES = (FALCON, MAYO)
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
AMOUNT = 100000
SEQUENCE = bytes.fromhex('fdffffff')
VERSION = (2).to_bytes(4, 'little')
LOCK = bytes(4)
RECIPIENT = bytes.fromhex('0014') + bytes.fromhex('43') * 20


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def tag(label, data):
    prefix = sha(label.encode('ascii'))
    return sha(prefix + prefix + data)


def compact(n):
    require(0 <= n <= 0xffffffff, 'unsupported CompactSize')
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def item(data):
    return compact(len(data)) + data


def output(amount, spk):
    return amount.to_bytes(8, 'little') + item(spk)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if a == b:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def multiply(k, point):
    total = None
    while k:
        if k & 1:
            total = add(total, point)
        point = add(point, point)
        k >>= 1
    return total


@functools.lru_cache(maxsize=32)
def tap_output(root):
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3 + 7) % P, (P + 1) // 4, P)
    require(y * y % P == (x**3 + 7) % P, 'invalid internal point')
    tweak = int.from_bytes(tag('TapTweak', INTERNAL + root), 'big')
    require(tweak < N, 'invalid TapTweak')
    point = add((x, y if y % 2 == 0 else P - y), multiply(tweak, G))
    require(point is not None, 'point at infinity')
    return b'\x51\x20' + point[0].to_bytes(32, 'big'), point[1] & 1


def script_for(name, pk):
    # Fixed-width leaf. The local interpreter binds the algorithm and key.
    return b'\x6a\x20' + tag('Sitoshi/OptionalPQLeaf', item(name.encode('ascii')) + item(pk))


def leaf(script):
    return tag('TapLeaf', b'\xc0' + item(script))


def branch(a, b):
    return tag('TapBranch', min(a, b) + max(a, b))


def policy(scripts, name, dual):
    other = MAYO if name == FALCON else FALCON
    h = leaf(scripts[name])
    sibling = leaf(scripts[other]) if dual else b''
    spk, parity = tap_output(branch(h, sibling) if dual else h)
    return spk, bytes([0xc0 | parity]) + INTERNAL + sibling


def check_control(spk, script, control):
    require(len(control) in (33, 65), 'unexpected control size')
    require(control[1:33] == INTERNAL, 'unexpected internal key')
    h = leaf(script)
    if len(control) == 65:
        h = branch(h, control[33:])
    derived, parity = tap_output(h)
    require(derived == spk and control[0] == 0xc0 | parity, 'control mismatch')


def funding_id(spk):
    # A synthetic parent with 64 equal outputs. Both dual-policy spends use
    # this identical transaction id, amount and script at each output index.
    txin = sha(b'synthetic funding prevout') + bytes(4) + item(b'') + SEQUENCE
    raw = VERSION + compact(1) + txin + compact(64) + output(AMOUNT, spk) * 64 + LOCK
    return hash256(raw)


class Payment:
    def __init__(self, parent, spk, n):
        self.spk = spk
        self.n = n
        prevouts = [parent + i.to_bytes(4, 'little') for i in range(n)]
        self.out = output(AMOUNT * n - 1000, RECIPIENT)
        ins = b''.join(p + item(b'') + SEQUENCE for p in prevouts)
        self.body = compact(n) + ins + compact(1) + self.out
        self.stripped = VERSION + self.body + LOCK
        self.common = (b'\x00' + VERSION + LOCK + sha(b''.join(prevouts))
                       + sha(AMOUNT.to_bytes(8, 'little') * n) + sha(item(spk) * n)
                       + sha(SEQUENCE * n))

    def digest(self, i, script, out=None):
        # Epoch 0, SIGHASH_DEFAULT, ext_flag=1, no annex, no OP_CODESEPARATOR.
        end = (sha(self.out if out is None else out) + b'\x02' + i.to_bytes(4, 'little')
               + leaf(script) + b'\x00' + b'\xff' * 4)
        return tag('TapSighash', b'\x00' + self.common + end)

    def serialize(self, stacks):
        witnesses = b''.join(compact(len(s)) + b''.join(item(v) for v in s) for s in stacks)
        return VERSION + b'\x00\x01' + self.body + witnesses + LOCK


def verify_stacks(payment, stacks, name, verifier):
    require(len(stacks) == payment.n, 'input count')
    pk = None
    for i, (disclosure, signature, script, control) in enumerate(stacks):
        if i == 0:
            require(len(disclosure) == verifier.details['length_public_key'], 'missing first key')
            pk = disclosure
        else:
            require(disclosure == b'', 'expected empty prior-key reference')
        require(script == script_for(name, pk), 'key commitment mismatch')
        check_control(payment.spk, script, control)
        require(verifier.verify(payment.digest(i, script), signature, pk), 'signature mismatch')


def must_reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError('invalid control accepted')


@contextlib.contextmanager
def local_core():
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind is required on PATH')
    with tempfile.TemporaryDirectory(prefix='pq-optional-leaf-') as directory:
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        cookie = Path(directory) / 'regtest' / '.cookie'
        args = [binary, '-regtest', '-datadir=' + directory, '-server=1', '-listen=0',
                '-networkactive=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
                '-rpcport=' + str(port), '-disablewallet=1', '-printtoconsole=0']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)

        def rpc(method, params):
            token = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=15)
            try:
                body = json.dumps({'id': 1, 'method': method, 'params': params})
                conn.request('POST', '/', body, {'Authorization': 'Basic ' + token,
                                                 'Content-Type': 'application/json'})
                response = json.loads(conn.getresponse().read())
                if response.get('error'):
                    raise RuntimeError(str(response['error']))
                return response['result']
            finally:
                conn.close()

        try:
            deadline = time.monotonic() + 45
            while True:
                require(proc.poll() is None, 'bitcoind exited before startup')
                try:
                    chain = rpc('getblockchaininfo', [])['chain']
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            require(chain == 'regtest', 'unexpected chain')
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def measure(rpc, name, signer, verifier, pk, script, control, payment):
    stacks = []
    for i in range(payment.n):
        sig = signer.sign(payment.digest(i, script))
        require(len(sig) == verifier.details['length_signature'], 'expected fixed-size signature')
        stacks.append((pk if i == 0 else b'', sig, script, control))
    verify_stacks(payment, stacks, name, verifier)
    if payment.n == 1:
        bad_out = output(AMOUNT - 1001, RECIPIENT)
        require(not verifier.verify(payment.digest(0, script, bad_out), stacks[0][1], pk),
                'changed amount verified')
        blank = [(b'', *stacks[0][1:])]
        must_reject(lambda: verify_stacks(payment, blank, name, verifier))
        bad_control = bytes([control[0] ^ 1]) + control[1:]
        must_reject(lambda: check_control(payment.spk, script, bad_control))
        if len(control) == 65:
            bad_sibling = control[:-1] + bytes([control[-1] ^ 1])
            must_reject(lambda: check_control(payment.spk, script, bad_sibling))
    raw = payment.serialize(stacks)
    decoded = rpc('decoderawtransaction', [raw.hex(), True])
    wu = 3 * len(payment.stripped) + len(raw)
    require((decoded['weight'], decoded['size'], decoded['vsize']) ==
            (wu, len(raw), (wu + 3) // 4), 'Core size disagreement')
    require(decoded['txid'] == hash256(payment.stripped)[::-1].hex(), 'Core txid disagreement')
    require(decoded['hash'] == hash256(raw)[::-1].hex(), 'Core wtxid disagreement')
    require(len(decoded['vin']) == len(stacks), 'Core input count')
    for vin, stack in zip(decoded['vin'], stacks):
        require(vin['txinwitness'] == [v.hex() for v in stack], 'Core witness disagreement')
    return {'WU': wu, 'vsize': decoded['vsize'], 'serialized_bytes': len(raw),
            'stripped_bytes': len(payment.stripped), 'control_bytes_per_input': len(control),
            'txid': decoded['txid'], 'wtxid': decoded['hash']}


def crossover(rows, left, right):
    wins = [r['inputs'] for r in rows if r[left]['WU'] < r[right]['WU']]
    ties = [r['inputs'] for r in rows if r[left]['WU'] == r[right]['WU']]
    return {'first_strict_win_inputs': min(wins, default=None), 'winning_widths': wins,
            'tied_widths': ties}


def main():
    rows = []
    with local_core() as rpc, contextlib.ExitStack() as ctx:
        core_version = rpc('getnetworkinfo', [])['version']
        signers = {a: ctx.enter_context(oqs.Signature(a)) for a in SCHEMES}
        verifiers = {a: ctx.enter_context(oqs.Signature(a)) for a in SCHEMES}
        keys = {a: signers[a].generate_keypair() for a in SCHEMES}
        scripts = {a: script_for(a, keys[a]) for a in SCHEMES}
        cases = [('fixed_falcon', FALCON, False), ('fixed_mayo', MAYO, False),
                 ('dual_falcon', FALCON, True), ('dual_mayo', MAYO, True)]
        policies = {label: policy(scripts, a, dual) for label, a, dual in cases}
        require(policies['dual_falcon'][0] == policies['dual_mayo'][0], 'dual output mismatch')
        parents = {label: funding_id(spk) for label, (spk, _) in policies.items()}
        for n in range(1, 65):
            row = {'inputs': n}
            for label, a, _ in cases:
                spk, control = policies[label]
                payment = Payment(parents[label], spk, n)
                row[label] = measure(rpc, a, signers[a], verifiers[a], keys[a], scripts[a], control, payment)
            require(row['dual_falcon']['txid'] == row['dual_mayo']['txid'], 'dual alternatives differ outside witness')
            require(row['dual_falcon']['wtxid'] != row['dual_mayo']['wtxid'], 'dual witnesses unexpectedly equal')
            for scheme in ('falcon', 'mayo'):
                delta = row['dual_' + scheme]['WU'] - row['fixed_' + scheme]['WU']
                require(delta == n * 32, 'second leaf cost differs from serialized sibling bytes')
            rows.append(row)
    comparisons = {'dual_mayo_vs_fixed_falcon': crossover(rows, 'dual_mayo', 'fixed_falcon'),
                   'fixed_mayo_vs_fixed_falcon': crossover(rows, 'fixed_mayo', 'fixed_falcon'),
                   'dual_mayo_vs_dual_falcon': crossover(rows, 'dual_mayo', 'dual_falcon')}
    report = {'status': 'passed', 'architecture': platform.machine(), 'core_version': core_version,
              'liboqs_version': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
              'public_keys_hex': {a: pk.hex() for a, pk in keys.items()},
              'funding_txids': {label: h[::-1].hex() for label, h in parents.items()},
              'comparisons': comparisons, 'rows': rows,
              'scope': 'Single wallet, one enrolled key per scheme, synthetic funding. The lab interpreter uses an empty item after the first full key. Dual paths share outpoints and outputs. Stock Core decodes transactions; stock liboqs verifies signatures. Weight is BIP141 serialized weight. The R6.5 work charge, deployment, relay admission and hardware timing are outside this test.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        temp_path = Path(stream.name)
    try:
        temp_path.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temp_path.read_text(encoding='utf-8')) == report, 'dataset readback mismatch')
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'passed', 'dataset': str(DATASET.relative_to(ROOT)),
                      'core_decodes': len(rows) * len(cases), 'first_strict_win_inputs':
                      {k: v['first_strict_win_inputs'] for k, v in comparisons.items()},
                      'WU_at_64': {label: rows[-1][label]['WU'] for label, _, _ in cases}}))


if __name__ == '__main__':
    main()
