"""Replay the public BIP-86 payment boundary on a disposable Bitcoin Core regtest.

The mnemonic is the published BIP-86 fixture. All wallet keys in this test are public
knowledge. Run without --archive for verification alone.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import socket
import stat
import struct
import subprocess
import tempfile
import time
from decimal import Decimal

import z3

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
PROJECTION = 'implementation/crypto/sr1_blinded_degree_projection_wire.py'
PROJECTION_WIRE = 'bc9524ef16bf295495eb9765b07795506c6e6a524e3d99ddf5f333c9406fa9f8'
P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def word(n):
    return n.to_bytes(32, 'big')


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    nx = (slope*slope - x - u) % P
    return nx, (slope*(x-nx) - y) % P


def mul(k, point=G):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, point)
        point = add(point, point)
        k >>= 1
    return acc


def compressed(point):
    x, y = point
    return bytes([2 + (y & 1)]) + word(x)


def wif(k):
    payload = b'\xef' + word(k) + b'\x01'
    number = int.from_bytes(payload + sha(sha(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while number:
        number, rem = divmod(number, 58)
        digits.append(alphabet[rem])
    return ''.join(reversed(digits))


def leaf(index):
    mnemonic = ('abandon ' * 11 + 'about').encode('ascii')
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048)
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k, chain = int.from_bytes(master[:32], 'big'), master[32:]
    check(0 < k < N, 'invalid master')
    for child in (0x80000056, 0x80000000, 0x80000000, 0, index):
        prefix = b'\x00' + word(k) if child >= 2**31 else compressed(mul(k))
        digest = hmac.digest(chain, prefix + struct.pack('>I', child), 'sha512')
        delta = int.from_bytes(digest[:32], 'big')
        k, chain = (k + delta) % N, digest[32:]
        check(delta < N and k != 0, 'invalid published-vector child')
    point = mul(k)
    internal = word(point[0])
    even = (point[0], point[1] if point[1] % 2 == 0 else P-point[1])
    tweak = int.from_bytes(tagged('TapTweak', internal), 'big')
    check(tweak < N, 'invalid TapTweak')
    output = add(even, mul(tweak))
    check(output is not None, 'point at infinity')
    return k, internal, b'\x51\x20' + word(output[0])


def schnorr(output_key, msg, sig):
    if len(sig) != 64 or len(output_key) != 32 or len(msg) != 32:
        return False
    x = int.from_bytes(output_key, 'big')
    r, s = int.from_bytes(sig[:32], 'big'), int.from_bytes(sig[32:], 'big')
    y2 = (x**3 + 7) % P
    y = pow(y2, (P+1)//4, P)
    if x >= P or r >= P or s >= N or y*y % P != y2:
        return False
    pub = (x, y if y % 2 == 0 else P-y)
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + output_key + msg), 'big') % N
    test = add(mul(s), mul((-e) % N, pub))
    return test is not None and test[1] % 2 == 0 and test[0] == r


def u32(n):
    return struct.pack('<I', n)


def amount(n):
    return struct.pack('<Q', n)


def short_string(data):
    check(len(data) < 253, 'fixture CompactSize range')
    return bytes([len(data)]) + data


def transaction(inputs, dest):
    seq = u32(0xfffffffd)
    output = amount(sum(i[1] for i in inputs) - 2000) + short_string(dest)
    base = u32(2) + bytes([len(inputs)]) + b''.join(p + b'\x00' + seq for p, _, _ in inputs)
    raw = base + b'\x01' + output + u32(0)
    common = (b'\x00\x00' + u32(2) + u32(0) + sha(b''.join(i[0] for i in inputs))
              + sha(b''.join(amount(i[1]) for i in inputs))
              + sha(b''.join(short_string(i[2]) for i in inputs)) + sha(seq * len(inputs)))
    return raw, common, output


def sighash(common, output, index):
    return tagged('TapSighash', common + sha(output) + b'\x00' + u32(index))


def solver_checks():
    # Model the fixed-width suffix fed to TapSighash. Output hashes are inputs to
    # this lemma. Bitcoin hash collision resistance is a separate assumption.
    a, b = z3.BitVecs('outputs_a outputs_b', 256)
    i, j = z3.BitVecs('wire_index_a wire_index_b', 32)
    zero = z3.BitVecVal(0, 8)
    def verdict(conditions, expected):
        solver = z3.Solver()
        solver.add(*conditions)
        result = solver.check()
        check(result == expected, 'unexpected Z3 verdict ' + str(result))
        return str(result)
    distinct = z3.Or(a != b, i != j)
    equality = z3.Concat(a, zero, i) == z3.Concat(b, zero, j)
    return {'distinct_fields_same_encoded_suffix': verdict([distinct, equality], z3.unsat),
            'omitted_index_control': verdict([a == b, i != j], z3.sat),
            'omitted_output_hash_control': verdict([a != b, i == j], z3.sat)}


def core_fixture(work):
    data = work / 'node'
    data.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    opts = ['-regtest', '-datadir=' + str(data), '-rpcport=' + str(port)]
    node = subprocess.Popen(['bitcoind', *opts, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    def rpc(method, *args, wallet=None):
        cmd = ['bitcoin-cli', *opts]
        if wallet is not None:
            cmd.append('-rpcwallet=' + wallet)
        for arg in (method, *args):
            cmd.append(arg if isinstance(arg, str) else json.dumps(arg, separators=(',', ':')))
        call = subprocess.run(cmd, capture_output=True, text=True, timeout=25)
        check(call.returncode == 0, method + ' failed ' + call.stderr[-600:])
        value = call.stdout.strip()
        try:
            return json.loads(value, parse_float=Decimal)
        except json.JSONDecodeError:
            return value
    try:
        end = time.monotonic() + 25
        while True:
            check(node.poll() is None, 'bitcoind exited during startup')
            try:
                info = rpc('getblockchaininfo')
                break
            except ValueError:
                if time.monotonic() >= end:
                    raise
                time.sleep(0.15)
        check(info['chain'] == 'regtest', 'wrong chain')
        version = rpc('getnetworkinfo')['version']
        rpc('createwallet', 'miner')
        rpc('createwallet', 'leaves', False, True)
        mine_addr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
        rpc('generatetoaddress', 101, mine_addr)
        leaves = [leaf(i) for i in range(2)]
        check(leaves[0][2].hex() == '5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c', 'BIP-86 output 0 vector')
        funding = []
        for idx, (k, internal, expected_script) in enumerate(leaves):
            public = rpc('getdescriptorinfo', 'tr(' + internal.hex() + ')')
            check(not public['hasprivatekeys'] and not public['isrange'], 'expected fixed public leaf')
            address, = rpc('deriveaddresses', public['descriptor'])
            private = 'tr(' + wif(k) + ')'
            checksum = rpc('getdescriptorinfo', private)['checksum']
            imported, = rpc('importdescriptors', [{'desc': private + '#' + checksum, 'timestamp': 'now'}], wallet='leaves')
            check(imported['success'], 'fixed signing leaf import failed')
            txid = rpc('sendtoaddress', address, ['0.01000000', '0.02000000'][idx], wallet='miner')
            funding.append((txid, expected_script))
        rpc('generatetoaddress', 1, mine_addr)
        inputs = []
        for idx, (txid, script) in enumerate(funding):
            funded = rpc('gettransaction', txid, wallet='miner')
            decoded = rpc('decoderawtransaction', funded['hex'])
            vout, = [v['n'] for v in decoded['vout'] if v['scriptPubKey']['hex'] == script.hex()]
            utxo = rpc('gettxout', txid, vout)
            check(utxo and utxo['confirmations'] >= 1 and utxo['scriptPubKey']['hex'] == script.hex(), 'confirmed prevout mismatch')
            sats = utxo['value'] * 100000000
            check(sats == (idx+1) * 1000000, 'funded amount mismatch')
            inputs.append((bytes.fromhex(txid)[::-1] + u32(vout), int(sats), script))
        destinations = []
        for _ in range(2):
            addr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
            destinations.append(bytes.fromhex(rpc('getaddressinfo', addr, wallet='miner')['scriptPubKey']))
        check(destinations[0] != destinations[1], 'distinct recipient control')
        payments = [transaction(inputs, d) for d in destinations]
        checked = 0
        rejected = {'recipient': 0, 'index': 0, 'other_amount': 0}
        weights = []
        for p, (raw, common, output) in enumerate(payments):
            signed = rpc('signrawtransactionwithwallet', raw.hex(), [], 'DEFAULT', wallet='leaves')
            check(signed['complete'], 'Core did not sign both inputs')
            tx = rpc('decoderawtransaction', signed['hex'])
            check(len(tx['vin']) == 2 and tx['txid'] == sha(sha(raw))[::-1].hex(), 'signed body changed')
            accepted, = rpc('testmempoolaccept', [signed['hex']])
            check(accepted['allowed'], 'Core policy rejected signed payment ' + str(accepted.get('reject-reason')))
            weights.append(tx['weight'])
            for i, vin in enumerate(tx['vin']):
                witness, = vin['txinwitness']
                sig = bytes.fromhex(witness)
                key = inputs[i][2][2:]
                msg = sighash(common, output, i)
                check(schnorr(key, msg, sig), 'Core signature disagrees with independent digest')
                changed = inputs.copy()
                prev, value, script = changed[1-i]
                changed[1-i] = (prev, value+1, script)
                _, changed_common, _ = transaction(changed, destinations[p])
                controls = {'recipient': sighash(common, payments[1-p][2], i),
                            'index': sighash(common, output, 1-i),
                            'other_amount': sighash(changed_common, output, i)}
                for label, other in controls.items():
                    check(other != msg and not schnorr(key, other, sig), 'accepted changed ' + label)
                    rejected[label] += 1
                checked += 1
        check(checked == 4 and all(n == checked for n in rejected.values()), 'coverage')
        return {'core_version': version, 'confirmed_inputs': len(inputs), 'policy_accepted_variants': len(weights), 'weights_wu': weights, 'core_signatures_checked': checked, 'rejections': rejected, 'hash_type': 'DEFAULT', 'annex': False}
    finally:
        if node.poll() is None:
            try:
                rpc('stop')
            except (ValueError, subprocess.TimeoutExpired):
                node.terminate()
            try:
                node.wait(timeout=10)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def replay(work):
    # Older release checks can append to their own working draft. Give both
    # upstream programs an independent copy of the repository inputs.
    import sys
    stage = work / 'replay'
    for folder in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / folder, stage / folder, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
    results = {}
    for rel, expected_source in ((SLH, 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'), (PROJECTION, 'cb5c7a7798ee6f8159cf3c6a1b53955722c29f7a7aaa7de899bc86247051f4fe')):
        source = sha((stage / rel).read_bytes()).hex()
        check(source == expected_source, 'replay source changed ' + rel)
        proc = subprocess.run([sys.executable, rel], cwd=stage, capture_output=True, text=True, timeout=100)
        check(proc.returncode == 0, rel + ' replay failed ' + (proc.stderr or proc.stdout)[-900:])
        results[rel] = {'source_sha256': source, 'exit': proc.returncode}
        if rel == PROJECTION:
            # Match all four metrics in the same serialized fixture record.
            decoder = json.JSONDecoder()
            for pos, ch in enumerate(proc.stdout):
                if ch != '{':
                    continue
                try:
                    record, _ = decoder.raw_decode(proc.stdout, pos)
                except ValueError:
                    continue
                if (record.get('trace_rows'), record.get('query_paths'), record.get('wire_bytes'), record.get('wire_sha256')) == (32768, 68, 63380, PROJECTION_WIRE):
                    results[rel]['reproduced_wire_sha256'] = PROJECTION_WIRE
                    results[rel]['reproduced_wire_bytes'] = 63380
                    break
            else:
                raise ValueError('Turn 1219 serialized component did not reproduce')
    return results


def archive(result, work):
    marker = '// SR1-BIP86-PAYMENT-CONTEXT-REPLAY-V1'
    payment = result['payment']
    section = f'''{marker}
= SR-1 research supplement: the funded payment digest

On regtest, Bitcoin Core build {payment['core_version']} signed two alternative payments of the same two confirmed BIP-86 outputs. The recipient changed between payments. Both passed Core's mempool admission test when evaluated separately. An independent implementation verified all four 64-byte Schnorr signatures with the Taproot key-path default sighash and no annex. For each signature, changing the recipient, selecting the other input index, or raising the other input's funded amount by one satoshi invalidated verification. The amount control kept the signed output fixed. Fixed public leaf descriptors let Core derive both addresses after the test wallet completed the hardened derivation.

This supplies the public payment digest for the tested profile. A recovery verifier must still bind that digest to a private proof of the seed-to-funded-key relation. The two alternative payments were policy-tested without broadcasting either one.

Turn 1216 checked 16 funded outputs using plaintext private account derivation. Turn 1218 measured 5,525,968 bytes for the folded master-chain-code proof and 5,526,352 WU for its minimum spend. Turn 1219's separate Booleanity component reproduced at 63,380 bytes across 68 query paths on 32,768 rows. Turn 1221 measured 63,588 bytes for the virtual-quotient variant. Each component figure excludes the full recovery relation. SIT-BIP-0501 remains under review with an open Red-Team veto.
'''
    original = ARCHIVE.read_bytes()
    if marker.encode() in original:
        check(section.encode() in original, 'existing archival entry differs')
        return 'already present'
    candidate = original + b'\n\n' + section.encode()
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as tmp:
        preview = Path(tmp.name)
    try:
        preview.write_bytes(candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(work / 'preview.pdf')], cwd=ROOT, check=True, timeout=60)
        check(ARCHIVE.read_bytes() == original, 'draft changed during preview')
        preview.chmod(stat.S_IMODE(ARCHIVE.stat().st_mode))
        os.replace(preview, ARCHIVE)
    finally:
        preview.unlink(missing_ok=True)
    return 'appended after successful preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    check(sha(RELEASE.read_bytes()).hex() == V07, 'public v0.7 SHA-256 mismatch')
    with tempfile.TemporaryDirectory(prefix='sr1-payment-') as name:
        work = Path(name)
        result = {'public_v07_sha256': V07, 'z3_version': z3.get_version_string(), 'formal': solver_checks(), 'payment': core_fixture(work), 'replays': replay(work)}
        result['archive'] = archive(result, work) if args.archive else 'verification only'
        result['scope'] = 'Public key-path DEFAULT payment calculation. The wallet derives fixture secrets in plaintext. Private seed linkage, proof transcript binding and full recovery privacy remain open.'
        result['status'] = 'PASS'
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
