"""Cross-check a detached shared approval against two Core-generated key-path spends."""
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
ALG = 'ML-DSA-44'
CAP = 8280
SAMPLES = 51
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def size(n):
    if n < 253:
        return bytes([n])
    for marker, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if n < limit:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def framed(data):
    return size(len(data)) + data


def sats(amount):
    value = Decimal(str(amount)) * 100_000_000
    require(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def btc(value):
    return format(Decimal(value) / 100_000_000, '.8f')


def point_add(a, b):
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


def point_mul(k, point):
    result = None
    while k:
        if k & 1:
            result = point_add(result, point)
        point = point_add(point, point)
        k >>= 1
    return result


def schnorr_valid(pub, digest, sig):
    if len(pub) != 32 or len(digest) != 32 or len(sig) != 64:
        return False
    x = int.from_bytes(pub, 'big')
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if x >= P or r >= P or s >= N:
        return False
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y * y % P != rhs:
        return False
    even_y = P - y if y & 1 else y
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + pub + digest), 'big') % N
    check = point_add(point_mul(s, G), point_mul((-e) % N, (x, even_y)))
    return check is not None and check[0] == r and check[1] % 2 == 0


class Core:
    def __init__(self, folder, port):
        self.cookie = Path(folder) / 'regtest' / '.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def rpc(self, method, *args, wallet=False):
        endpoint = self.url + ('/wallet/bench' if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode()
        request = Request(endpoint, payload, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=60) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply['error']:
            raise RuntimeError(str(reply['error']))
        return reply['result']


def tx_fields(tx):
    inputs = tx['vin']
    outputs = tx['vout']
    require(len(inputs) == 2 and len(outputs) == 1, 'fixture transaction shape')
    require(all(v['scriptSig']['hex'] == '' for v in inputs), 'native inputs required')
    refs = [bytes.fromhex(v['txid'])[::-1] + struct.pack('<I', v['vout']) for v in inputs]
    sequences = [struct.pack('<I', v['sequence']) for v in inputs]
    outs = [struct.pack('<Q', sats(o['value'])) + framed(bytes.fromhex(o['scriptPubKey']['hex'])) for o in outputs]
    version = struct.pack('<i', tx['version'])
    lock = struct.pack('<I', tx['locktime'])
    stripped = version + size(len(refs)) + b''.join(ref + b'\x00' + seq for ref, seq in zip(refs, sequences)) + size(len(outs)) + b''.join(outs) + lock
    require(sha(sha(stripped))[::-1].hex() == tx['txid'], 'stripped txid cross-check')
    return version + lock, refs, sequences, outs, stripped


def tap_digests(parts, prevouts):
    header, refs, sequences, outs, _ = parts
    require(len(refs) == len(prevouts), 'prevout count')
    amounts = b''.join(struct.pack('<Q', amount) for amount, _ in prevouts)
    scripts = b''.join(framed(script) for _, script in prevouts)
    # Epoch 0, SIGHASH_DEFAULT, key path, no annex. Every input commits all spent outputs.
    common = b'\x00\x00' + header + sha(b''.join(refs)) + sha(amounts) + sha(scripts) + sha(b''.join(sequences)) + sha(b''.join(outs)) + b'\x00'
    return [tagged('TapSighash', common + struct.pack('<I', i)) for i in range(len(refs))]


def approval_message(digests):
    # Benchmark-only transcript. CAP is supplied by the fixture's trusted policy.
    return tagged('Sitoshi/bench/shared-prevout-approval/v1', struct.pack('<Q', CAP) + size(len(digests)) + b''.join(digests))


def run(core):
    rpc = core.rpc
    rpc('createwallet', 'bench')

    def wallet(method, *args):
        return rpc(method, *args, wallet=True)

    def address():
        return wallet('getnewaddress', '', 'bech32m')

    miner, left, right, payee = [address() for _ in range(4)]
    rpc('generatetoaddress', 101, miner)
    funding_id = wallet('sendmany', '', {left: '0.01000000', right: '0.02000000'})
    funding_block = rpc('generatetoaddress', 1, miner)[0]
    funding = rpc('getrawtransaction', funding_id, True, funding_block)
    inputs, trusted = [], []
    for dest in (left, right):
        script = bytes.fromhex(wallet('getaddressinfo', dest)['scriptPubKey'])
        matches = [o for o in funding['vout'] if bytes.fromhex(o['scriptPubKey']['hex']) == script]
        require(len(matches) == 1, 'funding output selection')
        index = matches[0]['n']
        coin = rpc('gettxout', funding_id, index, False)
        require(coin and coin['bestblock'] == funding_block and coin['confirmations'] == 1, 'confirmed coin')
        require(coin['scriptPubKey']['hex'] == script.hex() and coin['value'] == matches[0]['value'], 'funding and chainstate disagree')
        require(len(script) == 34 and script[:2] == b'\x51\x20', 'P2TR program')
        inputs.append({'txid': funding_id, 'vout': index})
        trusted.append((sats(coin['value']), script))
    trusted = tuple(trusted)
    payee_script = wallet('getaddressinfo', payee)['scriptPubKey']
    total = sum(amount for amount, _ in trusted)

    def candidate(fee):
        return rpc('createrawtransaction', inputs, [{payee: btc(total - fee)}])

    def review(raw, supplied):
        tx = rpc('decoderawtransaction', raw, False)
        parts = tx_fields(tx)
        require(parts[-1].hex() == raw, 'unsigned wire mismatch')
        require([(v['txid'], v['vout']) for v in tx['vin']] == [(v['txid'], v['vout']) for v in inputs], 'enrolled outpoints')
        require(supplied == trusted, 'prevout differs from confirmed enrollment')
        require(tx['vout'][0]['scriptPubKey']['hex'] == payee_script, 'recipient')
        fee = total - sats(tx['vout'][0]['value'])
        require(0 <= fee <= CAP, 'fee cap')
        return approval_message(tap_digests(parts, supplied))

    raw = candidate(CAP)
    over = candidate(CAP + 1)
    lower = candidate(CAP - 1)
    counts = {'pq_sign': 0, 'wallet_sign': 0}
    refusals = {}

    def refuse(label, reason, action):
        before = dict(counts)
        try:
            action()
        except ValueError as exc:
            require(str(exc) == reason, f'{label}: unexpected refusal {exc}')
        else:
            raise AssertionError('accepted ' + label)
        require(counts == before, 'signing reached on ' + label)
        refusals[label] = reason

    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        pk = signer.generate_keypair()

        def approve(wire, supplied):
            message = review(wire, supplied)
            counts['pq_sign'] += 1
            signature = signer.sign(message)
            require(verifier.verify(message, signature, pk), 'provider self-check')
            return signature

        def release(wire, supplied, signature):
            message = review(wire, supplied)
            require(verifier.verify(message, signature, pk), 'detached approval')
            counts['wallet_sign'] += 1
            signed = wallet('signrawtransactionwithwallet', wire)
            require(signed['complete'], 'Core wallet signing')
            return signed['hex']

        refuse('over_cap_before_pq_sign', 'fee cap', lambda: approve(over, trusted))
        signature = approve(raw, trusted)
        refuse('over_cap_before_wallet_sign', 'fee cap', lambda: release(over, trusted, signature))
        refuse('different_in_budget_candidate', 'detached approval', lambda: release(lower, trusted, signature))
        damaged = bytes([signature[0] ^ 1]) + signature[1:]
        refuse('damaged_approval', 'detached approval', lambda: release(raw, trusted, damaged))
        variants = {}
        for index, (amount, script) in enumerate(trusted):
            for field, replacement in [('amount', (amount + 1, script)), ('script', (amount, script[:-1] + bytes([script[-1] ^ 1])))]:
                changed = list(trusted)
                changed[index] = replacement
                label = f'input_{index}_{field}'
                variants[label] = tuple(changed)
                refuse(label, 'prevout differs from confirmed enrollment', lambda: approve(raw, tuple(changed)))
        signed = release(raw, trusted, signature)
        admitted = rpc('testmempoolaccept', [signed])[0]
        require(admitted['allowed'], 'mempool admission ' + str(admitted))
        txid = rpc('sendrawtransaction', signed)
        block = rpc('generatetoaddress', 1, miner)[0]
        mined = rpc('getrawtransaction', txid, True, block)
        parts = tx_fields(mined)
        require(parts[-1].hex() == raw, 'mined bytes differ from review')
        stats = rpc('getblockstats', block, ['totalfee', 'txs'])
        require(stats == {'totalfee': CAP, 'txs': 2}, 'isolated block fee')
        witnesses = [v['txinwitness'] for v in mined['vin']]
        require(all(len(w) == 1 and len(w[0]) == 128 for w in witnesses), 'default key-path witness')
        sigs = [bytes.fromhex(w[0]) for w in witnesses]
        pubs = [script[2:] for _, script in trusted]
        digests = tap_digests(parts, trusted)
        require(all(schnorr_valid(pub, digest, sig) for pub, digest, sig in zip(pubs, digests, sigs)), 'BIP340/BIP341/Core disagreement')
        message = approval_message(digests)
        require(verifier.verify(message, signature, pk), 'mined transcript approval')
        checks = []
        for label, changed in variants.items():
            alternative = tap_digests(parts, changed)
            pq_ok = verifier.verify(approval_message(alternative), signature, pk)
            schnorr_ok = [schnorr_valid(pub, digest, sig) for pub, digest, sig in zip(pubs, alternative, sigs)]
            require(not pq_ok and not any(schnorr_ok), 'prevout commitment check ' + label)
            checks.append({'field_changed': label, 'shared_pq_valid': bool(pq_ok), 'core_signatures_valid': schnorr_ok})
        timings = []
        for _ in range(SAMPLES):
            begin = time.thread_time_ns()
            accepted = verifier.verify(message, signature, pk)
            timings.append(time.thread_time_ns() - begin)
            require(accepted, 'timed verification')
        require(counts == {'pq_sign': 1, 'wallet_sign': 1}, 'release count')
        return {'schema': 'sitoshi/regtest/sweep-bip341-prevout-approval/1', 'core_version': rpc('getnetworkinfo')['version'], 'python': platform.python_version(), 'machine': platform.machine(), 'liboqs_version': str(oqs.oqs_version()) if callable(getattr(oqs, 'oqs_version', None)) else None, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'funding_block': funding_block, 'prevouts': [dict(ref, amount_sat=amount, script_hex=script.hex()) for ref, (amount, script) in zip(inputs, trusted)], 'mined_txid': txid, 'block': block, 'core_weight_wu': mined['weight'], 'unsigned_hex': raw, 'mined_hex': mined['hex'], 'mined_fee_sat': stats['totalfee'], 'bip341_digest_hex': [d.hex() for d in digests], 'shared_message_hex': message.hex(), 'pq_pubkey_hex': pk.hex(), 'pq_signature_hex': signature.hex(), 'pq_signature_bytes': len(signature), 'schnorr_signature_bytes': [len(s) for s in sigs], 'confirmed_transcript_valid': {'schnorr': [True, True], 'shared_pq': True}, 'changed_prevout_checks': checks, 'refusals': refusals, 'provider_calls': counts, 'verify_thread_ns': timings, 'median_verify_thread_ns': statistics.median(timings), 'timing_scope': 'Host ML-DSA verification of the precomputed 32-byte shared message, current thread CPU time.', 'scope': 'One Core regtest wallet with two distinct Taproot keys. The test pins two confirmed UTXOs and a fixture fee cap. The shared approval is detached and uses a benchmark transcript. Restored lineage, frozen signer integration and physical signer qualification remain open.'}


def main():
    executable = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(executable, 'bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-prevout-') as folder:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(folder, port)
        log_path = Path(folder) / 'node.log'
        args = [executable, '-regtest', f'-datadir={folder}', f'-rpcport={port}', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-server=1', '-fallbackfee=0.0002', '-printtoconsole=1']
        with log_path.open('w') as log:
            proc = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
            try:
                deadline = time.monotonic() + 60
                while time.monotonic() < deadline:
                    if proc.poll() is not None:
                        raise RuntimeError(log_path.read_text(errors='replace')[-3000:])
                    try:
                        core.rpc('getblockchaininfo')
                        break
                    except (OSError, RuntimeError):
                        time.sleep(0.1)
                else:
                    raise RuntimeError('isolated Core RPC startup timed out')
                result = run(core)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
    destination = ROOT / 'benchmarks' / 'sweep_bip341_prevout_approval.json'
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=destination.parent, delete=False) as output:
        temp = Path(output.name)
        try:
            json.dump(result, output, indent=2, sort_keys=True, allow_nan=False)
            output.write('\n')
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, destination)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(destination.relative_to(ROOT)), 'sha256': sha(destination.read_bytes()).hex(), **{k: result[k] for k in ('core_version', 'core_weight_wu', 'mined_fee_sat', 'confirmed_transcript_valid', 'changed_prevout_checks', 'provider_calls', 'median_verify_thread_ns')}}))


if __name__ == '__main__':
    main()
