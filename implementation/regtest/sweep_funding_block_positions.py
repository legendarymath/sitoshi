"""Measure detached sweep delivery using confirmed funding-block positions.

Run from the repository root on the Sitoshi pod. BLP1 is an experimental
transport for one fixed transaction shape. Enrollment precedes approval.
Bitcoin Core verifies the Taproot spend. liboqs verifies detached approvals.
"""
import base64
import hashlib
import http.client
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/sweep_funding_block_positions.json'
N, GROUP, CAP = 256, 16, 49999
UOV, MAYO, ML = 'OV-Is-pkc', 'MAYO-2', 'ML-DSA-44'
SEQUENCE = 0xfffffffd
H = lambda data: hashlib.sha256(data).digest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def btc(sats):
    return round(sats / 100000000, 8)


class RPC:
    def __init__(self, port, cookie):
        self.port = port
        self.cookie = cookie

    def call(self, method, *args, wallet=False):
        path = '/wallet/bench' if wallet else '/'
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', path, body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            result = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if result['error']:
            raise RuntimeError(method + ' ' + str(result['error']))
        return result['result']

    def wallet(self, method, *args):
        return self.call(method, *args, wallet=True)


def signed(rpc, inputs, destination, sats):
    raw = rpc.call('createrawtransaction', inputs, [{destination: btc(sats)}], 0, True)
    result = rpc.wallet('signrawtransactionwithwallet', raw)
    require(result['complete'], 'wallet did not sign every input')
    return result['hex']


def fixture(rpc):
    rpc.call('createwallet', 'bench')
    address = lambda: rpc.wallet('getnewaddress', '', 'bech32m')
    miner = address()
    mine = lambda n: rpc.call('generatetoaddress', n, miner)
    mine(101)
    fan_addresses = [address() for _ in range(N)]
    fan_txid = rpc.wallet('sendmany', '', {a: 0.01 for a in fan_addresses})
    mine(1)
    fan = rpc.call('decoderawtransaction', rpc.wallet('gettransaction', fan_txid)['hex'])
    indices = {out['scriptPubKey']['address']: out['n'] for out in fan['vout']}
    txids, blocks, positions, sizes = [], [], [], []
    for start in range(0, N, GROUP):
        for a in fan_addresses[start:start + GROUP]:
            raw = signed(rpc, [{'txid': fan_txid, 'vout': indices[a]}], address(), 997000)
            txids.append(rpc.call('sendrawtransaction', raw))
        block_hash = mine(1)[0]
        block = rpc.call('getblock', block_hash, 1)
        blocks.append(block_hash)
        sizes.append(block['size'])
        positions.append([block['tx'].index(txid) for txid in txids[-GROUP:]])
    require(len(set(txids)) == N and len(set(blocks)) == N // GROUP, 'funding diversity')
    inputs = [{'txid': t, 'vout': 0, 'sequence': SEQUENCE} for t in txids]
    raw = signed(rpc, inputs, address(), 997000 * N - 50000)
    tx = rpc.call('decoderawtransaction', raw)
    require(tx['version'] == 2 and tx['locktime'] == 0 and len(tx['vout']) == 1, 'sweep shape')
    require([v['txid'] for v in tx['vin']] == txids, 'wallet changed input order')
    for vin in tx['vin']:
        require(vin['sequence'] == SEQUENCE and vin['vout'] == 0 and not vin['scriptSig']['hex'], 'input shape')
        require(len(vin['txinwitness']) == 1 and len(vin['txinwitness'][0]) == 128, 'Taproot signature shape')
    require(rpc.call('testmempoolaccept', [raw])[0]['allowed'], 'standard policy rejected sweep')
    require(rpc.call('sendrawtransaction', raw) == tx['txid'], 'broadcast txid')
    confirming = mine(1)[0]
    readback = rpc.call('getrawtransaction', tx['txid'], True, confirming)
    require(readback['hex'] == raw and readback['hash'] == tx['hash'], 'mined witness mismatch')
    return tx, bytes.fromhex(raw), blocks, positions, sizes, confirming


class Reader:
    def __init__(self, data):
        self.data = data
        self.at = 0

    def take(self, n):
        end = self.at + n
        require(end <= len(self.data), 'truncated packet')
        part = self.data[self.at:end]
        self.at = end
        return part


def pack_tx(tx, blocks, positions, local):
    script = bytes.fromhex(tx['vout'][0]['scriptPubKey']['hex'])
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'destination shape')
    out = bytearray(b'BLP1' + struct.pack('<Q', round(tx['vout'][0]['value'] * 100000000)) + script[2:])
    for g, block_hash in enumerate(blocks):
        if g < local:
            out.extend(b'\x01' + bytes.fromhex(block_hash) + struct.pack('<16H', *positions[g]))
        else:
            out.append(0)
            for vin in tx['vin'][g * GROUP:(g + 1) * GROUP]:
                out.extend(bytes.fromhex(vin['txid'])[::-1])
    for vin in tx['vin']:
        out.extend(bytes.fromhex(vin['txinwitness'][0]))
    return bytes(out)


def unpack_tx(payload, resolve):
    r = Reader(payload)
    require(r.take(4) == b'BLP1', 'packet magic')
    output = r.take(8) + b'\x22\x51\x20' + r.take(32)
    prev = []
    for _ in range(N // GROUP):
        mode = r.take(1)
        if mode == b'\x00':
            prev.extend(r.take(32) for _ in range(GROUP))
        elif mode == b'\x01':
            ordered = resolve(r.take(32).hex())
            for pos in struct.unpack('<16H', r.take(2 * GROUP)):
                require(0 < pos < len(ordered), 'funding position outside block')
                prev.append(bytes.fromhex(ordered[pos])[::-1])
        else:
            raise ValueError('unknown locator form')
    inputs = b''.join(t + struct.pack('<IBI', 0, 0, SEQUENCE) for t in prev)
    witnesses = b''.join(b'\x01\x40' + r.take(64) for _ in range(N))
    require(r.at == len(payload), 'trailing transaction data')
    return struct.pack('<I', 2) + b'\x00\x01\xfd\x00\x01' + inputs + b'\x01' + output + witnesses + bytes(4)


def timed(fn, clock, repetitions=5):
    samples = []
    for _ in range(repetitions):
        start = clock()
        fn()
        samples.append(clock() - start)
    return samples


def must_fail(fn):
    try:
        fn()
    except (ValueError, KeyError):
        return
    raise AssertionError('negative control accepted')


def suite_info(name):
    with oqs.Signature(name) as signer:
        return {k: signer.details[k] for k in ('length_public_key', 'length_signature')}


def approval(raw, keys, names, slots):
    enrollment = hashlib.sha256(b'Sitoshi/BLP1/ordered-enrollment/v1')
    for slot, suite, pk in zip(slots, names, keys, strict=True):
        enrollment.update(slot + suite.encode() + b'\x00' + struct.pack('<I', len(pk)) + pk)
    return H(b'Sitoshi/BLP1/approve/v1' + H(raw) + enrollment.digest())


def measure_profile(txpart, resolve, raw, outpoints, m, sizes, shared=False):
    # The two-byte selector specifies the enrolled prefix assigned to MAYO.
    # 65535 denotes one enrolled common owner approving all 256 outpoints.
    names = [ML] if shared else [MAYO] * m + [UOV] * (N - m)
    slots = [H(b''.join(outpoints))] if shared else outpoints
    keys, secrets = [], []
    verifiers = {}
    try:
        for name in names:
            signer = oqs.Signature(name)
            secrets.append(signer)
            keys.append(signer.generate_keypair())
            if name not in verifiers:
                verifiers[name] = oqs.Signature(name)
        require(len(set(keys)) == len(names), 'duplicate enrolled key')
        message = approval(raw, keys, names, slots)
        signatures = [s.sign(message + struct.pack('<H', i)) for i, s in enumerate(secrets)]
        lens = [sizes[name]['length_signature'] for name in names]
        require(list(map(len, signatures)) == lens, 'suite does not use tested fixed framing')
        selector = 65535 if shared else m
        packet = txpart + struct.pack('<H', selector) + b''.join(signatures)
        # Enrollment determines expected signature lengths and authenticates the
        # selector. Split from the tail, independent of the sender's tx length.
        split = len(packet) - 2 - sum(lens)
        recovered = unpack_tx(packet[:split], resolve)
        require(recovered == raw, 'signed transaction round trip')
        r = Reader(packet[split:])
        require(struct.unpack('<H', r.take(2))[0] == selector, 'enrolled suite selector')
        received = [r.take(n) for n in lens]
        require(r.at == len(r.data), 'trailing approval bytes')
        digest = approval(recovered, keys, names, slots)
        def verify_all():
            for i, (name, pk, sig) in enumerate(zip(names, keys, received, strict=True)):
                require(verifiers[name].verify(digest + struct.pack('<H', i), sig, pk), 'detached approval')
        verify_all()
        samples = timed(verify_all, time.thread_time_ns)
        changed = approval(recovered[:-1] + b'\x01', keys, names, slots)
        require(not verifiers[names[0]].verify(changed + bytes(2), received[0], keys[0]), 'changed spend accepted')
        return {'mayo_owners': m, 'uov_owners': 0 if shared else N - m, 'shared_ml_dsa_owners': int(shared), 'wire_bytes': len(packet), 'below_50000': len(packet) <= CAP, 'prior_raw_public_key_bytes': sum(map(len, keys)), 'wire_sha256': H(packet).hex(), 'approval_verify_thread_ns': samples, 'median_verify_ns': statistics.median(samples)}
    finally:
        for signer in secrets:
            signer.free()
        for verifier in verifiers.values():
            verifier.free()


def run(rpc):
    tx, raw, blocks, positions, block_sizes, confirming = fixture(rpc)
    sizes = {name: suite_info(name) for name in (MAYO, UOV, ML)}
    require(sizes[MAYO]['length_public_key'] < sizes[UOV]['length_public_key'], 'key size ordering')
    outpoints = [bytes.fromhex(v['txid'])[::-1] + bytes(4) for v in tx['vin']]
    tables = {h: rpc.call('getblock', h, 1)['tx'] for h in blocks}
    rows = []
    for local in (0, 8, 16):
        print('Measuring with', local, 'locally available funding blocks', flush=True)
        allowed = {h: tables[h] for h in blocks[:local]}
        payload = pack_tx(tx, blocks, positions, local)
        def decode_cached():
            require(unpack_tx(payload, allowed.__getitem__) == raw, 'cached block reconstruction')
        def decode_rpc():
            def resolve(h):
                require(h in allowed, 'unavailable funding block')
                return rpc.call('getblock', h, 1)['tx']
            require(unpack_tx(payload, resolve) == raw, 'Core RPC reconstruction')
        decode_cached()
        cached_ns = timed(decode_cached, time.thread_time_ns)
        rpc_ns = timed(decode_rpc, time.perf_counter_ns)
        must_fail(lambda: unpack_tx(payload[:-1], allowed.__getitem__))
        must_fail(lambda: unpack_tx(payload + bytes(1), allowed.__getitem__))
        if local:
            must_fail(lambda: unpack_tx(payload, {}.__getitem__))
            # First group's first locator follows the 44-byte header, tag and hash.
            bad = bytearray(payload)
            bad[77:79] = b'\xff\xff'
            must_fail(lambda: unpack_tx(bytes(bad), allowed.__getitem__))
            bad[77:79] = payload[79:81]
            require(unpack_tx(bytes(bad), allowed.__getitem__) != raw, 'substituted outpoint undetected by byte comparison')
        def cost(m):
            return len(payload) + 2 + m * sizes[MAYO]['length_signature'] + (N - m) * sizes[UOV]['length_signature']
        fitting = [m for m in range(N + 1) if cost(m) <= CAP]
        profiles = {}
        for m in sorted({0} | set(fitting[-1:])):
            result = measure_profile(payload, allowed.__getitem__, raw, outpoints, m, sizes)
            require(result['wire_bytes'] == cost(m), 'serialized allocation size')
            profiles[str(m)] = result
        boundary = max(fitting, default=None)
        if boundary is not None and boundary < N:
            neighbor = measure_profile(payload, allowed.__getitem__, raw, outpoints, boundary + 1, sizes)
            require(neighbor['wire_bytes'] == cost(boundary + 1) and not neighbor['below_50000'], 'adjacent allocation fits')
            profiles[str(boundary + 1)] = neighbor
        shared = measure_profile(payload, allowed.__getitem__, raw, outpoints, 0, sizes, shared=True)
        rows.append({'local_blocks': local, 'inline_txids': N - GROUP * local, 'tx_transport_bytes': len(payload), 'referenced_blocks_serialized_bytes_if_fetched': sum(block_sizes[:local]), 'decode_with_cached_txids_thread_ns': cached_ns, 'decode_via_local_core_rpc_wall_ns': rpc_ns, 'max_fitting_mayo_owners': boundary, 'independent_profiles': profiles, 'shared_ml_dsa_pattern': shared})
    report = {'status': 'PASS', 'source_sha256': H(Path(__file__).read_bytes()).hex(), 'core': rpc.call('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'cpu_affinity': sorted(os.sched_getaffinity(0)), 'suite_sizes': sizes, 'cap_bytes': CAP, 'inputs': N, 'txid': tx['txid'], 'wtxid': tx['hash'], 'confirming_block': confirming, 'signed_bytes': len(raw), 'weight_wu': tx['weight'], 'funding_blocks': blocks, 'funding_block_bytes': block_sizes, 'rows': rows, 'scope': 'Alternative enrollments on one mined Schnorr-authorized spend. Only the two fixed independent-owner suites are optimized. Each mixed enrollment places MAYO owners first. Public-key storage excludes metadata. The shared row measures the SIT-BIP-0103 common-owner approval pattern. BLP1 is detached application transport. Block-fetch bytes count whole serialized blocks and exclude network framing. RPC times use a local node with recently accessed blocks. Approval timings exclude roster hashing, signing and Bitcoin validation.'}
    data = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as f:
        f.write(data)
        temp = Path(f.name)
    try:
        require(json.loads(temp.read_bytes()) == report, 'dataset round trip')
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': H(data).hex(), 'rows': [{'local_blocks': r['local_blocks'], 'max_mayo': r['max_fitting_mayo_owners'], 'best': r['independent_profiles'].get(str(r['max_fitting_mayo_owners'])), 'block_bytes_if_fetched': r['referenced_blocks_serialized_bytes_if_fetched']} for r in rows]}))


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-blp1-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        daemon = shutil.which('bitcoind')
        require(daemon, 'bitcoind absent from PATH')
        proc = subprocess.Popen([daemon, '-regtest', '-server', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.0001', '-datadir=' + directory, '-rpcport=' + str(port)], stdout=subprocess.DEVNULL)
        rpc = RPC(port, Path(directory) / 'regtest/.cookie')
        try:
            for _ in range(300):
                require(proc.poll() is None, 'isolated regtest node exited')
                try:
                    info = rpc.call('getblockchaininfo')
                    require(info['chain'] == 'regtest', 'wrong chain')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    time.sleep(0.1)
            else:
                raise RuntimeError('regtest startup timeout')
            os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
            run(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
