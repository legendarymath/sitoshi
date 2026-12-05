"""Count complete signed Bitcoin delivery plus separately authenticated PQ approvals."""

import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_signed_delivery_boundary.json'
COUNTS = (16, 64, 245, 246, 247, 248, 256, 1024)
VALUE = 100_000
LIMIT = 50_000
MODES = {1: ('independent_uov', 'OV-Is-pkc'), 2: ('independent_mldsa', 'ML-DSA-44'), 3: ('shared_mldsa', 'ML-DSA-44')}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('input count outside fixture range')


def btc(sat):
    return f'{sat // 100_000_000}.{sat % 100_000_000:08d}'


@contextmanager
def regtest():
    exe = shutil.which('bitcoind')
    require(exe, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-delivery-') as temp:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        proc = subprocess.Popen([exe, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002', '-datadir=' + temp, '-rpcport=' + str(port), '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        cookie = Path(temp) / 'regtest' / '.cookie'

        def rpc(method, params=None, wallet=False):
            url = f'http://127.0.0.1:{port}/' + ('wallet/bench' if wallet else '')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'sweep', 'method': method, 'params': [] if params is None else params}).encode()
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            request = Request(url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=120) as response:
                    reply = json.load(response)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read(4096).decode()}') from exc
            if reply['error']:
                raise RuntimeError(f'{method}: {reply["error"]}')
            return reply['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                require(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            yield rpc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def funded_cases(rpc):
    rpc('createwallet', ['bench'])

    def wallet(method, params):
        return rpc(method, params, wallet=True)

    def address():
        return wallet('getnewaddress', ['', 'bech32m'])

    miner = address()
    recipient = address()
    rpc('generatetoaddress', [101, miner])
    owners = [address() for _ in range(max(COUNTS))]
    require(len(set(owners)) == len(owners), 'duplicate funding address')
    funding = wallet('sendmany', {'dummy': '', 'amounts': {a: btc(VALUE) for a in owners}, 'fee_rate': 5})
    rpc('generatetoaddress', [1, miner])
    raw = wallet('gettransaction', [funding])['hex']
    outs = rpc('decoderawtransaction', [raw])['vout']
    by_address = {out['scriptPubKey'].get('address'): out for out in outs}
    ordered = [by_address[a] for a in owners]
    inputs = [{'txid': funding, 'vout': out['n']} for out in ordered]
    prevouts = []
    for out in ordered:
        script = bytes.fromhex(out['scriptPubKey']['hex'])
        require(len(script) == 34 and script[:2] == b'\x51\x20', 'funding script is not P2TR')
        prevouts.append(VALUE.to_bytes(8, 'little') + compact(len(script)) + script)

    cases = {}
    for n in COUNTS:
        outputs = [{recipient: btc(n * (VALUE - 400))}]
        unsigned = rpc('createrawtransaction', [inputs[:n], outputs])
        result = wallet('signrawtransactionwithwallet', [unsigned])
        require(result['complete'], 'incomplete wallet signatures')
        signed = result['hex']
        tx = rpc('decoderawtransaction', [signed])
        require(len(tx['vin']) == n and len(tx['vout']) == 1, 'unexpected transaction shape')
        require([(v['txid'], v['vout']) for v in tx['vin']] == [(v['txid'], v['vout']) for v in inputs[:n]], 'input order changed')
        for vin in tx['vin']:
            witness = vin.get('txinwitness', [])
            require(vin['scriptSig']['hex'] == '' and len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'expected default-sighash Taproot key spend')
        base = bytes.fromhex(unsigned)
        full = bytes.fromhex(signed)
        require(full[:6] == base[:4] + b'\x00\x01' and full[6:6+len(base)-8] == base[4:-4] and full[-4:] == base[-4:], 'stripped serialization changed')
        require(len(full) == tx['size'] and len(full) + 3 * len(base) == tx['weight'], 'Core weight discrepancy')
        admission = rpc('testmempoolaccept', [[signed]])[0]
        require(admission.get('allowed') and admission['wtxid'] == tx['hash'], f'Core admission failed for {n}: {admission}')
        altered = bytes.fromhex(rpc('createrawtransaction', [inputs[:n], [{recipient: btc(n * (VALUE - 400) - 1)}]]))
        require(altered != base, 'one-satoshi payout control failed')
        cases[n] = {'unsigned': base, 'altered': altered, 'prevout_hash': sha(b''.join(prevouts[:n])), 'signed': signed, 'core': {'inputs': n, 'unsigned_bytes': len(base), 'signed_bytes': len(full), 'witness_bytes_including_marker_flag': len(full) - len(base), 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'txid': tx['txid'], 'wtxid': tx['hash'], 'mempool_allowed': True}}
    largest = cases[max(COUNTS)]
    txid = rpc('sendrawtransaction', [largest['signed']])
    block = rpc('generatetoaddress', [1, miner])[0]
    mined = rpc('getrawtransaction', [txid, False, block])
    require(txid == largest['core']['txid'] and mined == largest['signed'], 'mined transaction readback differs')
    return cases, {'funding_txid': funding, 'mined_inputs': max(COUNTS), 'mined_txid': txid, 'block_hash': block, 'exact_signed_bytes_read_back': True, 'core_subversion': rpc('getnetworkinfo')['subversion']}


def header(mode, n):
    return b'SQP1' + bytes([mode]) + compact(n)


def message(case, mode, changed=False):
    tx = case['altered' if changed else 'unsigned']
    return sha(b'Sitoshi/signed-delivery-fixture/v1\x00' + header(mode, case['core']['inputs']) + case['prevout_hash'] + sha(tx))


def verify_packet(verifier, packet, mode, n, roster, width, digest):
    prefix = header(mode, n)
    count = 1 if mode == 3 else n
    if len(roster) != count or not packet.startswith(prefix) or len(packet) != len(prefix) + count * width:
        return False
    start = len(prefix)
    for pk in roster:
        if not verifier.verify(digest, packet[start:start + width], pk):
            return False
        start += width
    return True


def benchmark_mode(mode, cases):
    name, suite = MODES[mode]
    digests = {n: message(case, mode) for n, case in cases.items()}
    bodies = {n: bytearray(header(mode, n)) for n in cases}
    keys = []
    total = 1 if mode == 3 else max(cases)
    with oqs.Signature(suite) as verifier:
        width = int(verifier.details['length_signature'])
        for owner in range(total):
            with oqs.Signature(suite) as signer:
                keys.append(signer.generate_keypair())
                for n in cases:
                    if owner < n:
                        sig = signer.sign(digests[n])
                        require(len(sig) == width, 'selected fixed-width signature changed')
                        bodies[n].extend(sig)
        require(len(set(keys)) == total, 'duplicate PQ public key')
        rows = {}
        for n, case in cases.items():
            packet = bytes(bodies[n])
            roster = keys[:1 if mode == 3 else n]
            def check(candidate, key_order, digest):
                return verify_packet(verifier, candidate, mode, n, key_order, width, digest)
            require(check(packet, roster, digests[n]), 'valid approval failed')
            require(not check(packet[:-1], roster, digests[n]), 'truncated approval accepted')
            require(not check(packet, roster, message(case, mode, changed=True)), 'changed payout accepted')
            other_mode = 1 if mode != 1 else 2
            require(not check(header(other_mode, n) + packet[len(header(mode, n)):], roster, digests[n]), 'unexpected authorization profile accepted')
            if len(roster) > 1:
                require(not check(packet, [roster[1], roster[0]] + roster[2:], digests[n]), 'wrong owner order accepted')
            samples = []
            for _ in range(5):
                start = time.thread_time_ns()
                accepted = check(packet, roster, message(case, mode))
                elapsed = time.thread_time_ns() - start
                require(accepted and elapsed > 0, 'timed packet verification failed')
                samples.append(elapsed)
            signed_bytes = case['core']['signed_bytes']
            delivery = signed_bytes + len(packet)
            rows[n] = {'profile': name, 'liboqs_suite': suite, 'checks': len(roster), 'prior_raw_public_key_bytes': sum(map(len, roster)), 'packet_header_bytes': len(header(mode, n)), 'signature_bytes': len(packet) - len(header(mode, n)), 'detached_packet_bytes': len(packet), 'unsigned_plus_packet_bytes': case['core']['unsigned_bytes'] + len(packet), 'signed_plus_packet_bytes': delivery, 'below_50000': delivery < LIMIT, 'packet_sha256': sha(packet).hex(), 'roster_sha256': sha(b''.join(roster)).hex(), 'verify_thread_ns': samples, 'median_verify_ms': statistics.median(samples) / 1_000_000}
    return rows


def main():
    with regtest() as rpc:
        cases, receipt = funded_cases(rpc)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = {n: {**case['core'], 'profiles': {}} for n, case in cases.items()}
    for mode, (name, _) in MODES.items():
        print('Measuring ' + name, flush=True)
        for n, result in benchmark_mode(mode, cases).items():
            rows[n]['profiles'][name] = result
    crossings = []
    for n in COUNTS:
        if n + 1 in rows:
            lower = rows[n]['profiles']['independent_uov']
            upper = rows[n + 1]['profiles']['independent_uov']
            if lower['below_50000'] and not upper['below_50000']:
                crossings.append({'fitting_inputs': n, 'fitting_bytes': lower['signed_plus_packet_bytes'], 'next_inputs': n + 1, 'next_bytes': upper['signed_plus_packet_bytes']})
    report = {'status': 'PASS', 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'host_arch': platform.machine(), 'pinned_logical_cpu': cpu, 'liboqs_version': oqs.oqs_version() if callable(getattr(oqs, 'oqs_version', None)) else None, 'regtest': receipt, 'strict_byte_limit': LIMIT, 'observed_adjacent_uov_crossings': crossings, 'rows': list(rows.values()), 'scope': 'Bitcoin Core validates the Taproot Schnorr spends. Each detached file is SQP1, one profile byte, CompactSize input count and fixed-width signatures in funding order. Delivery counts the signed transaction and this file once. Prior public keys and their authenticated mapping to outpoints are assumed available. Funding traffic, enrollment authentication, P2P envelopes and socket time are excluded. Verification timing includes hashing the unsigned transaction, packet parsing and stock signature checks with a precomputed prevout digest and resident keys. The shared-key fixture measures the SIT-BIP-0103 authorization pattern under common ownership. It does not implement its enrollment or consensus rules.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(report, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(dir=DATA.parent, prefix='.signed-delivery-', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(encoded, encoding='utf-8')
        require(json.loads(tmp.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': sha(DATA.read_bytes()).hex(), 'uov_crossings': crossings, 'profiles_at_256': rows[256]['profiles'], 'core_at_256': cases[256]['core'], 'block_readback': receipt}, sort_keys=True))


if __name__ == '__main__':
    main()
