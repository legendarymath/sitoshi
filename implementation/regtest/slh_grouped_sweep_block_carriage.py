"""Measure full SLH approvals and detached receipts on the same funded P2WSH spends.

Run with the Sitoshi liboqs Python environment, bitcoind and openssl on PATH.
Both carriers use the same fixed witness-script layout per fixture. Core enforces
ECDSA. The application independently checks the PQ packet against funded scripts.
"""
import base64
import contextlib
import hashlib
import http.client
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from urllib.parse import quote

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh_grouped_sweep_block_carriage.json'
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
AMOUNT = 200_000
SEQUENCE = bytes.fromhex('fdffffff')
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
ALL = struct.pack('<I', 1)
MAGIC = b'SGA1'
DOMAIN = b'Sitoshi/regtest/grouped-sweep-carriage/v1\x00'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def double(data):
    return sha(sha(data))


def size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def blob(data):
    return size(len(data)) + data


def output(amount, script):
    return struct.pack('<Q', amount) + blob(script)


def progress(message):
    print(message, flush=True, file=__import__('sys').stderr)


class Node:
    def __init__(self, port, password):
        self.port = port
        token = base64.b64encode(('bench:' + password).encode()).decode()
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}

    def call(self, method, *args, wallet=False):
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        path = '/wallet/' + quote('bench') if wallet else '/'
        try:
            conn.request('POST', path, json.dumps({'id': 'bench', 'method': method, 'params': args}), self.headers)
            response = conn.getresponse()
            data = json.loads(response.read())
            if data.get('error') is not None:
                raise RuntimeError(f'{method}: {data["error"]}')
            return data['result']
        finally:
            conn.close()


@contextlib.contextmanager
def regtest(directory):
    exe = shutil.which('bitcoind')
    require(exe, 'bitcoind missing from PATH')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    password = secrets.token_hex(24)
    node = Node(port, password)
    args = [exe, '-regtest', '-server', '-listen=0', '-dnsseed=0', '-discover=0', '-printtoconsole=1', f'-datadir={directory}', f'-rpcport={port}', '-rpcuser=bench', f'-rpcpassword={password}']
    log_path = Path(directory) / 'node.log'
    with log_path.open('wb') as log:
        proc = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 30
            while True:
                if proc.poll() is not None:
                    raise RuntimeError('bitcoind startup: ' + log_path.read_text(errors='replace')[-2000:])
                try:
                    info = node.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError, ValueError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            require(info['chain'] == 'regtest', 'unexpected chain')
            yield node
        finally:
            if proc.poll() is None:
                try:
                    node.call('stop')
                except (OSError, RuntimeError, ValueError):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def openssl(*args, data=b''):
    return subprocess.run(['openssl', *args], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True, timeout=8).stdout


def ecdsa_key(directory):
    path = Path(directory) / 'regtest-only.pem'
    openssl('ecparam', '-name', 'secp256k1', '-genkey', '-noout', '-out', str(path))
    der = openssl('ec', '-in', str(path), '-pubout', '-conv_form', 'compressed', '-outform', 'DER')
    pub = der[-33:]
    require(pub[0] in (2, 3), 'unexpected compressed SEC key')
    return path, pub


def sign_input(key, preimage):
    # dgst hashes its input once. Feeding the first hash gives the BIP143 double hash.
    der = openssl('dgst', '-sha256', '-sign', str(key), data=sha(preimage))
    require(der[0] == 48 and der[1] == len(der) - 2 and der[2] == 2, 'ECDSA DER header')
    off = 4 + der[3]
    require(der[off] == 2 and off + 2 + der[off + 1] == len(der), 'ECDSA DER length')
    r = der[4:off]
    s = int.from_bytes(der[off + 2:], 'big')
    s = min(s, ORDER - s)
    enc = s.to_bytes((s.bit_length() + 7) // 8, 'big')
    if enc[0] & 128:
        enc = b'\x00' + enc
    ints = b'\x02' + bytes([len(r)]) + r + b'\x02' + bytes([len(enc)]) + enc
    return b'\x30' + bytes([len(ints)]) + ints + b'\x01'


def witness_script(owner, slots, pub):
    # Drop the funded owner commitment and the carrier items. CHECKSIG consumes
    # the sole remaining witness argument. Both carriers have identical scripts.
    return b'\x20' + owner + b'\x75' * (1 + slots) + b'\x21' + pub + b'\xac'


def fund(node, miner, scripts):
    outputs = [output(AMOUNT, b'\x00\x20' + sha(script)) for script in scripts]
    raw = VERSION + b'\x00' + size(len(outputs)) + b''.join(outputs) + LOCK
    funded = node.call('fundrawtransaction', raw.hex(), {'changePosition': len(outputs), 'fee_rate': 5}, False, wallet=True)
    signed = node.call('signrawtransactionwithwallet', funded['hex'], wallet=True)
    require(signed['complete'], 'incomplete funding signatures')
    txid = node.call('sendrawtransaction', signed['hex'])
    block = node.call('generatetoaddress', 1, miner)[0]
    parent = node.call('getrawtransaction', txid, True, block)
    actual = []
    from decimal import Decimal
    for index, expected in enumerate(outputs):
        vout = parent['vout'][index]
        sats = Decimal(str(vout['value'])) * 100_000_000
        require(sats == AMOUNT and vout['n'] == index, 'funded amount or index changed')
        actual.append(output(int(sats), bytes.fromhex(vout['scriptPubKey']['hex'])))
        require(actual[-1] == expected, 'funded witness program changed')
    points = [bytes.fromhex(txid)[::-1] + struct.pack('<I', i) for i in range(len(outputs))]
    return points, actual, txid, block


def stripped(inputs, payout):
    return VERSION + inputs + b'\x01' + payout + LOCK


def message(genesis, unsigned, prevouts):
    return sha(DOMAIN + genesis + sha(unsigned) + sha(b''.join(prevouts)))


def check_packet(alg, packet, msg, scripts, prevouts, slots, pub):
    owners = set()
    if len(scripts) != len(prevouts):
        return False
    for script, prevout in zip(scripts, prevouts):
        owner = script[1:33]
        if script != witness_script(owner, slots, pub) or prevout != output(AMOUNT, b'\x00\x20' + sha(script)):
            return False
        owners.add(owner)
    ordered = sorted(owners)
    if packet[:5] != MAGIC + bytes([len(ordered)]) or len(packet) != 5 + len(ordered) * (32 + 7856):
        return False
    pos = 5
    with oqs.Signature(alg) as verifier:
        for owner in ordered:
            pk = packet[pos:pos + 32]
            sig = packet[pos + 32:pos + 7888]
            if sha(pk) != owner or not verifier.verify(msg, sig, pk):
                return False
            pos += 7888
    return True


def chunks(payload, count):
    width = (len(payload) + count - 1) // count
    require(0 < width <= 520, 'carrier does not fit funded slots')
    return [payload[i * width:(i + 1) * width] for i in range(count)]


def build_witness(payload, scripts, signatures, slots):
    pieces = chunks(payload, len(scripts) * slots)
    stacks = []
    for i, (script, sig) in enumerate(zip(scripts, signatures)):
        items = [sig, *pieces[i * slots:(i + 1) * slots], script]
        stacks.append(size(len(items)) + b''.join(map(blob, items)))
    return b''.join(stacks)


def recover_payload(decoded, scripts, signatures, slots):
    pieces = []
    require(len(decoded['vin']) == len(scripts), 'mined input count')
    for vin, script, sig in zip(decoded['vin'], scripts, signatures):
        items = list(map(bytes.fromhex, vin['txinwitness']))
        require(len(items) == slots + 2 and items[0] == sig and items[-1] == script, 'mined witness stack')
        pieces.extend(items[1:-1])
    payload = b''.join(pieces)
    require(chunks(payload, len(pieces)) == pieces, 'noncanonical carrier segmentation')
    return payload


def run_case(node, miner, destination, genesis, alg, key, pub, n, k, slots):
    progress(f'Preparing {n} funded inputs and {k} SLH owners')
    with contextlib.ExitStack() as stack:
        wallets = []
        for _ in range(k):
            signer = stack.enter_context(oqs.Signature(alg))
            pk = signer.generate_keypair()
            wallets.append((sha(pk), pk, signer))
        wallets.sort(key=lambda entry: entry[0])
        require(len({w[0] for w in wallets}) == k, 'repeated owner key')
        scripts = [witness_script(wallets[i % k][0], slots, pub) for i in range(n)]
        points, prevouts, parent, tip = fund(node, miner, scripts)
        inputs = size(n) + b''.join(p + b'\x00' + SEQUENCE for p in points)
        fee = 1_000_000
        payout = output(n * AMOUNT - fee, destination)
        unsigned = stripped(inputs, payout)
        msg = message(genesis, unsigned, prevouts)
        packet = MAGIC + bytes([k]) + b''.join(pk + signer.sign(msg) for _, pk, signer in wallets)
    def valid(data, digest=msg):
        return check_packet(alg, data, digest, scripts, prevouts, slots, pub)
    require(valid(packet), 'valid approvals failed')
    changed = stripped(inputs, output(n * AMOUNT - fee - 1, destination))
    require(not valid(packet, message(genesis, changed, prevouts)), 'changed payout accepted')
    require(not valid(packet[:-7888]), 'missing approval accepted')
    wrong = packet[:-1] + bytes([packet[-1] ^ 1])
    def receipt_valid(carrier, external):
        return external is not None and carrier == b'R' + sha(external) and valid(external)
    require(not receipt_valid(b'R' + sha(wrong), wrong), 'invalid signed packet accepted by receipt path')
    require(not receipt_valid(b'R' + sha(packet), None), 'missing external packet accepted')
    hp = double(b''.join(points))
    hs = double(SEQUENCE * n)
    ho = double(payout)
    signatures = [sign_input(key, VERSION + hp + hs + p + blob(s) + struct.pack('<Q', AMOUNT) + SEQUENCE + ho + LOCK + ALL) for p, s in zip(points, scripts)]
    candidates = []
    for name, payload in [('full', b'F' + packet), ('receipt', b'R' + sha(packet))]:
        witness = build_witness(payload, scripts, signatures, slots)
        raw = VERSION + b'\x00\x01' + inputs + b'\x01' + payout + witness + LOCK
        policy = node.call('testmempoolaccept', [raw.hex()])[0]
        candidate = node.call('generateblock', miner, [raw.hex()], False)
        candidates.append((name, payload, raw, policy, candidate))
    rows = {}
    for name, expected, raw, policy, candidate in candidates:
        require(node.call('getbestblockhash') == tip, 'candidate parent changed')
        result = node.call('submitblock', candidate['hex'])
        require(result is None, f'{name} submitblock: {result}')
        bh = candidate['hash']
        require(node.call('getbestblockhash') == bh, 'candidate did not become active')
        block = node.call('getblock', bh, 1)
        require(block['previousblockhash'] == tip and len(block['tx']) == 2, 'unexpected block contents')
        txid = block['tx'][1]
        mined = node.call('getrawtransaction', txid, True, bh)
        require(bytes.fromhex(mined['hex']) == raw, 'block readback differs')
        require(txid == double(unsigned)[::-1].hex() and mined['hash'] == double(raw)[::-1].hex(), 'transaction identity')
        got = recover_payload(mined, scripts, signatures, slots)
        require(got == expected, 'carrier readback differs')
        require(valid(got[1:]) if name == 'full' else receipt_valid(got, packet), 'mined approval validation')
        weight = 3 * len(unsigned) + len(raw)
        require(weight == mined['weight'] and mined['vsize'] == (weight + 3) // 4, 'Core weight disagreement')
        rows[name] = {'txid': txid, 'wtxid': mined['hash'], 'parent_block': tip, 'block': bh, 'block_weight_wu': block['weight'], 'tx_weight_wu': weight, 'tx_vsize': mined['vsize'], 'stripped_tx_bytes': len(unsigned), 'tx_bytes': len(raw), 'witness_bytes_including_marker_flag': len(raw) - len(unsigned), 'carrier_payload_bytes': len(got), 'required_external_packet_bytes': len(packet) if name == 'receipt' else 0, 'mempool_allowed': policy['allowed'], 'mempool_reject_reason': policy.get('reject-reason'), 'mempool_reject_details': policy.get('reject-details'), 'block_readback_verified': True}
        if name == 'full':
            node.call('invalidateblock', bh)
    require(rows['full']['txid'] == rows['receipt']['txid'] and rows['full']['wtxid'] != rows['receipt']['wtxid'], 'unmatched witness comparison')
    progress(f'Checked both blocks for {n} inputs')
    return {'inputs': n, 'distinct_slh_owners': k, 'funding_txid': parent, 'carrier_slots_per_input': slots, 'spend_fee_sat': fee, 'packet_bytes': len(packet), 'packet_sha256': sha(packet).hex(), 'signed_digest_hex': msg.hex(), 'controls_passed': ['changed payout', 'missing approval', 'receipt matching invalid signature packet', 'missing external packet'], 'carriers': rows}


def main():
    enabled = oqs.get_enabled_sig_mechanisms()
    names = [name for name in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple') if name in enabled]
    require(names, 'supported SHA2-128s implementation absent: ' + str([n for n in enabled if '128s' in n.lower()]))
    alg = names[0]
    with tempfile.TemporaryDirectory(prefix='slh-carriage-') as tmp, regtest(tmp) as node:
        key, pub = ecdsa_key(tmp)
        node.call('createwallet', 'bench')
        miner = node.call('getnewaddress', '', 'bech32', wallet=True)
        dest = bytes.fromhex(node.call('getaddressinfo', miner, wallet=True)['scriptPubKey'])
        node.call('generatetoaddress', 101, miner)
        genesis = bytes.fromhex(node.call('getblockhash', 0))[::-1]
        rows = [run_case(node, miner, dest, genesis, alg, key, pub, *case) for case in [(1024, 6, 1), (16, 16, 16)]]
        dataset = {'status': 'PASS', 'bitcoin_core': node.call('getnetworkinfo')['subversion'], 'oqs_algorithm': alg, 'liboqs_version': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else None, 'funding_fee_rate_sat_vb': 5, 'scope': 'Regtest P2WSH carriage using fresh keys, one ECDSA spending key and a fixed number of data slots per input in both carriers. The PQ digest binds the stripped spend, genesis and ordered authenticated prevouts. Core enforces ECDSA. The application enforces the PQ signatures. Receipt availability is external. The packet uses this benchmark’s SGA1 framing.', 'rows': rows}
    encoded = (json.dumps(dataset, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as handle:
        handle.write(encoded)
        pending = Path(handle.name)
    os.replace(pending, DATA)
    reread = json.loads(DATA.read_bytes())
    require(reread == dataset, 'dataset readback')
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(encoded).hex(), 'rows': rows}, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
