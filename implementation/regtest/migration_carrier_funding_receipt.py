"""Measure the cost of authenticating a migration carrier and its reveal.

Run from any directory. Requires Bitcoin Core, bitcoin-cli and liboqs-python.
The wallet has the signed payload, enrolled public key and reviewed payment.
Bitcoin Core supplies active-chain validation. No enrollment priority is inferred.
"""
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


HERE = Path(__file__).resolve()
DATASET = HERE.parents[2] / 'benchmarks' / 'migration_carrier_funding_receipt.json'
FUND_SAT = 100_000_000
PAY_SAT = 99_990_000
DOMAIN = b'SITB1'
DEPOSIT = hashlib.sha256(b'Sitoshi funding receipt fixture deposit').digest()


def check(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def bitcoin_id(data):
    return sha(sha(data))[::-1].hex()


def exact(stream, size):
    data = stream.read(size)
    check(len(data) == size, 'truncated field')
    return data


def count(stream):
    first = exact(stream, 1)[0]
    if first < 253:
        return first
    return int.from_bytes(exact(stream, {253: 2, 254: 4, 255: 8}[first]), 'little')


def small_count(n):
    check(0 <= n <= 65535, 'fixture CompactSize range')
    return bytes([n]) if n < 253 else b'\xfd' + struct.pack('<H', n)


def stripped(raw):
    if raw[4:6] != b'\x00\x01':
        return raw
    stream = io.BytesIO(raw)
    exact(stream, 6)
    inputs = count(stream)
    for _ in range(inputs):
        exact(stream, 36)
        exact(stream, count(stream))
        exact(stream, 4)
    for _ in range(count(stream)):
        exact(stream, 8)
        exact(stream, count(stream))
    end_outputs = stream.tell()
    for _ in range(inputs):
        for _ in range(count(stream)):
            exact(stream, count(stream))
    locktime = exact(stream, 4)
    check(not stream.read(1), 'unexpected transaction tail')
    return raw[:4] + raw[6:end_outputs] + locktime


def carrier(payload):
    # Inline six 512-byte pushes. The remainder uses standard P2WSH stack items.
    prefix = payload[:3072]
    suffix = [payload[i:i + 80] for i in range(3072, len(payload), 80)]
    script = bytearray()
    for i in range(0, len(prefix), 512):
        item = prefix[i:i + 512]
        script.extend(b'\x4d' + struct.pack('<H', len(item)) + item + b'\x75')
    for item in suffix:
        script.extend(b'\xa8\x20' + sha(item) + b'\x88')
    script.append(0x51)
    check(len(script) <= 3600, 'carrier exceeds fixture policy bound')
    return bytes(script), list(reversed(suffix))


def payment_digest(script, sats):
    return sha(struct.pack('<Q', sats) + script)


def satoshis(output):
    value = Decimal(str(output['value'])) * 100_000_000
    check(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for directory in ('/opt/bitcoin/bin', '/usr/local/bin', '/usr/bin'):
        path = Path(directory) / name
        if path.is_file():
            return str(path)
    raise RuntimeError(f'{name} unavailable')


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.cli = [binary('bitcoin-cli'), *flags]
        self.proc = subprocess.Popen([binary('bitcoind'), *flags, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0'])

    def rpc(self, method, *args, wallet=False, wait=False):
        cmd = self.cli.copy()
        if wallet:
            cmd.append('-rpcwallet=bench')
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=45'])
        cmd.append(method)
        cmd.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
        if proc.returncode:
            raise RuntimeError(f'{method}: {proc.stderr.strip()}')
        result = proc.stdout.strip()
        return json.loads(result) if result.startswith(('{', '[')) else result

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def frame(funding, reveal, proofs):
    # SCF1 has one proof-count byte and a uint32 byte length per field.
    fields = [funding, reveal, *proofs]
    return b'SCF1' + bytes([len(proofs)]) + b''.join(struct.pack('<I', len(x)) + x for x in fields)


def unpack(blob):
    stream = io.BytesIO(blob)
    check(exact(stream, 4) == b'SCF1', 'receipt version')
    n = exact(stream, 1)[0]
    check(n in (1, 2), 'proof count')
    fields = [exact(stream, int.from_bytes(exact(stream, 4), 'little')) for _ in range(n + 2)]
    check(not stream.read(1), 'receipt trailing bytes')
    return fields[0], fields[1], fields[2:]


def verify(core, blob, payload, enrolled, reviewed, deadline):
    funding, reveal, proofs = unpack(blob)
    ftx, rtx = [core.rpc('decoderawtransaction', raw.hex(), False) for raw in (funding, reveal)]
    ids = [bitcoin_id(funding), bitcoin_id(reveal)]
    check(ids == [ftx['txid'], rtx['txid']], 'stripped transaction identities')
    groups = [ids] if len(proofs) == 1 else [[ids[0]], [ids[1]]]
    heights = []
    for proof, group in zip(proofs, groups):
        matched = core.rpc('verifytxoutproof', proof.hex())
        check(matched == group, 'proof transaction membership or order')
        block = bitcoin_id(proof[:80])
        height = core.rpc('getblockheader', block)['height']
        check(core.rpc('getblockhash', height) == block, 'inactive proof header')
        heights.append(height)
    check(heights[0] <= heights[-1] <= deadline, 'carrier or reveal height')
    check(len(rtx['vin']) == len(rtx['vout']) == 1, 'reviewed transaction shape')
    vin = rtx['vin'][0]
    check(vin['txid'] == ids[0] and vin['vout'] < len(ftx['vout']), 'carrier outpoint')
    prev = ftx['vout'][vin['vout']]
    script, _ = carrier(payload)
    check(prev['scriptPubKey']['hex'] == '0020' + sha(script).hex() and satoshis(prev) == FUND_SAT, 'carrier commitment or amount')
    out = rtx['vout'][0]
    digest = payment_digest(bytes.fromhex(out['scriptPubKey']['hex']), satoshis(out))
    check(digest == reviewed and len(payload) == 3801, 'reviewed payment or payload width')
    message = DOMAIN + DEPOSIT + digest
    check(payload[:69] == message and payload[69:1381] == enrolled, 'approval identity')
    with oqs.Signature('ML-DSA-44') as verifier:
        check(verifier.verify(message, payload[1381:], enrolled), 'approval signature')
    return heights


def expect_rejected(test, reason):
    try:
        test()
    except (ValueError, RuntimeError) as err:
        check(reason in str(err), f'unexpected rejection: {err}')
        return str(err)
    raise AssertionError('invalid receipt accepted')


def accounting(funding, reveal, proofs):
    blob = frame(funding, reveal, proofs)
    parts = {'stripped_funding': len(funding), 'stripped_reveal': len(reveal), 'inclusion_proofs': sum(map(len, proofs)), 'framing': 5 + 4 * (2 + len(proofs))}
    check(sum(parts.values()) == len(blob), 'byte accounting')
    return {'total_bytes': len(blob), 'section_bytes': parts, 'proof_lengths': list(map(len, proofs))}


def run(core):
    rpc = core.rpc
    version = rpc('getnetworkinfo', wait=True)['subversion']
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32', wallet=True)
    recipient = rpc('getnewaddress', '', 'bech32', wallet=True)
    rpc('generatetoaddress', 101, miner)
    recipient_spk = bytes.fromhex(rpc('getaddressinfo', recipient, wallet=True)['scriptPubKey'])
    digest = payment_digest(recipient_spk, PAY_SAT)
    message = DOMAIN + DEPOSIT + digest
    with oqs.Signature('ML-DSA-44') as signer:
        enrolled = signer.generate_keypair()
        payload = message + enrolled + signer.sign(message)
    check(len(payload) == 3801, 'ML-DSA fixture width')
    script, args = carrier(payload)
    spk = '0020' + sha(script).hex()
    address = rpc('decodescript', spk)['address']
    fid = rpc('sendtoaddress', address, '1.00000000', wallet=True)
    parent = bytes.fromhex(rpc('gettransaction', fid, wallet=True)['hex'])
    outputs = rpc('decoderawtransaction', parent.hex())['vout']
    [index] = [v['n'] for v in outputs if v['scriptPubKey']['hex'] == spk and satoshis(v) == FUND_SAT]
    base = bytes.fromhex(rpc('createrawtransaction', [{'txid': fid, 'vout': index}], [{recipient: '0.99990000'}]))
    items = args + [script]
    witness = small_count(len(items)) + b''.join(small_count(len(item)) + item for item in items)
    child = base[:4] + b'\x00\x01' + base[4:-4] + witness + base[-4:]
    rid = rpc('sendrawtransaction', child.hex())
    funding, reveal = stripped(parent), stripped(child)
    check(bitcoin_id(funding) == fid and bitcoin_id(reveal) == rid and reveal == base, 'Core txid cross-check')

    def proof(block, ids):
        return bytes.fromhex(rpc('gettxoutproof', ids, block))

    def mine(raws):
        return rpc('generateblock', miner, [raw.hex() for raw in raws])['hash']

    together = mine([parent, child])
    deadline = rpc('getblockheader', together)['height'] + 1
    common = [proof(together, [fid, rid])]
    separate = [proof(together, [txid]) for txid in (fid, rid)]
    joint = frame(funding, reveal, common)
    singletons = frame(funding, reveal, separate)

    def validate(blob, limit=deadline):
        return verify(core, blob, payload, enrolled, digest, limit)

    check(validate(joint) == [deadline - 1], 'joint height')
    check(validate(singletons) == [deadline - 1] * 2, 'singleton heights')
    expect_rejected(lambda: validate(frame(funding, reveal, [separate[1]])), 'proof transaction membership')
    rpc('invalidateblock', together)
    # Core may return an RPC error or an empty match list for an inactive proof.
    try:
        old_matches = rpc('verifytxoutproof', common[0].hex())
    except RuntimeError as err:
        check('not found in chain' in str(err).lower(), f'unexpected inactive proof response: {err}')
        old_matches = []
    check(old_matches == [], 'disconnected receipt still active')
    first = mine([parent])
    second = mine([child])
    check(rpc('getblock', first)['tx'][1:] == [fid] and rpc('getblock', second)['tx'][1:] == [rid], 'split block contents')
    split = [proof(first, [fid]), proof(second, [rid])]
    two_blocks = frame(funding, reveal, split)
    check(validate(two_blocks) == [deadline - 1, deadline], 'consecutive heights')
    expect_rejected(lambda: validate(two_blocks, deadline - 1), 'carrier or reveal height')
    # Model a matched warm-wallet frame by omitting only the cached funding field.
    # Its verifier still receives the authenticated outpoint and script out of band.
    def cached_bytes(reveal_proof):
        return 5 + 4 + len(reveal) + 4 + len(reveal_proof)

    warm_same = cached_bytes(separate[1])
    warm_split = cached_bytes(split[1])
    saved = len(singletons) - len(joint)
    check(saved == len(separate[0]) + len(separate[1]) - len(common[0]) + 4, 'sharing delta')
    check(len(two_blocks) - warm_split == len(funding) + len(split[0]) + 8, 'funding bootstrap delta')
    return {'schema': 1, 'core': version, 'liboqs': oqs.oqs_version(), 'source_sha256': sha(HERE.read_bytes()).hex(), 'fixture': {'funding_txid': fid, 'reveal_txid': rid, 'revealed_wtxid': rpc('decoderawtransaction', child.hex())['hash'], 'cached_payload_bytes': len(payload), 'carrier_script_bytes': len(script), 'deadline_height': deadline, 'joint_block': together, 'consecutive_blocks': [first, second]}, 'same_block_joint': accounting(funding, reveal, common), 'same_block_individual': accounting(funding, reveal, separate), 'consecutive_blocks': accounting(funding, reveal, split), 'matched_cached_carrier_bytes': {'same_block': warm_same, 'consecutive_blocks': warm_split}, 'joint_saving_vs_same_block_individual_bytes': saved, 'extra_bytes_to_authenticate_funding': {'same_block_joint': len(joint) - warm_same, 'consecutive_blocks': len(two_blocks) - warm_split}, 'controls_passed': ['Core admitted both transactions', 'stripped txids match Core', 'reveal-only proof rejected for joint claim', 'disconnected proof expired', 'late reveal rejected', 'identical funding and reveal bytes reused'], 'scope': 'SCF1 transfer sizes for one signed fixture at stationary regtest tips. All comparisons cache the approval, enrolled key, deposit ID and reviewed digest. The receiver uses a fully validating active-chain Core node. Carrier funding is distinct from migration enrollment. Enrollment priority and completeness remain outside this receipt.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-carrier-proof-') as directory:
        core = Core(directory)
        try:
            report = run(core)
        finally:
            core.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as temp:
        json.dump(report, temp, sort_keys=True, indent=2)
        temp.write('\n')
    os.replace(temp.name, DATASET)
    print(json.dumps(report, sort_keys=True))
    print('PASS benchmarks/migration_carrier_funding_receipt.json')


if __name__ == '__main__':
    main()
