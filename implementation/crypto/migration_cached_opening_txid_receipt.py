"""Test a txid inclusion receipt for one deterministic P2WSH publication script.

The verifier has an authenticated carrier outpoint and scriptPubKey, a reviewed
payment digest, the deposit identifier, and access to a fully validating node.
The exact cached payload reconstructs the only permitted script. Its executed
suffix checks every external chunk in order. Assume SHA-256 collision and
second-preimage resistance. A txid authenticates the input outpoint. Consensus
validation supplies the fact that its witness satisfied the committed script.
This fixture establishes publication of one opening, not registration priority.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile

import oqs


ALG = 'ML-DSA-44'
DOMAIN = b'Sitoshi/Survey/CachedOpening/v1\x00'
MAGIC = b'SCR1'
PREFIX = 3120
PAYLOAD_SIZE = 1 + 36 + 32 + 1312 + 2420


def sha(data):
    return hashlib.sha256(data).digest()


def hash_id(data):
    return sha(sha(data))[::-1].hex()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return compact(len(data)) + data


def chunks(data, width):
    return [data[i:i + width] for i in range(0, len(data), width)]


def carrier(payload):
    require(len(payload) == PAYLOAD_SIZE, 'payload width')
    # Six 520-byte pushes in an unexecuted branch. Each push is present in
    # the authenticated witnessScript even though it never enters the stack.
    script = bytearray(b'\x00\x63')  # OP_0 OP_IF
    for part in chunks(payload[:PREFIX], 520):
        script.extend(b'\x4d' + struct.pack('<H', len(part)) + part)
    script.append(0x68)  # OP_ENDIF
    suffix = chunks(payload[PREFIX:], 80)
    for part in suffix:
        script.extend(b'\xa8\x20' + sha(part) + b'\x88')  # SHA256 <hash> EQUALVERIFY
    script.append(0x51)  # OP_TRUE
    return bytes(script), suffix


def witness_program(script):
    return b'\x00\x20' + sha(script)


def make_spend(outpoint, destination, script, suffix):
    txid, vout = outpoint
    txin = bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + b'\xff' * 4
    output = struct.pack('<Q', 95000) + field(destination)
    body = b'\x01' + txin + b'\x01' + output
    version, locktime = struct.pack('<I', 2), bytes(4)
    items = list(reversed(suffix)) + [script]
    witness = compact(len(items)) + b''.join(field(item) for item in items)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witness + locktime
    return stripped, full


def packet(stripped, proof):
    # Survey format: magic, uint16 little-endian base transaction length,
    # base transaction, then the complete Core CMerkleBlock proof.
    return MAGIC + struct.pack('<H', len(stripped)) + stripped + proof


def verify(rpc, receipt, payload, outpoint, authenticated_spk, deposit, payment, deadline):
    require(len(receipt) >= 6 and receipt[:4] == MAGIC, 'receipt framing')
    size = int.from_bytes(receipt[4:6], 'little')
    base, proof = receipt[6:6 + size], receipt[6 + size:]
    require(len(base) == size and len(proof) >= 80, 'receipt truncated')
    script, _ = carrier(payload)
    require(witness_program(script) == authenticated_spk, 'carrier commitment')
    require(payload[:69] == b'\x01' + deposit + payment, 'reviewed payment')
    key, signature = payload[69:1381], payload[1381:]
    with oqs.Signature(ALG) as verifier:
        require(verifier.verify(sha(DOMAIN + deposit + payment), signature, key), 'approval')
    tx = rpc('decoderawtransaction', base.hex(), False)
    require(hash_id(base) == tx['txid'], 'base transaction encoding')
    require(len(tx['vin']) == 1, 'fixture input count')
    vin = tx['vin'][0]
    require((vin.get('txid'), vin.get('vout')) == outpoint, 'funding outpoint')
    block_hash = hash_id(proof[:80])
    header = rpc('getblockheader', block_hash, True)
    require(header['confirmations'] > 0, 'block off active chain')
    require(rpc('verifytxoutproof', proof.hex()) == [tx['txid']], 'transaction inclusion')
    require(rpc('getblockhash', header['height']) == block_hash, 'block off active chain')
    return 'on-time' if header['height'] <= deadline else 'late'


def rejects(label, expected, action):
    try:
        action()
    except ValueError as error:
        require(str(error) == expected, label + ' failed at ' + str(error))
        return
    raise AssertionError(label + ' was accepted')


def run(rpc):
    rpc('createwallet', 'surveyor')
    miner = rpc('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', 101, miner)
    destination = bytes.fromhex(rpc('getaddressinfo', miner)['scriptPubKey'])
    deposit = sha(b'Survey synthetic legacy deposit') + struct.pack('<I', 0)
    payment = sha(struct.pack('<Q', 95000) + field(destination))
    with oqs.Signature(ALG) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(sha(DOMAIN + deposit + payment))
    require((len(key), len(signature)) == (1312, 2420), 'backend widths')
    payload = b'\x01' + deposit + payment + key + signature
    script, suffix = carrier(payload)
    program = witness_program(script)
    address = rpc('decodescript', program.hex())['address']
    funding_id = rpc('sendtoaddress', address, 0.001)
    funding_block = rpc('generatetoaddress', 1, miner)[0]
    funding = rpc('getrawtransaction', funding_id, True, funding_block)
    matches = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == program.hex()]
    require(len(matches) == 1 and matches[0]['value'] == 0.001, 'authenticated funding output')
    outpoint = (funding_id, matches[0]['n'])
    enrolled_spk = bytes.fromhex(matches[0]['scriptPubKey']['hex'])
    base, full = make_spend(outpoint, destination, script, suffix)
    admission = rpc('testmempoolaccept', [full.hex()])[0]
    require(admission['allowed'], 'relay rejected ' + str(admission))
    spend_id = rpc('sendrawtransaction', full.hex())
    require(spend_id == hash_id(base), 'broadcast txid')
    block = rpc('generatetoaddress', 1, miner)[0]
    height = rpc('getblockheader', block, True)['height']
    proof = bytes.fromhex(rpc('gettxoutproof', [spend_id], block))
    receipt = packet(base, proof)
    other_proof = bytes.fromhex(rpc('gettxoutproof', [funding_id], funding_block))

    def check(record=receipt, opening=payload, anchor=outpoint, reviewed=payment, cutoff=height):
        return verify(rpc, record, opening, anchor, enrolled_spk, deposit, reviewed, cutoff)

    require(check() == 'on-time' and check(cutoff=height - 1) == 'late', 'deadline boundary')
    for pos in (100, len(payload) - 1):
        changed = bytearray(payload)
        changed[pos] ^= 1
        rejects('changed payload', 'carrier commitment', lambda: check(opening=bytes(changed)))
    rejects('different funding output', 'funding outpoint', lambda: check(anchor=(funding_id, outpoint[1] + 1)))
    rejects('different payment', 'reviewed payment', lambda: check(reviewed=sha(payment)))
    rejects('valid proof of other txid', 'transaction inclusion', lambda: check(record=packet(base, other_proof)))
    rpc('invalidateblock', block)
    rejects('disconnected receipt', 'block off active chain', check)
    rpc('reconsiderblock', block)
    require(check() == 'on-time', 'restored active receipt')
    report = {
        'core': rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(),
        'source_sha256': sha(Path(__file__).read_bytes()).hex(),
        'carrier_script_bytes': len(script), 'suffix_chunks': len(suffix),
        'payload_bytes': len(payload), 'full_reveal_bytes': len(full),
        'receipt_bytes_with_cached_payload': len(receipt),
        'receipt_plus_fixed_width_payload_bytes': len(receipt) + len(payload),
        'receipt_components': {'frame': 6, 'stripped_reveal': len(base), 'core_txid_proof': len(proof)},
        'block_transactions': rpc('getblock', block, 1)['nTx'],
        'checks': ['at deadline', 'after deadline', 'changed inline bytes', 'changed suffix bytes',
                   'wrong prevout', 'wrong payment', 'unrelated genuine proof', 'disconnect', 'reconnect'],
        'scope': 'Both sizes assume an authenticated carrier outpoint and scriptPubKey, deposit ID, reviewed digest, deadline and fully validating active-chain node. Cold transfer adds the fixed-width payload. Neither size covers enrollment history or absence of other openings.'
    }
    require(sum(report['receipt_components'].values()) == len(receipt), 'byte accounting')
    print(json.dumps(report, sort_keys=True))
    print('PASS cached-opening txid receipt, deadline, active chain and transfer accounting')


def binary(name):
    found = os.environ.get({'bitcoind': 'BITCOIND', 'bitcoin-cli': 'BITCOIN_CLI'}[name]) or shutil.which(name)
    if found:
        return found
    for directory in ('/opt/bitcoin/bin', '/usr/local/bin', '/usr/bin'):
        path = Path(directory) / name
        if path.is_file():
            return str(path)
    raise FileNotFoundError(name)


def main():
    daemon, client = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-cached-receipt-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        proc = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-acceptnonstdtxn=0', '-fallbackfee=0.0002', '-printtoconsole=0'])

        def rpc(method, *args):
            params = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
            result = subprocess.run([client, *common, '-rpcwait', '-rpcwaittimeout=30', method, *params], capture_output=True, text=True, timeout=60)
            if result.returncode:
                raise RuntimeError(method + ' ' + result.stderr.strip())
            raw = result.stdout.strip()
            try:
                return json.loads(raw)
            except json.JSONDecodeError:
                return raw

        try:
            run(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
