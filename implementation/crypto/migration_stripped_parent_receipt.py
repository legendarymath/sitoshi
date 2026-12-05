"""Authenticate a migration carrier from a stripped parent and the spender's inclusion proof.

The wallet knows the deposit, reviewed digest, enrolled ML-DSA key and deadline.
It has access to a fully validating Core node at a stationary tip. The receipt
supplies the parent bytes. Verification never queries a funding transaction,
funding block, UTXO set, transaction index, or wallet. The carrier and frame are
local test encodings. This experiment authenticates one opening.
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


class InvalidReceipt(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidReceipt(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([prefix]) + n.to_bytes(size, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def take(stream, n):
    require(n <= len(stream.getbuffer()) - stream.tell(), 'truncated field')
    return stream.read(n)


def count(stream):
    head = take(stream, 1)[0]
    if head < 253:
        return head
    raw = take(stream, {253: 2, 254: 4, 255: 8}[head])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([head]) + raw, 'noncanonical CompactSize')
    return value


def read_field(stream):
    return take(stream, count(stream))


def stripped_parts(raw):
    stream = io.BytesIO(raw)
    take(stream, 4)
    n = count(stream)
    require(n > 0, 'expected stripped transaction')
    inputs = []
    for _ in range(n):
        inputs.append((take(stream, 32), int.from_bytes(take(stream, 4), 'little')))
        read_field(stream)
        take(stream, 4)
    outputs = []
    for _ in range(count(stream)):
        take(stream, 8)
        outputs.append(read_field(stream))
    take(stream, 4)
    require(stream.read() == b'', 'trailing transaction bytes')
    return inputs, outputs


def transaction(prev_hash, vout, outputs, witness=None):
    txin = prev_hash + u32(vout) + field(b'') + u32(0xffffffff)
    txouts = b''.join(struct.pack('<Q', value) + field(script) for value, script in outputs)
    body = compact(1) + txin + compact(len(outputs)) + txouts
    if witness is None:
        return u32(2) + body + u32(0)
    stack = compact(len(witness)) + b''.join(field(item) for item in witness)
    return u32(2) + b'\x00\x01' + body + stack + u32(0)


def message(deposit, reviewed):
    return sha(b'Sitoshi/survey/parent-receipt/v1\x00' + deposit + reviewed)


def carrier(payload):
    inline = payload[:3100]
    suffix = [payload[i:i + 80] for i in range(len(inline), len(payload), 80)]
    script = bytearray()
    for i in range(0, len(inline), 500):
        part = inline[i:i + 500]
        script.extend(b'\x4d' + struct.pack('<H', len(part)) + part + b'\x75' if len(part) > 255 else b'\x4c' + bytes([len(part)]) + part + b'\x75')
    for part in reversed(suffix):
        script.extend(b'\xa8\x20' + sha(part) + b'\x88')
    script.append(0x51)
    return bytes(script), suffix


def program(script):
    return b'\x00\x20' + sha(script)


def frame(child, proof, parent=None):
    kind = b'MPR0' if parent is None else b'MPR1'
    data = kind + field(child) + field(proof)
    return data if parent is None else data + field(parent)


def verify(rpc, packet, payload, deposit, reviewed, enrolled_key, deadline):
    stream = io.BytesIO(packet)
    require(take(stream, 4) == b'MPR1', 'parent frame required')
    child, proof, parent = (read_field(stream) for _ in range(3))
    require(stream.read() == b'', 'trailing receipt bytes')
    require(len(proof) >= 80, 'missing block header')
    tip = rpc('getbestblockhash')
    header = rpc('getblockheader', hash256(proof[:80])[::-1].hex())
    require(header['confirmations'] > 0, 'off active chain')
    require(header['height'] <= deadline, 'after deadline')
    require(rpc('verifytxoutproof', proof.hex()) == [hash256(child)[::-1].hex()], 'spender inclusion')
    inputs, _ = stripped_parts(child)
    require(len(inputs) == 1, 'fixture requires one spending input')
    parent_hash, index = inputs[0]
    require(hash256(parent) == parent_hash, 'funding txid')
    _, outputs = stripped_parts(parent)
    require(index < len(outputs), 'funding output index')
    require(len(payload) == 3801 and payload[:5] == b'MPRO1', 'opening framing')
    require(payload[5:37] == deposit and payload[37:69] == reviewed, 'review context')
    require(payload[69:1381] == enrolled_key, 'enrolled key')
    script, _ = carrier(payload)
    require(outputs[index] == program(script), 'selected carrier output')
    with oqs.Signature('ML-DSA-44') as verifier:
        require(verifier.verify(message(deposit, reviewed), payload[1381:], enrolled_key), 'ML-DSA approval')
    require(rpc('getbestblockhash') == tip, 'tip changed during verification')
    return header['height']


def reject(expected, action):
    try:
        action()
    except InvalidReceipt as error:
        if str(error) == expected:
            return
        raise
    raise AssertionError('accepted negative control: ' + expected)


def experiment(rpc):
    rpc('createwallet', 'surveyor')
    address = rpc('getnewaddress', '', 'bech32')
    receive = bytes.fromhex(rpc('getaddressinfo', address)['scriptPubKey'])
    rpc('generatetoaddress', 102, address)
    coin = rpc('listunspent', 101)[0]
    source = bytes.fromhex(coin['txid'])[::-1]
    total = int(Decimal(str(coin['amount'])) * 100000000)
    deposit = sha(source + u32(coin['vout']))
    reviewed = sha(b'parent receipt fixture payment')
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        signature = signer.sign(message(deposit, reviewed))
    payload = b'MPRO1' + deposit + reviewed + pk + signature
    assert (len(pk), len(signature), len(payload)) == (1312, 2420, 3801)
    script, suffix = carrier(payload)
    change = total - 110000
    parent = transaction(source, coin['vout'], [(change, receive), (100000, program(script))])

    def wallet_send(raw):
        signed = rpc('signrawtransactionwithwallet', raw.hex())
        assert signed['complete'], signed
        txid = rpc('sendrawtransaction', signed['hex'])
        assert txid == hash256(raw)[::-1].hex(), 'expected native witness wallet input'
        return txid

    parent_id = wallet_send(parent)
    rpc('generatetoaddress', 1, address)
    parent_hash = bytes.fromhex(parent_id)[::-1]
    dest = [(95000, receive)]
    child = transaction(parent_hash, 1, dest)
    wire = transaction(parent_hash, 1, dest, suffix + [script])
    admission = rpc('testmempoolaccept', [wire.hex()])[0]
    assert admission['allowed'], admission
    child_id = rpc('sendrawtransaction', wire.hex())
    sibling = transaction(parent_hash, 0, [(change - 5000, receive)])
    sibling_id = wallet_send(sibling)
    block = rpc('generatetoaddress', 1, address)[0]
    height = rpc('getblockheader', block)['height']
    child_proof = bytes.fromhex(rpc('gettxoutproof', [child_id], block))
    sibling_proof = bytes.fromhex(rpc('gettxoutproof', [sibling_id], block))
    receipt = frame(child, child_proof, parent)

    def check(packet=receipt, opening=payload, deadline=height):
        return verify(rpc, packet, opening, deposit, reviewed, pk, deadline)

    assert check() == height
    reject('selected carrier output', lambda: check(frame(sibling, sibling_proof, parent)))
    reject('spender inclusion', lambda: check(frame(child, sibling_proof, parent)))
    changed_parent = parent[:-4] + u32(1)
    reject('funding txid', lambda: check(frame(child, child_proof, changed_parent)))
    changed_payload = payload[:-1] + bytes([payload[-1] ^ 1])
    reject('selected carrier output', lambda: check(opening=changed_payload))
    reject('after deadline', lambda: check(deadline=height - 1))
    rpc('invalidateblock', block)
    reject('off active chain', check)
    rpc('reconsiderblock', block)
    assert check() == height
    cached = frame(child, child_proof)
    assert len(receipt) - len(cached) == len(field(parent))
    return {'core': rpc('getnetworkinfo')['subversion'], 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'block': block, 'funding_txid': parent_id, 'opening_txid': child_id, 'sibling_txid': sibling_id, 'stripped_parent_bytes': len(parent), 'added_parent_field_bytes': len(field(parent)), 'stripped_child_bytes': len(child), 'core_spender_proof_bytes': len(child_proof), 'matched_frame_with_external_funding_output_bytes': len(cached), 'cached_payload_receipt_with_parent_bytes': len(receipt), 'receipt_plus_fixed_width_payload_bytes': len(receipt) + len(payload), 'controls': ['confirmed sibling rejected at output selection', 'sibling proof rejected for opening txid', 'changed parent rejected', 'changed signature byte rejected at carrier commitment', 'late rejected', 'disconnected rejected', 'reconnected accepted'], 'scope': 'One-input native SegWit spends, one enrolled key, a known deadline, a fully validating active-chain node and a stationary tip. Parent-field delta uses identical spender bytes and proof in both frames. Enrollment priority and completeness require separate evidence.'}


def main():
    cli = shutil.which('bitcoin-cli')
    daemon = shutil.which('bitcoind')
    if not cli or not daemon:
        raise RuntimeError('bitcoin-cli and bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-parent-receipt-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        process = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-listenonion=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

        def rpc(method, *args):
            params = [x if isinstance(x, str) else json.dumps(x) for x in args]
            result = subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=45', method, *params], capture_output=True, text=True, timeout=120)
            if result.returncode:
                raise RuntimeError(method + ': ' + result.stderr.strip())
            value = result.stdout.strip()
            if value.startswith(('[', '{')):
                return json.loads(value)
            return value

        try:
            rpc('getblockchaininfo')
            report = experiment(rpc)
            print(json.dumps(report, sort_keys=True))
            print('PASS parent txid binding, confirmed sibling selection, receipt accounting and active-chain replay')
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


if __name__ == '__main__':
    main()
