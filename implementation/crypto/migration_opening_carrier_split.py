"""Compare two P2WSH carriers for the same already-signed migration evidence.

The funding output commits to the entire payload in either layout. Publishing
requires knowledge of the opening, with no separate publisher credential.
This fixture measures transport after signing. It does not implement the
migration registration rule or confer authority over the legacy deposit.
"""
import hashlib
import json
import shutil
import socket
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
MAGIC = b'SIT/carrier/1\x00'
MESSAGE = hashlib.sha256(b'Sitoshi carrier comparison / reviewed payment').digest()
SCRIPT_LIMIT = 3600
ARG_LIMIT = 80
PUSH_LIMIT = 520
FUND_SAT = 100000
FEE_SAT = 5000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('length outside fixture range')


def field(data):
    return compact(len(data)) + data


def push(data):
    n = len(data)
    require(0 < n <= PUSH_LIMIT, 'invalid literal length')
    if n <= 75:
        return bytes([n]) + data
    if n <= 255:
        return b'\x4c' + bytes([n]) + data
    return b'\x4d' + struct.pack('<H', n) + data


def chunks(data, width):
    return [data[i:i + width] for i in range(0, len(data), width)]


def approval():
    with oqs.Signature(ALG) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(MESSAGE)
    return MAGIC + MESSAGE + struct.pack('<HH', len(key), len(signature)) + key + signature, key


def check_approval(payload, enrolled_key):
    head = MAGIC + MESSAGE
    require(payload.startswith(head), 'wrong reviewed payment or carrier format')
    pos = len(head)
    key_len, sig_len = struct.unpack_from('<HH', payload, pos)
    pos += 4
    require(len(payload) == pos + key_len + sig_len, 'approval length mismatch')
    key = payload[pos:pos + key_len]
    require(key == enrolled_key, 'enrolled key mismatch')
    with oqs.Signature(ALG) as verifier:
        require(verifier.verify(MESSAGE, payload[pos + key_len:], key), 'invalid approval')


def layout(payload, split):
    prefix = payload[:split]
    suffix = chunks(payload[split:], ARG_LIMIT)
    # OP_0 OP_IF <literal pushes> OP_ENDIF. These bytes are committed by P2WSH.
    literals = b''
    if prefix:
        literals = b'\x00\x63' + b''.join(push(x) for x in chunks(prefix, PUSH_LIMIT)) + b'\x68'
    # OP_SHA256 PUSH32 <digest> OP_EQUALVERIFY for each remaining stack item.
    checks = b''.join(b'\xa8\x20' + sha(x) + b'\x88' for x in suffix)
    script = literals + checks + b'\x51'
    return list(reversed(suffix)) + [script]


def witness_bytes(stack):
    return compact(len(stack)) + b''.join(field(x) for x in stack)


def choose_split(payload):
    # Minimize actual serialized witness bytes over every prefix length in this
    # layout family. Ties favor the shorter script. Core checks the winner.
    candidates = []
    for split in range(len(payload) + 1):
        stack = layout(payload, split)
        if len(stack[-1]) <= SCRIPT_LIMIT and len(stack) - 1 <= 100:
            candidates.append((len(witness_bytes(stack)), len(stack[-1]), split))
    require(candidates, 'no candidate fits carrier limits')
    return min(candidates)[2], len(candidates)


def recover(stack, funded_program):
    require(bool(stack), 'missing witness')
    script = stack[-1]
    require(funded_program == b'\x00\x20' + sha(script), 'wrong funding commitment')
    prefix = bytearray()
    pos = 0
    if script.startswith(b'\x00\x63'):
        pos = 2
        while pos < len(script) and script[pos] != 0x68:
            op = script[pos]
            pos += 1
            if 1 <= op <= 75:
                n = op
            elif op in (0x4c, 0x4d):
                width = 1 if op == 0x4c else 2
                require(pos + width <= len(script), 'truncated push length')
                n = int.from_bytes(script[pos:pos + width], 'little')
                pos += width
            else:
                raise ValueError('unexpected opcode in literal prefix')
            require(0 < n <= PUSH_LIMIT and pos + n <= len(script), 'invalid literal')
            prefix.extend(script[pos:pos + n])
            pos += n
        require(script[pos:pos + 1] == b'\x68', 'unterminated literal prefix')
        pos += 1
    suffix = list(reversed(stack[:-1]))
    for part in suffix:
        require(0 < len(part) <= ARG_LIMIT, 'invalid argument size')
        expected = b'\xa8\x20' + sha(part) + b'\x88'
        require(script[pos:pos + len(expected)] == expected, 'chunk commitment mismatch')
        pos += len(expected)
    require(script[pos:] == b'\x51', 'unexpected carrier script tail')
    payload = bytes(prefix) + b''.join(suffix)
    require(layout(payload, len(prefix)) == stack, 'noncanonical carrier encoding')
    return payload


def spend(parent, index, destination, stack):
    outpoint = bytes.fromhex(parent)[::-1] + struct.pack('<I', index)
    txin = outpoint + b'\x00' + b'\xff' * 4
    txout = struct.pack('<Q', FUND_SAT - FEE_SAT) + field(destination)
    return (struct.pack('<I', 2) + b'\x00\x01\x01' + txin + b'\x01' + txout
            + witness_bytes(stack) + bytes(4)).hex()


def cli_arg(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.options = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.proc = subprocess.Popen([shutil.which('bitcoind') or 'bitcoind', *self.options,
                                      '-server', '-listen=0', '-connect=0', '-acceptnonstdtxn=0',
                                      '-fallbackfee=0.0002', '-printtoconsole=0'])

    def rpc(self, method, *args):
        cmd = ['bitcoin-cli', *self.options, '-rpcwait', '-rpcwaittimeout=30', method]
        result = subprocess.run(cmd + [cli_arg(x) for x in args], capture_output=True,
                                text=True, timeout=60, check=False)
        if result.returncode:
            raise RuntimeError(method + ' failed: ' + result.stderr.strip())
        raw = result.stdout.strip()
        if raw.startswith(('{', '[')):
            return json.loads(raw)
        return raw

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=30)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()


def compare(node):
    payload, enrolled_key = approval()
    check_approval(payload, enrolled_key)
    split, admissible = choose_split(payload)
    require(0 < split < len(payload), 'fixture did not exercise both storage locations')
    positions = {'all_chunk_hashes': 0, 'inline_prefix': split}
    stacks = {name: layout(payload, k) for name, k in positions.items()}
    programs = {name: b'\x00\x20' + sha(stack[-1]) for name, stack in stacks.items()}
    require(len(set(programs.values())) == len(programs), 'funding outputs must be distinct')
    node.rpc('createwallet', 'carrier')
    miner = node.rpc('getnewaddress', '', 'bech32')
    node.rpc('generatetoaddress', 101, miner)
    dest = bytes.fromhex(node.rpc('getaddressinfo', miner)['scriptPubKey'])
    addresses = {node.rpc('decodescript', program.hex())['address']: 0.001
                 for program in programs.values()}
    parent = node.rpc('sendmany', '', addresses)
    parent_block = node.rpc('generatetoaddress', 1, miner)[0]
    funding = node.rpc('getrawtransaction', parent, True, parent_block)
    rows = {}
    for name, stack in stacks.items():
        matched = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == programs[name].hex()]
        require(len(matched) == 1 and matched[0]['value'] == 0.001, 'unexpected funding output')
        raw = spend(parent, matched[0]['n'], dest, stack)
        policy = node.rpc('testmempoolaccept', [raw])[0]
        require(policy.get('allowed') is True, 'standard relay rejected ' + name + ': ' + str(policy))
        txid = node.rpc('sendrawtransaction', raw)
        rows[name] = {'txid': txid, 'prefix_bytes': positions[name], 'script_bytes': len(stack[-1]),
                      'stack_arguments': len(stack) - 1, 'witness_field_bytes': len(witness_bytes(stack)),
                      'standard_policy_accepted': True}
    block = node.rpc('generatetoaddress', 1, miner)[0]
    for name, row in rows.items():
        tx = node.rpc('getrawtransaction', row['txid'], True, block)
        mined_stack = [bytes.fromhex(x) for x in tx['vin'][0]['txinwitness']]
        recovered = recover(mined_stack, programs[name])
        require(recovered == payload, 'mined payload differs from the signed bytes')
        check_approval(recovered, enrolled_key)
        row.update(serialized_bytes=tx['size'], weight_wu=tx['weight'], vsize=tx['vsize'],
                   recovered_sha256=sha(recovered).hex())
    baseline, revised = rows['all_chunk_hashes'], rows['inline_prefix']
    delta = {k: baseline[k] - revised[k] for k in ('weight_wu', 'vsize', 'serialized_bytes')}
    require(delta['weight_wu'] == delta['serialized_bytes'] ==
            baseline['witness_field_bytes'] - revised['witness_field_bytes'], 'weight reconciliation failed')
    require(delta['vsize'] > 0, 'no virtual-size saving')
    return {'core': node.rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(),
            'algorithm': ALG, 'payload_bytes': len(payload), 'size_admissible_splits': admissible,
            'fee_sat_each': FEE_SAT, 'rows': rows, 'saving_per_reveal': delta,
            'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'scope': 'One signed fixture, two equal-value P2WSH funding outputs in the same parent. '
                     'The saving measures reveal serialization. Enrollment, receipt paths, fee-market '
                     'behavior and completeness of competing openings are outside the fixture.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-carrier-') as directory:
        node = Node(directory)
        try:
            report = compare(node)
        finally:
            node.close()
    print(json.dumps(report, sort_keys=True))
    print('PASS standard relay, confirmed spends, identical recovered approval and wire accounting')
