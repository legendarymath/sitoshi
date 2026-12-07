"""Audit the signed workload of the T2666 honest control from block bytes.

Run with a T2666 fixture JSON path, or omit it to use the archived RunPod path.
If the default archive has expired, the original builder may recover the bytes.
The pinned block digest applies in both cases. Use --manifest FILE to export the
ordered input records. The CPU time of this audit is outside the R6.5 metric.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

TARGET = 'fe65f6234e10dcde9cf8c49094d3ec35e430514f12f26ac0c591d5b77bc6a126'
PARENT = '603dd25252f229d1dd1af220a0c14b4c69cfbf6f2d6f78ba6ba262f26bb09ac7'
ARCHIVE = Path('/tmp/r65-8744-bd5euauf.json')
BUILDER = Path(__file__).with_name('sit_bip_0002_exact_8744_wu_honest_control.py')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def double_sha(data):
    return sha(sha(data))


class Reader:
    def __init__(self, raw):
        self.raw = raw
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(end <= len(self.raw), 'truncated serialization')
        data = self.raw[self.pos:end]
        self.pos = end
        return data

    def count(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        width, floor = {253: (2, 253), 254: (4, 65536), 255: (8, 2**32)}[tag]
        value = int.from_bytes(self.take(width), 'little')
        require(value >= floor, 'nonminimal CompactSize')
        return value

    def vector(self):
        return self.take(self.count())


def transaction(r):
    version = r.take(4)
    witness = r.raw[r.pos:r.pos + 1] == b'\x00'
    if witness:
        require(r.take(2) == b'\x00\x01', 'unexpected transaction flag')
    start = r.pos
    inputs = []
    for _ in range(r.count()):
        inputs.append((r.take(36), r.vector(), r.take(4)))
    outputs = []
    for _ in range(r.count()):
        begin = r.pos
        amount = r.take(8)
        script = r.vector()
        outputs.append((amount, script, r.raw[begin:r.pos]))
    body = r.raw[start:r.pos]
    stacks = [[r.vector() for _ in range(r.count())] for _ in inputs] if witness else [[] for _ in inputs]
    lock = r.take(4)
    base = version + body + lock
    return dict(txid=double_sha(base), base=len(base), version=version, lock=lock,
                inputs=inputs, outputs=outputs, stacks=stacks)


def block(raw):
    r = Reader(raw)
    header = r.take(80)
    count = r.count()
    overhead = r.pos
    require(count > 0, 'empty block')
    txs = [transaction(r) for _ in range(count)]
    require(r.pos == len(raw), 'trailing block bytes')
    layer = [tx['txid'] for tx in txs]
    while len(layer) > 1:
        if len(layer) % 2:
            layer.append(layer[-1])
        layer = [double_sha(a + b) for a, b in zip(layer[::2], layer[1::2])]
    require(layer[0] == header[36:68], 'transaction Merkle root mismatch')
    stripped = overhead + sum(tx['base'] for tx in txs)
    return txs, stripped


def blobs(value):
    if isinstance(value, str) and len(value) >= 162 and len(value) % 2 == 0:
        try:
            yield bytes.fromhex(value)
        except ValueError:
            pass
    elif isinstance(value, dict):
        for item in value.values():
            yield from blobs(item)
    elif isinstance(value, list):
        for item in value:
            yield from blobs(item)


def load_fixture(supplied):
    if supplied is not None:
        return supplied
    if ARCHIVE.is_file():
        return ARCHIVE
    completed = subprocess.run([sys.executable, str(BUILDER)], capture_output=True,
                               text=True, check=True, timeout=210)
    for line in reversed(completed.stdout.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('block_sha256') == TARGET and row.get('bundle_path'):
            return Path(row['bundle_path'])
    raise ValueError('builder did not return the pinned T2666 fixture')


def digest(tx, index, amount, key_hash, flag):
    require(flag in (1, 2, 3, 129, 130, 131), 'unexpected sighash flag')
    mode = flag & 31
    single_input = bool(flag & 128)
    blank = bytes(32)
    inputs = tx['inputs']
    outputs = tx['outputs']
    prevouts = blank if single_input else double_sha(b''.join(i[0] for i in inputs))
    sequences = blank
    if not single_input and mode == 1:
        sequences = double_sha(b''.join(i[2] for i in inputs))
    output_hash = blank
    if mode == 1:
        output_hash = double_sha(b''.join(o[2] for o in outputs))
    elif mode == 3 and index < len(outputs):
        output_hash = double_sha(outputs[index][2])
    outpoint, _, sequence = inputs[index]
    script_code = b'\x19\x76\xa9\x14' + key_hash + b'\x88\xac'
    return double_sha(tx['version'] + prevouts + sequences + outpoint + script_code +
                      amount + sequence + output_hash + tx['lock'] + flag.to_bytes(4, 'little'))


def verify(key, signature, message, scratch):
    # OpenSSL pkeyutl takes the already-hashed ECDSA digest in this mode.
    require(len(key) == 33 and key[0] in (2, 3), 'expected compressed public key')
    pub = scratch / 'public.der'
    sig = scratch / 'signature.der'
    pub.write_bytes(bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200') + key)
    sig.write_bytes(signature)
    result = subprocess.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-keyform', 'DER',
                             '-inkey', str(pub), '-sigfile', str(sig)], input=message,
                            capture_output=True, check=False)
    require(result.returncode == 0, 'independent ECDSA verification failed')


def audit(path, scratch):
    fixture = json.loads(path.read_bytes())
    by_id = {}
    target = None
    for raw in blobs(fixture):
        if len(raw) < 81:
            continue
        if sha(raw).hex() == TARGET:
            target = raw
        by_id.setdefault(double_sha(raw[:80]), []).append(raw)
    require(target is not None, 'pinned full block missing from fixture')
    require(target[4:36][::-1].hex() == PARENT, 'wrong parent')
    txs, base = block(target)
    weight = 3 * base + len(target)
    require(weight == 8744 and len(txs) == 11, 'control weight or payment count changed')
    require(txs[0]['inputs'][0][0] == bytes(32) + b'\xff' * 4, 'missing coinbase')
    payments = txs[1:]
    outpoints = [i[0] for tx in payments for i in tx['inputs']]
    require(len(outpoints) == len(set(outpoints)) == 16, 'control input set changed')
    needed = set(outpoints)
    funding = {}

    def collect(tx, block_id):
        for index, (amount, script, _) in enumerate(tx['outputs']):
            op = tx['txid'] + index.to_bytes(4, 'little')
            if op in needed:
                funding[op] = (amount, script, block_id)
                needed.remove(op)

    ancestor = target[4:36]
    seen = set()
    while needed and ancestor in by_id:
        require(ancestor not in seen, 'ancestor cycle')
        seen.add(ancestor)
        versions = set(by_id[ancestor])
        require(len(versions) == 1, 'ambiguous ancestor bytes')
        raw = versions.pop()
        ancestor_txs, _ = block(raw)
        for tx in ancestor_txs:
            collect(tx, ancestor[::-1].hex())
        ancestor = raw[4:36]

    rows = []
    target_id = double_sha(target[:80])[::-1].hex()
    for tx in payments:
        for index, ((op, scriptsig, _), stack) in enumerate(zip(tx['inputs'], tx['stacks'])):
            require(op in funding, 'missing prior funding output')
            amount, script, source = funding[op]
            require(not scriptsig and len(stack) == 2, 'expected native P2WPKH witness')
            signed, key = stack
            require(len(signed) > 1, 'missing signature or sighash flag')
            key_hash = hashlib.new('ripemd160', sha(key)).digest()
            require(script == b'\x00\x14' + key_hash, 'funded script does not commit to witness key')
            message = digest(tx, index, amount, key_hash, signed[-1])
            verify(key, signed[:-1], message, scratch)
            rows.append(dict(payment_txid=tx['txid'][::-1].hex(), input_index=index,
                             funding_block=source, funding_txid=op[:32][::-1].hex(),
                             vout=int.from_bytes(op[32:], 'little'), amount_sat=int.from_bytes(amount, 'little'),
                             pubkey=key.hex(), sighash_byte=signed[-1], digest=message.hex(),
                             witness_signature=signed.hex()))
        collect(tx, target_id)
    require(not needed and len(rows) == 16, 'incomplete funding audit')
    return dict(block_sha256=TARGET, block_id=target_id, parent=PARENT, bip141_WU=weight,
                stripped_bytes=base, full_bytes=len(target), payments=len(payments), inputs=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixture', type=Path, nargs='?')
    parser.add_argument('--manifest', type=Path)
    args = parser.parse_args()
    path = load_fixture(args.fixture)
    with tempfile.TemporaryDirectory() as scratch:
        result = audit(path, Path(scratch))
    data = json.dumps(result, sort_keys=True, separators=(',', ':')).encode('ascii') + b'\n'
    if args.manifest:
        args.manifest.write_bytes(data)
    rows = result['inputs']
    print(json.dumps(dict(status='honest_control_signatures_verified', block_sha256=TARGET,
                          bip141_WU=result['bip141_WU'], payments=result['payments'],
                          verified_signatures=len(rows), distinct_pubkeys=len({r['pubkey'] for r in rows}),
                          sighash_bytes=sorted({r['sighash_byte'] for r in rows}),
                          manifest_sha256=sha(data).hex(), scope='T2666 honest control only')))


if __name__ == '__main__':
    main()
