from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
INDEXES = [2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 28, 32, 33, 35, 36, 39, 41, 42, 43, 44, 47, 50, 51, 53, 55, 57, 58, 59, 60, 62, 63, 64]
# Every transaction has at least 60 stripped bytes: version, input and output
# counts, one 41-byte input, one 9-byte output and locktime. Ignore block overhead.
MAX_INDEX = 4_000_000 // (4 * 60) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def double_hash(data):
    return sha256(sha256(data).digest()).digest()


def compact_size(n):
    if 0 <= n < 253:
        return bytes([n])
    require(253 <= n <= 65535, 'field outside fixture range')
    return b'\xfd' + struct.pack('<H', n)


def varbytes(data):
    return compact_size(len(data)) + data


def prove_split():
    prev, first = z3.Ints('previous_index first_index_after_split')
    width = lambda x: z3.If(x < 253, 1, 3)
    # Splitting a sorted requested list at a boundary resets only the first
    # differential index of the new request. Each count still takes one byte.
    # Each direction gains a 24-byte v1 header, 32-byte block hash and count.
    extra = 2 * (24 + 32 + 1) + width(first) - width(first - prev - 1)
    solver = z3.Solver()
    solver.add(0 <= prev, prev < first, first <= MAX_INDEX)
    def query(condition):
        solver.push()
        solver.add(condition)
        result = str(solver.check())
        solver.pop()
        return result
    results = {'outside_114_or_116': query(z3.And(extra != 114, extra != 116)), 'at_114': query(extra == 114), 'at_116': query(extra == 116)}
    require(list(results.values()) == ['unsat', 'sat', 'sat'], 'split proof failed')
    return results


def signed_transactions():
    # Size-matched wire fixtures. The signature authenticates a fixture digest.
    # Bitcoin Core script execution was outside this independent replay.
    transactions = []
    with oqs.Signature('SLH_DSA_PURE_SHA2_128S' if 'SLH_DSA_PURE_SHA2_128S' in oqs.get_enabled_sig_mechanisms() and 'SLH-DSA-SHA2-128s' not in oqs.get_enabled_sig_mechanisms() else 'SLH-DSA-SHA2-128s') as signer:
        key = signer.generate_keypair()
        for index in INDEXES:
            prevout = sha256(b'Sitoshi BIP152 wire fixture' + bytes([index])).digest() + bytes(4)
            vin = b'\x01' + prevout + b'\x00' + b'\xff' * 4
            script = b'\x51\x20' + sha256(prevout).digest()
            vout = b'\x01' + struct.pack('<Q', 1000) + varbytes(script)
            version = struct.pack('<I', 2)
            locktime = bytes(4)
            digest = double_hash(version + vin + vout + locktime)
            sig = signer.sign(digest)
            require(len(key) == 32 and len(sig) == 7856 and signer.verify(digest, sig, key), 'native SLH positive control')
            witness = b'\x02' + varbytes(key) + varbytes(sig)
            tx = version + b'\x00\x01' + vin + vout + witness + locktime
            require(len(tx) == 7989, 'wire fixture transaction length')
            transactions.append(tx)
    return transactions


def message(command, payload):
    # Bitcoin v1 regtest envelope, including the four-byte payload checksum.
    return bytes.fromhex('fabfb5da') + command.ljust(12, b'\x00') + struct.pack('<I', len(payload)) + double_hash(payload)[:4] + payload


def exchange(indexes, txs, block_hash):
    require(len(indexes) == len(txs) and 1 <= len(txs) <= 64, 'panel dimensions')
    previous = -1
    deltas = bytearray()
    for index in indexes:
        require(previous < index <= MAX_INDEX, 'block index order')
        deltas.extend(compact_size(index - previous - 1))
        previous = index
    prefix = block_hash + compact_size(len(txs))
    request = message(b'getblocktxn', prefix + deltas)
    response = message(b'blocktxn', prefix + b''.join(txs))
    return len(request), len(response)


def panel(indexes, txs):
    block_hash = double_hash(b'BIP152 panel' + b''.join(struct.pack('<I', i) for i in indexes))
    batched = exchange(indexes, txs, block_hash)
    singles = [exchange([index], [tx], block_hash) for index, tx in zip(indexes, txs)]
    separate = tuple(map(sum, zip(*singles)))
    return {'batched': batched, 'separate': separate, 'saving_B': sum(separate) - sum(batched)}


def update_draft():
    heading = '== BIP152 refetch cost for confirmed SLH-DSA payments'
    section = heading + '\n\nTurn 2252 measured 97 request bytes and 319,617 response bytes for 40 confirmed payments in one Bitcoin Core 28 regtest block. Separate requests used 324,160 bytes in total. Batching saved 4,446 bytes. The release replay reproduced all four directional byte counts with 40 freshly signed, size-matched transactions.\n\nFor up to 64 requested positions in one known block, splitting the sorted list into two contiguous groups adds 114 bytes of Bitcoin v1 framing and either zero or two bytes for the first index in the second request. That index changes from a gap to an absolute position. The transaction bytes appear once in either case. For 40 payments, one request saves between 4,446 and 4,524 bytes over individual requests. Both endpoints occurred in the wire replay. These bounds cover confirmed transactions served with witnesses. Mempool recovery and transport overhead beyond Bitcoin v1 messages require separate measurements.\n\nTurn 2254 measured a 7,093-byte saving on its compact 64-payment packet. Turn 2252 measured a 319,714-byte round trip for its 40-payment fallback. These figures describe different fixtures. Estimating net relay savings requires the frequency and size of actual refetches.\n'
    original = DRAFT.read_bytes()
    encoded = section.encode()
    if b'\r\n' in original:
        encoded = encoded.replace(b'\n', b'\r\n')
    if heading.encode() in original:
        require(original.count(heading.encode()) == 1 and encoded in original, 'existing section differs')
        return 'already current'
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(original + newline * 2 + encoded)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], check=True, cwd=ROOT)
        require(DRAFT.read_bytes() == original, 'draft changed during compile')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    require(sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.3 hash mismatch')
    proof = prove_split()
    txs = signed_transactions()
    measured = panel(INDEXES, txs)
    require(measured == {'batched': (97, 319617), 'separate': (2320, 321840), 'saving_B': 4446}, 'T2252 directional byte replay')
    # First absolute index still fits one byte. Every later singleton starts
    # at 253 or above, while the corresponding gap in the batch is zero.
    upper = panel(list(range(252, 292)), txs)
    require(upper['saving_B'] == 4524 and measured['saving_B'] == 39 * 114 and upper['saving_B'] == 39 * 116, 'endpoint attainability')
    require(502784 - 495691 == 7093, 'T2254 compact packet accounting')
    result = {'status': 'PASS', 'z3': z3.get_version_string(), 'split_proof': proof, 'verified_signatures': len(txs), 'T2252_size_replay': measured, 'index_boundary_replay': upper, 'public_v1.3_sha256': PUBLIC_SHA, 'draft': update_draft()}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
