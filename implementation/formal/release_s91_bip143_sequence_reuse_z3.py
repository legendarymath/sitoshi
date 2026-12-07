import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'implementation/redteam/receipts/t005_s91_honest_301362_v1.json'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
BLOCK_SHA = 'c1a10f796ff4203ff9f85cdbfde318ca4cdccf6ed390b047ad5fc9c3054015c2'
BLOCK_ID = '171f751c74782c8f524c791a4725fe93aa2b5171d3bc0aa7a0805a8c53773ecd'
PARENT_ID = '2cf18a3c211fccef5170f64a26919d68d4dc41d23010e8e07cbdb3dc6db6e7ab'
HEADING = '== BIP143 sequence hashes in the shard 91 honest control'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def dsha(data):
    return sha(sha(data))


def archived_block():
    # Select by content digest independently of the receipt's field names.
    stack = [json.loads(RECEIPT.read_bytes())]
    while stack:
        item = stack.pop()
        if isinstance(item, dict):
            stack.extend(item.values())
        elif isinstance(item, list):
            stack.extend(item)
        elif isinstance(item, str) and len(item) == 2 * 128259:
            if re.fullmatch('[0-9a-fA-F]+', item):
                raw = bytes.fromhex(item)
                if sha(raw).hex() == BLOCK_SHA:
                    return raw
    raise ValueError('T2689 receipt lacks the identified 128259-byte serialized block in hex')


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(end <= len(self.data), 'truncated serialization')
        value = self.data[self.pos:end]
        self.pos = end
        return value

    def count(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        size, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[first]
        value = int.from_bytes(self.take(size), 'little')
        require(value >= minimum, 'noncanonical CompactSize')
        return value

    def field(self):
        return self.take(self.count())


def transaction(reader):
    start = reader.pos
    version = reader.take(4)
    require(reader.take(2) == b'\x00\x01', 'expected witness serialization in this control')
    body_start = reader.pos
    inputs = [(reader.take(36), reader.field(), reader.take(4)) for _ in range(reader.count())]
    outputs = [(reader.take(8), reader.field()) for _ in range(reader.count())]
    body = reader.data[body_start:reader.pos]
    witness = [[reader.field() for _ in range(reader.count())] for _ in inputs]
    locktime = reader.take(4)
    stripped = version + body + locktime
    full = reader.data[start:reader.pos]
    return inputs, outputs, witness, dsha(stripped), dsha(full), len(stripped)


def merkle(leaves):
    require(bool(leaves), 'empty Merkle tree')
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [dsha(level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def read_payments(raw):
    reader = Reader(raw)
    header = reader.take(80)
    require(dsha(header)[::-1].hex() == BLOCK_ID, 'block ID mismatch')
    require(header[4:36][::-1].hex() == PARENT_ID, 'parent mismatch')
    count = reader.count()
    require(count == 648, 'expected one coinbase and 647 payments')
    stripped = reader.pos
    rows = [transaction(reader) for _ in range(count)]
    stripped += sum(row[5] for row in rows)
    weight = 3 * stripped + len(raw)
    require(reader.pos == len(raw) and stripped == 57701 and weight == 301362, 'BIP141 weight mismatch')
    require(merkle([row[3] for row in rows]) == header[36:68], 'transaction Merkle root mismatch')
    coin_inputs, coin_outputs, coin_witness = rows[0][:3]
    require(len(coin_inputs) == 1 and coin_inputs[0][0] == bytes(32) + b'\xff' * 4, 'coinbase outpoint')
    require(len(coin_witness[0]) == 1 and len(coin_witness[0][0]) == 32, 'witness reserved value')
    marker = bytes.fromhex('6a24aa21a9ed')
    commitments = [script[6:38] for _, script in coin_outputs if len(script) >= 38 and script.startswith(marker)]
    witness_root = merkle([bytes(32)] + [row[4] for row in rows[1:]])
    require(commitments and commitments[-1] == dsha(witness_root + coin_witness[0][0]), 'witness commitment mismatch')
    sequences = []
    outpoints = set()
    public_keys = set()
    output_counts = {}
    for inputs, outputs, witness, _, _, _ in rows[1:]:
        require(len(inputs) == 1 and inputs[0][1] == b'', 'payment input layout')
        outpoint, _, sequence = inputs[0]
        require(outpoint not in outpoints, 'duplicate payment outpoint')
        outpoints.add(outpoint)
        require(len(witness[0]) == 2, 'payment witness item count')
        signature, public_key = witness[0]
        require(signature[:1] == b'\x30' and signature[-1:] == b'\x01', 'expected SIGHASH_ALL signature item')
        require(len(public_key) == 33 and public_key[0] in (2, 3), 'compressed public key')
        public_keys.add(public_key)
        sequences.append(sequence)
        output_counts[len(outputs)] = output_counts.get(len(outputs), 0) + 1
    require(output_counts == {1: 504, 2: 143}, 'payment output histogram mismatch')
    require(len(public_keys) == 1, 'payment witness key count differs from T2689')
    return sequences, weight


def replay(sequences):
    reference = [dsha(seq) for seq in sequences]
    previous = None
    cached = None
    misses = 0
    replayed = []
    for seq in sequences:
        require(len(seq) == 4, 'one-input sequence width')
        if seq != previous:
            cached = dsha(seq)
            previous = seq
            misses += 1
        replayed.append(cached)
    require(reference == replayed, 'sequence digest mismatch')
    runs = sum(1 for _ in itertools.groupby(sequences))
    require(runs == misses, 'independent run count mismatch')
    return misses, sha(b''.join(reference)).hex()


def prove():
    # An arbitrary deterministic digest function suffices. The proof assumes no collision bound.
    word = z3.BitVecSort(32)
    digest = z3.BitVecSort(256)
    h = z3.Function('sequence_sha256d', word, digest)
    old, seq = z3.BitVecs('old seq', 32)
    stored = z3.BitVec('stored', 256)
    valid = z3.Bool('valid')
    hit = z3.And(valid, old == seq)
    out = z3.If(hit, stored, h(seq))
    solver = z3.Solver()
    solver.add(z3.Implies(valid, stored == h(old)), out != h(seq))
    require(solver.check() == z3.unsat, 'one-entry digest invariant')
    # The post-state is valid with tag seq and digest out, so the invariant is inductive.
    # Check padding costs independently for both SHA-256 messages in SHA256d.
    size = z3.Int('message_bytes')
    solver = z3.Solver()
    solver.add(z3.Or(size == 4, size == 32), (size + 9 + 63) / 64 != 1)
    require(solver.check() == z3.unsat, 'SHA-256 compression count')
    a, b = struct.pack('<I', 1), struct.pack('<I', 2)
    for panel, expected in [([], 0), ([a], 1), ([a, a, b, b, a], 3), ([a, b, a, b], 4)]:
        require(replay(panel)[0] == expected, 'cache boundary control failed')


def check_pdfs():
    files = {p.name: p for p in RELEASES.glob('*.pdf')}
    seen = set()
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r'([0-9a-fA-F]{64})\s+\*?(.+\.pdf)', line.strip())
        require(match is not None, 'invalid public checksum row')
        name = Path(match[2]).name
        require(name in files and name not in seen, 'public checksum file set mismatch')
        require(sha(files[name].read_bytes()).hex() == match[1].lower(), 'public PDF digest mismatch: ' + name)
        seen.add(name)
    require(seen == set(files) and 'Sitoshi-PQ-BTC-v1.3.pdf' in seen, 'public checksum coverage')
    return len(seen)


def archive(section):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if HEADING in source:
        require(source.count(HEADING) == 1 and section in source, 'archive section differs from replay')
        return 'already archived'
    with tempfile.TemporaryDirectory() as tmp, tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.s91-sequence-', suffix='.typ', delete=False) as staged:
        path = Path(staged.name)
        try:
            staged.write(original + b'\n\n' + section.encode('utf-8') + b'\n')
            staged.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'archival draft changed during compilation')
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    sequences, weight = read_payments(archived_block())
    prove()
    runs, digest = replay(sequences)
    baseline = 2 * len(sequences)
    with_reuse = 2 * runs
    checked = check_pdfs()
    section = f'''{HEADING}

Turn 2689 recorded first acceptance of Bitcoin Core block `{BLOCK_ID}` at 33,948,191 ns of process CPU. The release replay checked its parent, transaction Merkle root, witness commitment and {weight:,} BIP141 WU against the archived bytes. Its 647 single-input payments carried one witness public key across 647 distinct outpoints. Of those payments, 504 had one output and 143 had two.

For each payment, BIP143 SIGHASH_ALL hashes the four sequence bytes twice. Computing this component separately for each transaction takes {baseline:,} SHA-256 compression calls. Retaining the previous sequence and its digest gave {runs:,} runs in block order and took {with_reuse:,} calls, saving {baseline - with_reuse:,}. All 647 component digests matched. Z3 verified that a cache hit preserves the digest for every 32-bit sequence under a valid stored entry. The replay counts calls for this component alone. Turn 2689 measured the whole node process during its submission interval. The R6.5 CPU comparison still requires a linked candidate measurement under matched conditions.'''
    result = archive(section)
    print(json.dumps({'status': 'honest_block_sequence_replay_passed', 'raw_block_sha256': BLOCK_SHA, 'bip141_WU': weight, 'payments': len(sequences), 'distinct_sequence_words': len(set(sequences)), 'sequence_runs': runs, 'ordinary_sequence_compressions': baseline, 'previous_sequence_cache_compressions': with_reuse, 'concatenated_component_digests_sha256': digest, 'public_PDF_hashes_checked': checked, 'archive': result, 'live_candidate_control_pairs_checked': 0, 'scope': 'Archived block commitments and BIP143 sequence components. No fresh Core timing or independent signature validation in this replay.'}))


if __name__ == '__main__':
    main()
