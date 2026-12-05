"""Measure BIP-152 v2 missing-transaction payloads for the Turn 9 encodings."""
import hashlib
import io
import json
import os
import platform
import random
import struct
import tempfile
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'compact_relay_first_use.json'
ALG = 'ML-DSA-44'
N_TX = 96
SEED = 302152
MODES = ('inline', 'first_use')
PATTERNS = {'shared': (0,) * 8, 'interleaved': (0, 1, 0, 2, 1, 3, 2, 3), 'distinct': tuple(range(8))}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def h(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return h(h(data))


def cs(n):
    check(0 <= n < 2**64, 'CompactSize range')
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')


def field(data):
    return cs(len(data)) + data


def take(stream, n):
    data = stream.read(n)
    check(len(data) == n, 'truncated fixture')
    return data


def read_cs(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    raw = take(stream, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    check(cs(value) == bytes([tag]) + raw, 'noncanonical CompactSize')
    return value


def read_field(stream):
    return take(stream, read_cs(stream))


def tx_body(serial):
    inputs = []
    for i in range(8):
        prev = h(b'Sitoshi/relay/prevout' + struct.pack('<II', serial, i))
        inputs.append(prev + struct.pack('<I', 0) + field(b'') + bytes.fromhex('fdffffff'))
    program = b'\x00\x14' + h(b'Sitoshi/relay/output' + struct.pack('<I', serial))[:20]
    return cs(8) + b''.join(inputs) + cs(1) + struct.pack('<Q', 79000) + field(program)


def parse_tx(stream):
    start = stream.tell()
    version = take(stream, 4)
    check(take(stream, 2) == b'\x00\x01', 'witness marker and flag')
    body_start = stream.tell()
    n_inputs = read_cs(stream)
    check(n_inputs == 8, 'fixture input count')
    for _ in range(n_inputs):
        take(stream, 36)
        read_field(stream)
        take(stream, 4)
    n_outputs = read_cs(stream)
    check(n_outputs == 1, 'fixture output count')
    for _ in range(n_outputs):
        take(stream, 8)
        read_field(stream)
    body_end = stream.tell()
    stacks = [tuple(read_field(stream) for _ in range(read_cs(stream))) for _ in range(n_inputs)]
    lock = take(stream, 4)
    end = stream.tell()
    view = stream.getbuffer()
    stripped = version + bytes(view[body_start:body_end]) + lock
    return stripped, stacks, hash256(view[start:end])


def message(stripped, i, commitment):
    return h(b'Sitoshi/relay/fixture-message' + stripped + struct.pack('<I', i) + commitment)


def make_pair(serial, kind, signers, keys, verifier):
    body = tx_body(serial)
    version = struct.pack('<i', 2)
    lock = bytes(4)
    stripped = version + body + lock
    stacks = {mode: [] for mode in MODES}
    commitments = []
    seen = set()
    for i, slot in enumerate(PATTERNS[kind]):
        key = keys[slot]
        commitment = h(key)
        commitments.append(commitment)
        sig = signers[slot].sign(message(stripped, i, commitment))
        check(len(sig) == 2420, 'ML-DSA-44 signature length')
        stacks['inline'].append((sig, key))
        stacks['first_use'].append((sig,) if commitment in seen else (sig, key))
        seen.add(commitment)
    pair = {}
    for mode in MODES:
        witness = b''.join(cs(len(stack)) + b''.join(field(item) for item in stack) for stack in stacks[mode])
        raw = version + b'\x00\x01' + body + witness + lock
        reader = io.BytesIO(raw)
        decoded, items, wid = parse_tx(reader)
        check(reader.tell() == len(raw) and decoded == stripped, 'transaction round trip')
        revealed = {}
        for i, (stack, commitment) in enumerate(zip(items, commitments)):
            if len(stack) == 2:
                sig, key = stack
                check(len(key) == 1312 and h(key) == commitment, 'inline key commitment')
                revealed[commitment] = key
            else:
                check(mode == 'first_use' and len(stack) == 1 and commitment in revealed, 'unresolved key')
                sig, key = stack[0], revealed[commitment]
            check(verifier.verify(message(decoded, i, commitment), sig, key), 'decoded signature')
        pair[mode] = {'raw': raw, 'wid': wid, 'weight': 3 * len(decoded) + len(raw)}
    if kind == 'interleaved':
        check([pair[m]['weight'] for m in MODES] == [31390, 26130], 'Turn 9 weight replay')
    if kind == 'distinct':
        check(pair['inline']['raw'] == pair['first_use']['raw'], 'distinct-key control')
    return pair


def request(block_id, indexes):
    last = -1
    gaps = []
    for idx in indexes:
        check(last < idx, 'request indexes must increase')
        gaps.append(cs(idx - last - 1))
        last = idx
    return block_id + cs(len(indexes)) + b''.join(gaps)


def parse_request(payload, block_id):
    reader = io.BytesIO(payload)
    check(take(reader, 32) == block_id, 'request block identifier')
    indexes = []
    last = -1
    for _ in range(read_cs(reader)):
        last += 1 + read_cs(reader)
        indexes.append(last)
    check(reader.read() == b'', 'trailing request data')
    return indexes


def measure(corpus, mode, indexes, block_id):
    if not indexes:
        return {'getblocktxn_B': 0, 'blocktxn_B': 0, 'transaction_B': 0, 'recovery_payload_B': 0}
    req = request(block_id, indexes)
    requested = parse_request(req, block_id)
    check(requested == indexes, 'request index round trip')
    # The coinbase is prefilled at index zero. Corpus entries start at block index one.
    selected = [corpus[i - 1][mode] for i in requested]
    tx_bytes = b''.join(entry['raw'] for entry in selected)
    response = block_id + cs(len(selected)) + tx_bytes
    reader = io.BytesIO(response)
    check(take(reader, 32) == block_id and read_cs(reader) == len(requested), 'response header')
    for entry in selected:
        _, _, wid = parse_tx(reader)
        check(wid == entry['wid'], 'response wtxid or order')
    check(reader.read() == b'', 'trailing response data')
    return {'getblocktxn_B': len(req), 'blocktxn_B': len(response), 'transaction_B': len(tx_bytes), 'recovery_payload_B': len(req) + len(response)}


def run():
    from contextlib import ExitStack
    # Check against literal wire bytes independently of the paired reader and writer.
    check(request(bytes(32), [1, 3, 257])[32:] == bytes.fromhex('030101fdfd00'), 'differential-index vector')
    kinds = [tuple(PATTERNS)[i % len(PATTERNS)] for i in range(N_TX)]
    with ExitStack() as contexts:
        signers = [contexts.enter_context(oqs.Signature(ALG)) for _ in range(8)]
        keys = [s.generate_keypair() for s in signers]
        check(len(set(keys)) == 8 and all(len(k) == 1312 for k in keys), 'key corpus')
        verifier = contexts.enter_context(oqs.Signature(ALG))
        corpus = [make_pair(i, kind, signers, keys, verifier) for i, kind in enumerate(kinds)]
    positions = list(range(1, N_TX + 1))
    shuffled = positions.copy()
    random.Random(SEED).shuffle(shuffled)
    cases = {f'mixed_{n}': sorted(shuffled[:n]) for n in (0, 1, 12, 48, 96)}
    for kind in PATTERNS:
        cases[f'only_{kind}'] = [i for i in positions if kinds[i - 1] == kind]
    block_ids = {m: hash256(b'Sitoshi/relay/fixture-id' + b''.join(tx[m]['wid'] for tx in corpus)) for m in MODES}
    weights = {m: sum(tx[m]['weight'] for tx in corpus) for m in MODES}
    for mode in MODES:
        check(len({tx[mode]['wid'] for tx in corpus}) == N_TX, 'duplicate transaction')
    rows = []
    for name, indexes in cases.items():
        modes = {m: measure(corpus, m, indexes, block_ids[m]) for m in MODES}
        saved = modes['inline']['recovery_payload_B'] - modes['first_use']['recovery_payload_B']
        expected = sum((8 - len(set(PATTERNS[kinds[i - 1]]))) * len(field(keys[0])) for i in indexes)
        check(saved == expected and modes['inline']['getblocktxn_B'] == modes['first_use']['getblocktxn_B'], 'matched-request accounting')
        rows.append({'case': name, 'missing_indexes': indexes, 'missing_transactions': len(indexes), 'modes': modes, 'saved_recovery_payload_B': saved})
    return {'schema_version': 1, 'algorithm': ALG, 'python': platform.python_version(), 'shuffle_seed': SEED, 'transaction_count': N_TX, 'key_slots_by_pattern': PATTERNS, 'transaction_weight_sum_WU': weights, 'rows': rows, 'scope': 'BIP-152 v2 getblocktxn and blocktxn message payloads with prescribed misses. Position zero denotes a prefilled coinbase. Block identifiers, prevouts and per-input signing messages are fixtures. Both encodings use the same real signatures. First-use follows the Turn 9 single-item reference witness. Measurements exclude initial compact blocks, transport framing, mempool announcements and network time. Miss frequencies are scenarios.'}


def main():
    report = run()
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        check(json.loads(tmp.read_text(encoding='utf-8'))['rows'] == report['rows'], 'dataset readback')
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    for row in report['rows']:
        print(json.dumps({'case': row['case'], 'missing': row['missing_transactions'], 'inline_B': row['modes']['inline']['recovery_payload_B'], 'first_use_B': row['modes']['first_use']['recovery_payload_B'], 'saved_B': row['saved_recovery_payload_B']}))
    print('PASS', DEST)


if __name__ == '__main__':
    main()
