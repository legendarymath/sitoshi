'''Compare three relay encodings of identical SHA2-128s signatures.

Each frame starts with a mode byte and a big-endian uint16 count. All modes
carry a 32-byte public key and 32-byte message per record. Literal mode carries
the whole signature inline. The two compact modes carry the signature up to
its final XMSS layer inline, then send the top WOTS signatures in sorted
(public key, leaf) order. Authentication nodes follow in ascending height and
sorted (public key, node index) order. The folded mode omits a requested node
when both its immediate children occur in the previous requested level.
The decoder infers the entire schedule from the messages, keys and R values.

These are application payloads. Bitcoin transaction framing, consensus weight,
network latency and a change to SIT-BIP-0002 are outside this measurement.
'''
import hashlib
import io
import json
import multiprocessing as mp
import os
import platform
import statistics
import struct
import tempfile
import time
from collections import defaultdict
from contextlib import ExitStack
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/slh128s_top_tree_relay_reconstruction.json'
SIZES = (16, 64, 256, 1024)
KEYS = 8
N = 16
HEIGHT = 9
WOTS = 35 * N
SIG = 7856
PREFIX = SIG - WOTS - HEIGHT * N
LITERAL, UNIQUE, FOLDED = range(3)
LABELS = ('literal', 'unique', 'folded')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def select_algorithm():
    for alias in ('slhdsapuresha2128s', 'slhdsasha2128s', 'sphincssha2128ssimple'):
        for name in oqs.get_enabled_sig_mechanisms():
            if ''.join(c for c in name.lower() if c.isalnum()) == alias:
                return name
    raise RuntimeError('No pure SHA2-128s SLH-DSA or simple SPHINCS+ provider')


def sign_chunk(job):
    name, pk, sk, indexes = job
    records = []
    with oqs.Signature(name, secret_key=sk) as signer:
        for index in indexes:
            message = sha(b'Sitoshi SLH relay payment fixture v1' + index.to_bytes(4, 'big'))
            sig = signer.sign(message)
            require(len(pk) == 32 and len(sig) == SIG, 'unexpected provider dimensions')
            records.append((index, (pk, message, sig)))
    return records


def fixtures(name, workers):
    jobs = []
    for k in range(KEYS):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        indexes = list(range(k, max(SIZES), KEYS))
        for start in range(0, len(indexes), 8):
            jobs.append((name, pk, sk, indexes[start:start + 8]))
    with mp.get_context('spawn').Pool(workers) as pool:
        indexed = sorted(row for chunk in pool.imap_unordered(sign_chunk, jobs) for row in chunk)
    require([i for i, _ in indexed] == list(range(max(SIZES))), 'fixture ordering')
    records = [row for _, row in indexed]
    require(len({r[0] for r in records}) == KEYS, 'duplicate public key')
    require(len({r[1] for r in records}) == len(records), 'duplicate payment digest')
    return records


def top_leaf(pk, msg, prefix, domain):
    # SHA2-128s H_msg needs 30 MGF1 bytes, all in the first SHA-256 block.
    r = prefix[:N]
    digest = sha(r + pk + domain + msg)
    expanded = sha(r + pk[:N] + digest + bytes(4))
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def parent(pk, height, index, left, right):
    # Compressed SHA2 ADRS for layer 6, tree 0, type TREE (2), keypair 0.
    address = b'\x06' + bytes(8) + b'\x02' + bytes(4) + struct.pack('>II', height, index)
    return sha(pk[:N] + bytes(64 - N) + address + left + right)[:N]


def schedule(slots):
    leaves = sorted(set(slots))
    levels = [sorted({(pk, (leaf >> h) ^ 1) for pk, leaf in leaves}) for h in range(HEIGHT)]
    return leaves, levels


def collect(records, domain):
    slots, wots = [], {}
    nodes = [{} for _ in range(HEIGHT)]
    for pk, msg, sig in records:
        slot = pk, top_leaf(pk, msg, sig, domain)
        slots.append(slot)
        block = sig[PREFIX:PREFIX + WOTS]
        require(wots.setdefault(slot, block) == block, 'top WOTS coordinate conflict')
        for h in range(HEIGHT):
            key = pk, (slot[1] >> h) ^ 1
            start = PREFIX + WOTS + h * N
            value = sig[start:start + N]
            require(nodes[h].setdefault(key, value) == value, 'auth coordinate conflict')
    return slots, wots, nodes


def resolve_domain(records):
    # Pure FIPS signing frames an empty context with 00 00. The older simple
    # SPHINCS+ interface takes M directly. Check the installed provider against
    # the actual top roots before choosing a payload interpretation.
    passed = []
    for domain in (b'\x00\x00', b''):
        try:
            _, _, nodes = collect(records, domain)
            for pk in {r[0] for r in records}:
                halves = nodes[-1]
                require((pk, 0) in halves and (pk, 1) in halves, 'root coverage')
                require(parent(pk, HEIGHT, 0, halves[pk, 0], halves[pk, 1]) == pk[N:], 'public root mismatch')
        except ValueError:
            continue
        passed.append(domain)
    require(len(passed) == 1, 'could not uniquely validate H_msg framing and all public roots')
    return passed[0]


def derived(previous, pk, height, index):
    left = previous.get((pk, 2 * index))
    right = previous.get((pk, 2 * index + 1))
    if left is not None and right is not None:
        return parent(pk, height, index, left, right)
    return None


def encode(records, mode, domain):
    out = bytearray(struct.pack('>BH', mode, len(records)))
    for pk, msg, sig in records:
        out.extend(pk + msg + (sig if mode == LITERAL else sig[:PREFIX]))
    if mode == LITERAL:
        return bytes(out), 0
    slots, wots, nodes = collect(records, domain)
    leaves, levels = schedule(slots)
    for slot in leaves:
        out.extend(wots[slot])
    omissions = 0
    for h, level in enumerate(levels):
        for pk, index in level:
            value = nodes[h][pk, index]
            candidate = derived(nodes[h - 1], pk, h, index) if mode == FOLDED and h else None
            if candidate is None:
                out.extend(value)
            else:
                require(candidate == value, 'derived parent differs from stock signature')
                omissions += 1
    return bytes(out), omissions


def read_exact(reader, size):
    data = reader.read(size)
    require(len(data) == size, 'truncated frame')
    return data


def decode(payload, domain):
    reader = io.BytesIO(payload)
    mode, count = struct.unpack('>BH', read_exact(reader, 3))
    require(mode in (LITERAL, UNIQUE, FOLDED) and 0 < count <= max(SIZES), 'invalid frame header')
    size = SIG if mode == LITERAL else PREFIX
    rows = [(read_exact(reader, 32), read_exact(reader, 32), read_exact(reader, size)) for _ in range(count)]
    if mode != LITERAL:
        slots = [(pk, top_leaf(pk, msg, prefix, domain)) for pk, msg, prefix in rows]
        leaves, levels = schedule(slots)
        wots = {slot: read_exact(reader, WOTS) for slot in leaves}
        nodes = []
        for h, level in enumerate(levels):
            current = {}
            for pk, index in level:
                value = derived(nodes[-1], pk, h, index) if h and mode == FOLDED else None
                current[pk, index] = read_exact(reader, N) if value is None else value
            nodes.append(current)
        result = []
        for (pk, msg, prefix), slot in zip(rows, slots):
            path = b''.join(nodes[h][pk, (slot[1] >> h) ^ 1] for h in range(HEIGHT))
            result.append((pk, msg, prefix + wots[slot] + path))
        rows = result
    require(reader.read(1) == b'', 'trailing frame bytes')
    return rows


def reject_frame(payload, domain):
    try:
        decode(payload, domain)
    except ValueError:
        return
    raise RuntimeError('malformed frame accepted')


def measure(records, domain, verifier):
    frames, counts = zip(*(encode(records, m, domain) for m in range(3)))
    sizes = list(map(len, frames))
    slots, wots, nodes = collect(records, domain)
    expected_unique = 3 + len(slots) * (64 + PREFIX) + len(wots) * WOTS + N * sum(map(len, nodes))
    require(sizes[0] == 3 + len(slots) * (64 + SIG), 'literal accounting')
    require(sizes[1] == expected_unique and sizes[0] >= sizes[1], 'unique accounting')
    require(sizes[1] - sizes[2] == N * counts[2], 'derived node accounting')
    samples = defaultdict(list)
    for frame in frames:
        require(decode(frame, domain) == records, 'warm-up round trip')
        reject_frame(frame[:-1], domain)
        reject_frame(frame + b'\x00', domain)
    for order in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        for mode in order:
            start = time.thread_time_ns()
            decoded = decode(frames[mode], domain)
            elapsed = time.thread_time_ns() - start
            require(decoded == records, 'timed round trip')
            samples[LABELS[mode]].append(elapsed)
            del decoded
    decoded = decode(frames[FOLDED], domain)
    start = time.thread_time_ns()
    for pk, msg, sig in decoded:
        require(verifier.verify(msg, sig, pk), 'stock verification failed')
    verify_ns = time.thread_time_ns() - start
    # Flip a serialized auth byte, keeping the frame length and header intact.
    corrupt = frames[FOLDED][:-1] + bytes([frames[FOLDED][-1] ^ 1])
    changed = next((r for r, good in zip(decode(corrupt, domain), records) if r != good), None)
    require(changed is not None and not verifier.verify(changed[1], changed[2], changed[0]), 'integrity control')
    return {'payments': len(records), 'frame_bytes': dict(zip(LABELS, sizes)), 'frame_sha256': dict(zip(LABELS, (sha(f).hex() for f in frames))), 'distinct_top_wots': len(wots), 'unique_auth_nodes_by_height': list(map(len, nodes)), 'derived_nodes': counts[2], 'bytes_saved_by_duplicate_removal': sizes[0] - sizes[1], 'additional_bytes_saved_by_hashing': sizes[1] - sizes[2], 'decode_thread_ns_samples': dict(samples), 'median_decode_ms': {k: statistics.median(v) / 1e6 for k, v in samples.items()}, 'stock_verify_total_thread_ns': verify_ns, 'stock_verify_ms_per_signature': verify_ns / len(records) / 1e6}


def main():
    allowed = os.sched_getaffinity(0)
    workers = min(16, len(allowed))
    name = select_algorithm()
    records = fixtures(name, workers)
    domain = resolve_domain(records)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        with ExitStack() as stack:
            verifier = stack.enter_context(oqs.Signature(name))
            panels = [measure(records[:n], domain, verifier) for n in SIZES]
        require(panels[-1]['derived_nodes'] > 0, 'largest panel did not exercise parent reconstruction')
    finally:
        os.sched_setaffinity(0, allowed)
    dataset = {'status': 'PASS', 'algorithm': name, 'liboqs_version': str(oqs.oqs_version()), 'hmsg_domain_hex': domain.hex(), 'machine': platform.machine(), 'python': platform.python_version(), 'signing_workers': workers, 'measurement_cpu': cpu, 'public_keys_hex': sorted({r[0].hex() for r in records}), 'fixture_generation': 'Fresh randomized signatures and eight fresh keys per run. Smaller panels are prefixes of the same round-robin corpus.', 'implementation_sha256': sha(Path(__file__).read_bytes()).hex(), 'scope': 'Top XMSS layer only. Key and digest included per record. Decode includes framing, allocations and reconstruction. Stock verification is timed separately. No claim about transaction or block weight.', 'panels': panels}
    encoded = (json.dumps(dataset, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as handle:
        temp = Path(handle.name)
    try:
        temp.write_bytes(encoded)
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)), 'sha256': sha(encoded).hex(), 'algorithm': name, 'panels': [{k: p[k] for k in ('payments', 'frame_bytes', 'additional_bytes_saved_by_hashing', 'median_decode_ms', 'stock_verify_ms_per_signature')} for p in panels]}))


if __name__ == '__main__':
    main()
