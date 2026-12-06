"""Measure SLH-DSA-SHA2-128s top authentication-path reconstruction.

Both experimental encodings receive the same ordered (public key, payment digest)
context. Each sends a mode byte, two-byte count, all signature prefixes, then a
canonical dictionary of 16-byte nodes. Mode 0 sends each addressed node once.
Mode 1 omits a requested parent if both children are also requested. The decoder
can determine every omitted position before reading the dictionary. This measures
signature transport within a known request, not a Bitcoin blocktxn message.
"""
import hashlib
import json
import re
import time

import oqs


N = 16
HEIGHT = 9
TOP_LAYER = 6
SIG_BYTES = 7856
PREFIX_BYTES = SIG_BYTES - HEIGHT * N
MAX_PAYMENTS = 64


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def select_algorithm():
    enabled = {re.sub('[^a-z0-9]', '', name.lower()): name
               for name in oqs.get_enabled_sig_mechanisms()}
    for label, domain in [('slhdsapuresha2128s', b'\x00\x00'),
                          ('slhdsasha2128s', b'\x00\x00'),
                          ('sphincssha2128ssimple', b'')]:
        if label in enabled:
            return enabled[label], domain
    raise RuntimeError('no supported pure SHA2-128s mechanism in liboqs')


def top_leaf(pk, message, prefix, domain):
    # H_msg for SHA2-128s. The first MGF1 block contains the whole tree field.
    randomizer = prefix[:N]
    digest = hashlib.sha256(randomizer + pk + domain + message).digest()
    block = hashlib.sha256(randomizer + pk[:N] + digest + bytes(4)).digest()
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def coordinates(pk, message, prefix, domain):
    leaf = top_leaf(pk, message, prefix, domain)
    return [(height, pk, (leaf >> height) ^ 1) for height in range(HEIGHT)]


def children(coord):
    height, pk, index = coord
    return (height - 1, pk, 2 * index), (height - 1, pk, 2 * index + 1)


def parent_hash(coord, left, right):
    height, pk, index = coord
    # Compressed SHA2 tree address: layer, tree, type, padding, height, index.
    addr = (bytes([TOP_LAYER]) + bytes(8) + b'\x02' + bytes(4)
            + height.to_bytes(4, 'big') + index.to_bytes(4, 'big'))
    seeded_block = pk[:N] + bytes(64 - N)
    return hashlib.sha256(seeded_block + addr + left + right).digest()[:N]


def omitted(mode, coord, requested):
    if mode == 0 or coord[0] == 0:
        return False
    left, right = children(coord)
    return left in requested and right in requested


def encode(records, mode, domain):
    require(mode in (0, 1) and 0 < len(records) <= MAX_PAYMENTS, 'invalid frame')
    frame = bytearray([mode])
    frame.extend(len(records).to_bytes(2, 'big'))
    originals = {}
    for pk, msg, sig in records:
        require(len(pk) == 32 and len(msg) == 32 and len(sig) == SIG_BYTES, 'fixture width')
        frame.extend(sig[:PREFIX_BYTES])
        for h, coord in enumerate(coordinates(pk, msg, sig, domain)):
            start = PREFIX_BYTES + h * N
            node = sig[start:start + N]
            require(originals.setdefault(coord, node) == node, 'conflicting stock nodes at one address')
    for coord in sorted(originals):
        if omitted(mode, coord, originals):
            left, right = children(coord)
            require(parent_hash(coord, originals[left], originals[right]) == originals[coord],
                    'parent calculation disagrees with stock signature')
        else:
            frame.extend(originals[coord])
    return bytes(frame)


def decode(frame, context, domain):
    require(len(frame) >= 3 and frame[0] in (0, 1), 'unknown or incomplete header')
    count = int.from_bytes(frame[1:3], 'big')
    require(0 < count <= MAX_PAYMENTS and count == len(context), 'request count mismatch')
    cursor = 3 + count * PREFIX_BYTES
    require(cursor <= len(frame), 'truncated prefixes')
    prefixes = [frame[3 + i * PREFIX_BYTES:3 + (i + 1) * PREFIX_BYTES] for i in range(count)]
    paths = [coordinates(pk, msg, prefix, domain) for (pk, msg), prefix in zip(context, prefixes)]
    requested = set().union(*paths)
    values = {}
    hashes = 0
    for coord in sorted(requested):
        if omitted(frame[0], coord, requested):
            left, right = children(coord)
            values[coord] = parent_hash(coord, values[left], values[right])
            hashes += 1
        else:
            require(cursor + N <= len(frame), 'truncated dictionary')
            values[coord] = frame[cursor:cursor + N]
            cursor += N
    require(cursor == len(frame), 'trailing dictionary bytes')
    return [prefix + b''.join(values[node] for node in path)
            for prefix, path in zip(prefixes, paths)], hashes


def malformed_controls(frame, context, domain):
    for bad in (frame[:-1], frame + b'\x00', b'\xff' + frame[1:]):
        try:
            decode(bad, context, domain)
        except ValueError:
            continue
        raise RuntimeError('malformed frame accepted')


def measure(label, records, domain, verifier):
    context = [(pk, msg) for pk, msg, _ in records]
    expected = [sig for _, _, sig in records]
    lengths = []
    work = []
    for mode in (0, 1):
        frame = encode(records, mode, domain)
        recovered, hashes = decode(frame, context, domain)
        require(recovered == expected, 'stock signature bytes differ')
        for (pk, msg), sig in zip(context, recovered):
            require(verifier.verify(msg, sig, pk), 'stock liboqs rejected restored signature')
        malformed_controls(frame, context, domain)
        lengths.append(len(frame))
        work.append(hashes)
    saving = lengths[0] - lengths[1]
    require(work[0] == 0 and saving == N * work[1], 'serialized byte accounting')
    if len(records) == 1:
        require(saving == 0, 'unexpected singleton saving')
    return {'request': label, 'payments': len(records), 'literal_dictionary_B': lengths[0],
            'reconstructed_parent_frame_B': lengths[1], 'incremental_saved_B': saving,
            'extra_receiver_parent_hashes': work[1]}


def main():
    started = time.monotonic()
    alg, domain = select_algorithm()
    wallets = []
    fixture_hash = hashlib.sha256()
    for wallet in range(2):
        rows = []
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            for payment in range(32):
                msg = hashlib.sha256(b'Sitoshi SLH relay parent trial v1' + bytes([wallet, payment])).digest()
                sig = signer.sign(msg)
                rows.append((pk, msg, sig))
                fixture_hash.update(pk + msg + sig)
        wallets.append(rows)
    require(wallets[0][0][0] != wallets[1][0][0], 'key separation control')
    interleaved = [row for pair in zip(*wallets) for row in pair]
    panels = [('singleton', wallets[0][:1]), ('one_key_8', wallets[0][:8]),
              ('one_key_32', wallets[0]), ('two_keys_32', interleaved[:32]),
              ('two_keys_64', interleaved)]
    with oqs.Signature(alg) as verifier:
        results = [measure(label, rows, domain, verifier) for label, rows in panels]
    # A zero result is valid data. Distinguish it from a tested reconstruction.
    exercised = any(row['extra_receiver_parent_hashes'] for row in results)
    print(json.dumps({'status': 'PASS', 'mechanism': alg, 'fixture_sha256': fixture_hash.hexdigest(),
                      'parent_reconstruction_exercised': exercised, 'rows': results,
                      'elapsed_s': round(time.monotonic() - started, 3),
                      'scope': 'Fresh keys and signatures per run. Both modes share request context. '
                               'Savings are relative to exact top-path node deduplication on these fixtures. '
                               'No mempool dictionary, consensus change or aggregate validity proof.'}))


if __name__ == '__main__':
    main()
