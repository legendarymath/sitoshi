"""Recover a public SHA2-128s signing cache from one archived pure-mode signature.

The archive needs the exact message passed to liboqs. A transaction ID alone
is insufficient. The wallet needs its known public key and the returned pair.
Missing or invalid pairs select ordinary signing using the restored secret.
"""

import hashlib
import hmac
import json
import os
import statistics
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
MASK = (1 << HEIGHT) - 1
SIG_BYTES = 7856
SHA256 = hashlib.sha256


def address(layer, tree, kind, keypair=0, height=0, index=0):
    # FIPS 205 compressed SHA-2 address. WOTS uses the final two words
    # for chain number and hash step in place of tree height and index.
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
            + keypair.to_bytes(4, 'big') + height.to_bytes(4, 'big')
            + index.to_bytes(4, 'big'))


def node_hasher(public_seed):
    prefix = SHA256(public_seed + bytes(64 - N))

    def node(addr, payload):
        state = prefix.copy()
        state.update(addr)
        state.update(payload)
        return state.digest()[:N]

    return node


def root_pair_for_wallet(pk, pair):
    if len(pk) != 2 * N or pair is None or len(pair) != 2 * N:
        return None
    root = node_hasher(pk[:N])(address(6, 0, 2, height=HEIGHT), pair)
    return pair if hmac.compare_digest(root, pk[N:]) else None


def message_indices(pk, randomizer, message):
    # Pure mode, empty context. SHA2-128s needs only MGF1 counter zero.
    inner = SHA256(randomizer + pk + b'\x00\x00' + message).digest()
    digest = SHA256(randomizer + pk[:N] + inner + bytes(4)).digest()
    forest = int.from_bytes(digest[:21], 'big')
    indices = [(forest >> (12 * (13 - i))) & 4095 for i in range(14)]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & MASK
    return indices, tree, leaf


def climb(node, value, index, siblings, layer, tree, kind, keypair):
    # At exit the final ordered children are already available to a verifier.
    for height, sibling in enumerate(siblings, 1):
        children = sibling + value if index & 1 else value + sibling
        index >>= 1
        value = node(address(layer, tree, kind, keypair, height, index), children)
    return value, children


def wots_leaf(node, message, signature_words, layer, tree, leaf):
    digits = [d for byte in message for d in (byte >> 4, byte & 15)]
    checksum = sum(15 - digit for digit in digits)
    digits.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
    ends = bytearray()
    for chain, (digit, value) in enumerate(zip(digits, signature_words, strict=True)):
        for step in range(digit, 15):
            value = node(address(layer, tree, 0, leaf, chain, step), value)
        ends.extend(value)
    return node(address(layer, tree, 1, leaf), ends)


def archive_extract(pk, message, signature):
    if len(pk) != 2 * N or len(signature) != SIG_BYTES:
        raise ValueError('incorrect key or signature length')
    node = node_hasher(pk[:N])
    indices, tree, leaf = message_indices(pk, signature[:N], message)
    words = [signature[i:i + N] for i in range(N, len(signature), N)]
    cursor = 0
    roots = bytearray()
    for number, index in enumerate(indices):
        absolute = (number << 12) + index
        value = node(address(0, tree, 3, leaf, 0, absolute), words[cursor])
        root, _ = climb(node, value, absolute, words[cursor + 1:cursor + 13], 0, tree, 3, leaf)
        roots.extend(root)
        cursor += 13
    value = node(address(0, tree, 4, leaf), roots)
    for layer in range(7):
        value = wots_leaf(node, value, words[cursor:cursor + 35], layer, tree, leaf)
        top_position = leaf
        value, pair = climb(node, value, leaf, words[cursor + 35:cursor + 44], layer, tree, 2, 0)
        cursor += 44
        leaf, tree = tree & MASK, tree >> HEIGHT
    if cursor != len(words) or not hmac.compare_digest(value, pk[N:]):
        raise ValueError('signature does not authenticate to the supplied root')
    return pair, top_position


def change(data, offset):
    damaged = bytearray(data)
    damaged[offset] ^= 1
    return bytes(damaged)


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with oqs.Signature(ALG) as stock:
        pk = stock.generate_keypair()
        message = b'Sitoshi archive payment fixture'
        signature = stock.sign(message)
        require(stock.verify(message, signature, pk), 'stock archive signature')
        pair, first_position = archive_extract(pk, message, signature)
        require(root_pair_for_wallet(pk, pair) == pair, 'wallet authentication')
        controls = [(pk, message + b'!', signature), (change(pk, 0), message, signature),
                    (pk, message, signature[:-1])]
        for offset in (0, 16, 2928, SIG_BYTES - 17, SIG_BYTES - 1):
            controls.append((pk, message, change(signature, offset)))
        for bad_pk, bad_msg, bad_sig in controls:
            try:
                archive_extract(bad_pk, bad_msg, bad_sig)
            except ValueError:
                continue
            raise RuntimeError('archive accepted an invalid fixture')
        bad_pairs = [None, b'', pair[:-1], pair + b'\x00', pair[N:] + pair[:N]]
        bad_pairs.extend(change(pair, i) for i in range(len(pair)))
        for damaged in bad_pairs:
            require(root_pair_for_wallet(pk, damaged) is None, 'wallet cache fallback')
        require(root_pair_for_wallet(change(pk, N), pair) is None, 'wrong wallet root')

        # Fix the one-payment result before creating any comparison signatures.
        positions = [first_position]
        for i in range(4):
            fresh_message = b'Sitoshi fresh payment ' + bytes([i])
            fresh_sig = stock.sign(fresh_message)
            require(stock.verify(fresh_message, fresh_sig, pk), 'fresh stock signature')
            fresh_pair, position = archive_extract(pk, fresh_message, fresh_sig)
            require(fresh_pair == pair, 'ordered roots differ across payments')
            sibling = pair[:N] if position >= 256 else pair[N:]
            require(sibling == fresh_sig[-N:], 'stock signature tail differs')
            positions.append(position)

        timings = {name: [] for name in ('stock_verify', 'archive_verify_and_extract', 'wallet_auth')}
        for i in range(8):
            names = ('stock_verify', 'archive_verify_and_extract')
            for name in (names if i % 2 == 0 else names[::-1]):
                start = time.thread_time_ns()
                if name == 'stock_verify':
                    result = stock.verify(message, signature, pk)
                else:
                    result = archive_extract(pk, message, signature)[0] == pair
                elapsed = time.thread_time_ns() - start
                require(result, name)
                timings[name].append(elapsed)
            start = time.thread_time_ns()
            for _ in range(256):
                result = root_pair_for_wallet(pk, pair)
            elapsed = time.thread_time_ns() - start
            require(result == pair, 'timed wallet authentication')
            timings['wallet_auth'].append(elapsed / 256)
    print(json.dumps({'status': 'verified', 'algorithm': ALG, 'cpu': cpu,
                      'archive_payments_needed': 1, 'archive_signature_B': len(signature),
                      'wallet_cache_B': len(pair), 'fresh_stock_controls': 4,
                      'observed_top_positions': positions, 'invalid_archive_controls': len(controls),
                      'wallet_fallback_controls': len(bad_pairs) + 1,
                      'median_thread_cpu_ns': {k: statistics.median(v) for k, v in timings.items()},
                      'thread_cpu_ns_samples': timings,
                      'scope': 'Pure mode with empty context and known signed fixture messages. Archive timing includes independent Python verification. Wallet timing covers pair authentication on the host. Bitcoin sighash retrieval, network latency, signing and physical-device measurements are outside these timers.'}))


if __name__ == '__main__':
    main()
