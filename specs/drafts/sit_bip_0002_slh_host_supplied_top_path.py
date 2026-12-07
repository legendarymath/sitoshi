"""Optional wallet transport for SLH-DSA-SHA2-128s under SIT-BIP-0002.

Enrollment exports exactly 512 consecutive 16-byte top-layer WOTS+ public
leaves in increasing keypair-address order. Seed material stays on the signer.
The host can rebuild its internal Merkle nodes at startup. The signer needs
its ordinary enrolled key and no persistent cache. Loss of the host table
returns the wallet to ordinary signing from that key.

A paired local session selects one enrolled key and permits one outstanding
request. After payment authorization, the signer fixes its message, randomizer
and target leaf for this signing operation. The request is 0x01 followed by
the uint16 big-endian top leaf index in [0,511]. The reply is exactly nine
16-byte sibling hashes in leaf-to-root order. Directions come exclusively
from the signer's index. The host learns the selected index before publication.
Transport framing, pairing and device I/O are outside the payload counts.

The signer computes the target WOTS+ signature and continues its chains to
obtain the target leaf. It folds the reply to the root of the locally enrolled
key before returning the top-layer signature. On timeout, bad length or root
mismatch, it computes the ordinary path once with the same signing state.
A second root mismatch fails the operation. Readers must bound the response
to one fixed-size frame and apply a finite transport timeout. There is no host
retry loop. This profile introduces no transaction fields or verifier rules.

The replay uses stock liboqs for the lower signature and an independent Python
top-layer signer. Timers cover the explicit top-layer operations. Signature
release, USB latency, flash wear and physical-wallet RAM are unmeasured.
"""

import hashlib
import hmac
import json
import statistics
import struct
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
COUNT = 1 << HEIGHT
WOTS_LEN = 35
WOTS_BYTES = WOTS_LEN * N
PATH_BYTES = HEIGHT * N
LAYER_BYTES = WOTS_BYTES + PATH_BYTES
TOP = 6


def require(ok, message):
    if not ok:
        raise ValueError(message)


def timed(fn, *args):
    start = time.thread_time_ns()
    value = fn(*args)
    return value, time.thread_time_ns() - start


class Hashes:
    def __init__(self, public_seed):
        self.base = hashlib.sha256(public_seed + bytes(64 - N))

    def node(self, layer, tree, kind, keypair, a, b, data):
        address = struct.pack('>BQBIII', layer, tree, kind, keypair, a, b)
        state = self.base.copy()
        state.update(address + data)
        return state.digest()[:N]

    def parent(self, layer, tree, height, index, left, right):
        return self.node(layer, tree, 2, 0, height, index, left + right)


def wots(hashes, seed, layer, tree, index, message=None):
    digits = []
    if message is not None:
        require(len(message) == N, 'WOTS input length')
        for value in message:
            digits.extend((value >> 4, value & 15))
        checksum = sum(15 - digit for digit in digits)
        digits.extend((checksum >> 8, (checksum >> 4) & 15, checksum & 15))
    signature = bytearray()
    ends = bytearray()
    for chain in range(WOTS_LEN):
        value = hashes.node(layer, tree, 5, index, chain, 0, seed)
        stop = digits[chain] if digits else -1
        for step in range(15):
            if step == stop:
                signature.extend(value)
            value = hashes.node(layer, tree, 0, index, chain, step, value)
        if stop == 15:
            signature.extend(value)
        ends.extend(value)
    leaf = hashes.node(layer, tree, 1, index, 0, 0, ends)
    return bytes(signature), leaf


def enroll(hashes, seed):
    return b''.join(wots(hashes, seed, TOP, 0, i)[1] for i in range(COUNT))


def host_open(hashes, record):
    require(len(record) == COUNT * N, 'host enrollment length')
    levels = [[record[i:i + N] for i in range(0, len(record), N)]]
    for height in range(1, HEIGHT + 1):
        row = levels[-1]
        levels.append([hashes.parent(TOP, 0, height, i // 2, row[i], row[i + 1])
                       for i in range(0, len(row), 2)])
    return levels


def request(index):
    require(0 <= index < COUNT, 'local leaf range')
    return struct.pack('>BH', 1, index)


def host_reply(levels, wire):
    require(len(wire) == 3, 'request length')
    version, index = struct.unpack('>BH', wire)
    require(version == 1 and index < COUNT, 'request fields')
    return b''.join(levels[height][(index >> height) ^ 1] for height in range(HEIGHT))


def fold(hashes, layer, tree, index, leaf, path):
    require(len(path) == PATH_BYTES, 'path length')
    for height in range(1, HEIGHT + 1):
        sibling = path[(height - 1) * N:height * N]
        left, right = (sibling, leaf) if index & 1 else (leaf, sibling)
        index >>= 1
        leaf = hashes.parent(layer, tree, height, index, left, right)
    return leaf


def cold_path(hashes, seed, index):
    def subtree(height, pos):
        if height == 0:
            return wots(hashes, seed, TOP, 0, pos)[1]
        left = subtree(height - 1, pos * 2)
        right = subtree(height - 1, pos * 2 + 1)
        return hashes.parent(TOP, 0, height, pos, left, right)
    return b''.join(subtree(height, (index >> height) ^ 1) for height in range(HEIGHT))


def authentic(hashes, public_root, index, leaf, path):
    return (isinstance(path, bytes) and len(path) == PATH_BYTES and
            hmac.compare_digest(fold(hashes, TOP, 0, index, leaf, path), public_root))


def sign_top(hashes, seed, public_root, index, lower_root, path):
    signature, leaf = wots(hashes, seed, TOP, 0, index, lower_root)
    used_host = authentic(hashes, public_root, index, leaf, path)
    if not used_host:
        path = cold_path(hashes, seed, index)
        require(authentic(hashes, public_root, index, leaf, path), 'seed or enrollment mismatch')
    return signature + path, used_host


def stock_boundary(hashes, seed, pk, msg, sig):
    # FIPS 205 pure signing with empty context. H_msg uses the first MGF1 block.
    rand = sig[:N]
    inner = hashlib.sha256(rand + pk + b'\x00\x00' + msg).digest()
    digest = hashlib.sha256(rand + pk[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    top_index = tree >> 45
    child_index = (tree >> 36) & (COUNT - 1)
    # Independently reconstruct layer five's signed root using the local seed
    # for its WOTS public leaf and the stock layer-five authentication path.
    child_leaf = wots(hashes, seed, TOP - 1, top_index, child_index)[1]
    child_path = sig[-LAYER_BYTES - PATH_BYTES:-LAYER_BYTES]
    lower_root = fold(hashes, TOP - 1, top_index, child_index, child_leaf, child_path)
    return top_index, lower_root


def main():
    fixtures = []
    enrollment_rows = []
    for key in range(2):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
            require(len(sk) == 64 and sk[32:] == pk, 'stock key layout')
            hashes = Hashes(pk[:N])
            record, enroll_ns = timed(enroll, hashes, sk[:N])
            levels, open_ns = timed(host_open, hashes, record)
            require(levels[-1] == [pk[N:]], 'table root differs from stock enrolled root')
            for i, leaf in enumerate(levels[0]):
                require(authentic(hashes, pk[N:], i, leaf, host_reply(levels, request(i))), 'path coverage')
            payments = []
            for sample in range(4):
                msg = hashlib.sha256(b'Sitoshi SLH top-path fixture' + bytes((key, sample))).digest()
                sig = signer.sign(msg)
                require(len(sig) == 7856 and signer.verify(msg, sig, pk), 'stock control')
                payments.append((msg, sig))
            fixtures.append((pk, sk[:N], hashes, levels, payments))
            enrollment_rows.append({'key': key, 'standalone_leaf_export_ns': enroll_ns,
                                    'host_tree_build_ns': open_ns, 'host_record_B': len(record),
                                    'host_tree_hash_payload_B': N * sum(map(len, levels))})

    rows = []
    controls = []
    with oqs.Signature(ALG) as verifier:
        for key, (pk, seed, hashes, levels, payments) in enumerate(fixtures):
            for sample, (msg, stock) in enumerate(payments):
                index, lower_root = stock_boundary(hashes, seed, pk, msg, stock)
                wire = request(index)
                answer, serve_ns = timed(host_reply, levels, wire)
                modes = ('seed', 'host') if (key + sample) % 2 == 0 else ('host', 'seed')
                row = {'key': key, 'sample': sample, 'index': index, 'order': modes,
                       'host_serve_ns': serve_ns, 'request_B': len(wire), 'reply_B': len(answer)}
                for mode in modes:
                    path = answer if mode == 'host' else None
                    (upper, used), elapsed = timed(sign_top, hashes, seed, pk[N:], index, lower_root, path)
                    rebuilt = stock[:-LAYER_BYTES] + upper
                    require(used == (mode == 'host') and rebuilt == stock, 'top-layer replay')
                    require(verifier.verify(msg, rebuilt, pk), 'stock verification')
                    require(not verifier.verify(msg + b'!', rebuilt, pk), 'payment binding')
                    row[mode + '_signer_ns'] = elapsed
                rows.append(row)
                if sample == 0:
                    foreign = host_reply(fixtures[1 - key][3], wire)
                    cases = {'wrong_key': foreign, 'wrong_index': host_reply(levels, request(index ^ 1)),
                             'short': answer[:-1], 'long': answer + b'\x00', 'timeout': None}
                    for height in range(HEIGHT):
                        edit = bytearray(answer)
                        edit[height * N] ^= 1
                        cases['edited_height_' + str(height)] = bytes(edit)
                    for name, bad in cases.items():
                        upper, used = sign_top(hashes, seed, pk[N:], index, lower_root, bad)
                        require(not used and upper == stock[-LAYER_BYTES:], 'fallback ' + name)
                        controls.append([key, name])
            for bad_request in (b'', b'\x01\x00', b'\x01\x00\x00\x00', b'\x02\x00\x00', b'\x01\x02\x00'):
                try:
                    host_reply(levels, bad_request)
                except ValueError:
                    continue
                raise AssertionError('malformed request accepted')
    saved = [r['seed_signer_ns'] - r['host_signer_ns'] - r['host_serve_ns'] for r in rows]
    print(json.dumps({'status': 'passed', 'algorithm': ALG, 'enrollment': enrollment_rows,
                      'paired_payments': rows, 'fallbacks': controls,
                      'median_paired_top_cpu_ns_saved_including_host_lookup': statistics.median(saved),
                      'scope': 'Python top-layer signing and warm host lookup on synthetic payment digests. Enrollment is a separate traversal. Link time, whole-device RAM and full signing latency excluded.'}))


if __name__ == '__main__':
    main()
