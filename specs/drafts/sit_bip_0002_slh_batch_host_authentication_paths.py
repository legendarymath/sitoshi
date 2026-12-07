"""SIT-BIP-0002 wallet draft: batch top-tree authentication paths.

Applies to pure SLH-DSA-SHA2-128s with an empty context. A paired session
identifies one enrolled public key and allows one outstanding request. The
signer approves the payments, retains each signature randomizer R, and derives
each top index locally. It also obtains each selected WOTS+ public leaf from
its own key. Repeated indices share a leaf and retain separate payment jobs.

Request payload: byte 0xb1, one unsigned count k (1..32), then k strictly
increasing little-endian uint16 leaf indices (0..511). Reply payload: raw
16-byte nodes. Start at height zero with the requested positions. At each
height visit the occupied parents in increasing order. For a parent with
one present child consume its missing sibling from the reply. For a parent
with both children present consume no bytes. Hash left then right using the
SLH tree address for that parent. Repeat through height nine. The request
alone fixes the reply length. Enforce that length before buffering the reply.

The signer releases paths only after the computed root matches its enrolled
public root. On malformed data, timeout or a root mismatch it discards the
whole reply and derives paths locally from the seed. The host receives the
selected indices. The optimization applies when multiple payments under the
same enrolled key are available together. A wallet may sign singly at once.

The replay obtains R from stock signatures, rederives the selected leaves
from the signing seed, and checks the resulting complete signature bytes.
It measures wallet protocol payloads. Pairing, link framing, device RAM,
full signing time and block verification are outside the measurement.
"""
import hashlib
import hmac
import json
import os
import struct
from functools import lru_cache

import oqs


HEIGHT = 9
LEAVES = 1 << HEIGHT
NODE = 16
MAX_BATCH = 32
TAG = 0xb1


def require(value, message):
    if not value:
        raise RuntimeError(message)


def algorithm():
    names = oqs.get_enabled_sig_mechanisms()
    for candidate in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'):
        if candidate in names:
            return candidate
    raise RuntimeError('Pure FIPS 205 SHA2-128s is required for stock replay')


def request(indices):
    return bytes((TAG, len(indices))) + b''.join(i.to_bytes(2, 'little') for i in indices)


def parse_request(raw):
    if len(raw) < 2 or raw[0] != TAG:
        raise ValueError('request tag')
    count = raw[1]
    if not 1 <= count <= MAX_BATCH or len(raw) != 2 + 2 * count:
        raise ValueError('request length')
    indices = list(struct.unpack('<' + 'H' * count, raw[2:]))
    if indices != sorted(set(indices)) or indices[-1] >= LEAVES:
        raise ValueError('request indices')
    return indices


def plan(indices):
    active = set(indices)
    missing = []
    for height in range(HEIGHT):
        parents = sorted({i >> 1 for i in active})
        for parent in parents:
            for child in (2 * parent, 2 * parent + 1):
                if child not in active:
                    missing.append((height, child))
        active = set(parents)
    return missing


class TopTree:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - NODE))

    def digest(self, kind, keypair, word1, word2, payload):
        # Compressed SHA2 address: layer 6, tree 0, then type and three words.
        addr = bytes((6,)) + bytes(8) + bytes((kind,)) + struct.pack('>III', keypair, word1, word2)
        state = self.prefix.copy()
        state.update(addr)
        state.update(payload)
        return state.digest()[:NODE]

    def leaf(self, secret_seed, index):
        ends = bytearray()
        for chain in range(35):
            node = self.digest(5, index, chain, 0, secret_seed)
            for step in range(15):
                node = self.digest(0, index, chain, step, node)
            ends.extend(node)
        return self.digest(1, index, 0, 0, ends)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)

    def enroll(self, secret_seed):
        levels = [[self.leaf(secret_seed, i) for i in range(LEAVES)]]
        for height in range(1, HEIGHT + 1):
            prev = levels[-1]
            levels.append([self.parent(height, j // 2, prev[j], prev[j + 1]) for j in range(0, len(prev), 2)])
        return levels


def top_index(pk, randomizer, payment):
    msg = b'\x00\x00' + payment
    inner = hashlib.sha256(randomizer + pk + msg).digest()
    block = hashlib.sha256(randomizer + pk[:NODE] + inner + bytes(4)).digest()
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def ordinary_path(levels, index):
    return b''.join(levels[h][(index >> h) ^ 1] for h in range(HEIGHT))


def serve(raw, levels):
    return b''.join(levels[h][i] for h, i in plan(parse_request(raw)))


def restore(raw, reply, trusted_leaves, tree, enrolled_root):
    indices = parse_request(raw)
    if set(indices) != set(trusted_leaves):
        raise ValueError('request does not match signer jobs')
    slots = plan(indices)
    if len(reply) != NODE * len(slots):
        raise ValueError('reply length')
    nodes = {(0, i): trusted_leaves[i] for i in indices}
    for j, slot in enumerate(slots):
        nodes[slot] = reply[NODE * j:NODE * (j + 1)]
    active = set(indices)
    for h in range(HEIGHT):
        active = {i >> 1 for i in active}
        for p in active:
            nodes[h + 1, p] = tree.parent(h + 1, p, nodes[h, 2 * p], nodes[h, 2 * p + 1])
    if not hmac.compare_digest(nodes[HEIGHT, 0], enrolled_root):
        raise ValueError('enrolled root mismatch')
    return {i: b''.join(nodes[h, (i >> h) ^ 1] for h in range(HEIGHT)) for i in indices}


@lru_cache(None)
def max_nodes(height, selected):
    # An empty child of a visited parent contributes exactly one supplied hash.
    if selected == 0:
        return 1
    if height == 0:
        require(selected == 1, 'invalid DP leaf occupancy')
        return 0
    half = 1 << (height - 1)
    splits = range(max(0, selected - half), min(half, selected) + 1)
    return max(max_nodes(height - 1, left) + max_nodes(height - 1, selected - left) for left in splits)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('accepted invalid wallet record')


def geometry():
    rows = []
    for k in range(1, MAX_BATCH + 1):
        # Bit reversal spreads the first k leaves over both children as early
        # as possible from the root. Check attainability against the split DP.
        spread = sorted(int(format(i, '09b')[::-1], 2) for i in range(k))
        observed = len(plan(spread))
        require(observed == max_nodes(HEIGHT, k), 'worst-case witness differs from DP')
        rows.append({'distinct': k, 'max_reply_B': NODE * observed, 'ordinary_reply_B': NODE * HEIGHT * k})
    require(rows[15]['max_reply_B'] == 1280, '16-leaf bound')
    return rows


def wallet_panel(name, wallet_number):
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'stock key layout')
        tree = TopTree(pk[:NODE])
        host_levels = tree.enroll(sk[:NODE])
        require(host_levels[-1] == [pk[NODE:]], 'enrollment differs from stock public root')
        jobs = []
        leaves = {}
        for j in range(MAX_BATCH):
            payment = hashlib.sha256(b'Sitoshi SLH batch payment' + bytes((wallet_number, j)) + os.urandom(32)).digest()
            signature = signer.sign(payment)
            require(len(signature) == 7856 and signer.verify(payment, signature, pk), 'stock positive control')
            index = top_index(pk, signature[:NODE], payment)
            require(signature[-144:] == ordinary_path(host_levels, index), 'stock path or index mismatch')
            if index not in leaves:
                leaves[index] = tree.leaf(sk[:NODE], index)
            jobs.append((payment, signature, index))

        rows = []
        for count in (1, 2, 4, 8, 16, 32):
            group = jobs[:count]
            indices = sorted({job[2] for job in group})
            trusted = {i: leaves[i] for i in indices}
            raw = request(indices)
            reply = serve(raw, host_levels)
            paths = restore(raw, reply, trusted, tree, pk[NODE:])
            ordinary = b''.join(ordinary_path(host_levels, i) for i in indices)
            require(b''.join(paths[i] for i in indices) == ordinary, 'ordinary batch control')
            require(len(reply) <= NODE * max_nodes(HEIGHT, len(indices)), 'reply exceeds DP bound')
            for payment, original, i in group:
                rebuilt = original[:-144] + paths[i]
                require(rebuilt == original and signer.verify(payment, rebuilt, pk), 'stock replay mismatch')
            rows.append({'payments': count, 'distinct': len(indices), 'shared_request_B': len(raw), 'reply_B': len(reply), 'ordinary_deduplicated_reply_B': len(ordinary), 'payload_saved_B': len(ordinary) - len(reply)})

        # The two baselines above already deduplicate repeated positions. Also
        # exercise a repeated job even when the random panel has no collisions.
        i = jobs[0][2]
        repeated = [i, i]
        raw_one = request(sorted(set(repeated)))
        path_one = restore(raw_one, serve(raw_one, host_levels), {i: leaves[i]}, tree, pk[NODE:])
        require([path_one[j] for j in repeated] == [jobs[0][1][-144:]] * 2, 'repeat dispatch')
        reject(parse_request, request([i, i]))
        reject(parse_request, request([1, 0]))
        reject(parse_request, request([512]))
        reject(parse_request, request([]))
        reject(parse_request, request(list(range(33))))
        reject(parse_request, bytes((0,)) + raw[1:])
        reject(parse_request, raw + b'\x00')
        for bad in (b'', reply[:-1], reply + b'\x00'):
            reject(restore, raw, bad, trusted, tree, pk[NODE:])
        for offset in range(0, len(reply), NODE):
            bad = bytearray(reply)
            bad[offset] ^= 1
            reject(restore, raw, bytes(bad), trusted, tree, pk[NODE:])
        reject(restore, raw, reply, {}, tree, pk[NODE:])
        wrong_root = bytes((pk[NODE] ^ 1,)) + pk[NODE + 1:]
        reject(restore, raw, reply, trusted, tree, wrong_root)
        # Exercise the seed fallback independently of any retained host node.
        try:
            restore(raw, reply[:-1], trusted, tree, pk[NODE:])
        except ValueError:
            local = TopTree(pk[:NODE]).enroll(sk[:NODE])
            require(local[-1] == [pk[NODE:]], 'fallback public root')
            for payment, signature, i in jobs:
                rebuilt = signature[:-144] + ordinary_path(local, i)
                require(rebuilt == signature and signer.verify(payment, rebuilt, pk), 'fallback replay')
        else:
            raise RuntimeError('missing fallback')
        payment, signature, _ = jobs[0]
        require(not signer.verify(bytes((payment[0] ^ 1,)) + payment[1:], signature, pk), 'changed payment')
        return {'wallet': wallet_number, 'rows': rows, 'edited_reply_nodes_rejected': len(reply) // NODE, 'seed_fallback_payments': len(jobs)}


def main():
    bounds = geometry()
    name = algorithm()
    panels = [wallet_panel(name, wallet) for wallet in range(2)]
    print(json.dumps({'status': 'passed', 'algorithm': name, 'bounds': bounds, 'wallets': panels, 'scope': 'Wallet payload bytes and exact stock signature suffix reconstruction. The stock signer supplies R for replay. No device or consensus timing.'}, sort_keys=True))


if __name__ == '__main__':
    main()
