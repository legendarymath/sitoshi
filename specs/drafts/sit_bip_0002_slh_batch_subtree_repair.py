"""SIT-BIP-0002 wallet appendix draft. Independently repairable SLH-DSA batches.

Scope: local wallet transport for pure SLH-DSA-SHA2-128s, empty context. Each
payment has its own approved digest and ordinary signature. A paired session
selects one enrolled public key. Tree coordinates below refer to its layer-6
XMSS tree. A coordinate is (height, absolute node index), leaves at height 0.

Local record for this profile: byte 0x01 followed by ten 16-byte roots in
increasing first-leaf order. Cover [0,128) with four aligned 32-leaf subtrees
and [128,512) with six aligned 64-leaf subtrees. At load, hash this cover to
the root of the independently enrolled public key. An invalid record disables
this optimization and the wallet can use its ordinary seed signing path.

Request: 0x01 || uint8(k) || k * uint16be(index), 1 <= k <= 32. Indices are
strictly increasing, below 512, derived by the signer for approved messages.
Repeated indices appear once. Reply: concatenated 16-byte hashes. Visit each
occupied local subtree in record order. Within it, visit heights bottom up.
For each height emit the absent siblings of active nodes by ascending sibling
index, then replace active nodes with their parents. Stop at the local root.
The request fixes every offset. The transport supplies an end-of-frame and a
wallet-owned deadline. An oversized frame, incomplete frame or timeout drops
the entire reply. Read at most the expected length plus one byte before abort.

The signer supplies its own target leaves. For each occupied subtree, fold its
reply slice and target leaves to its authenticated local root. Keep a matching
slice. On mismatch discard that entire slice, build its missing sibling trees
once from the seed, and check the local root again. On whole-frame loss apply
that recovery once per occupied subtree. A local reconstruction mismatch stops
the operation. No retry is required. Obtain upper siblings from the checked
record. Release signatures only after the required checks for their payments.
The leaf budget counts extra sibling WOTS+ leaves, excluding the wallet's
own target leaves. The bound assumes an intact authenticated enrollment record.

The replay uses stock signature prefixes to isolate top-path delivery and
repair. It measures bytes and leaf evaluations. Physical transport deadlines,
full signing latency and verifier pricing require separate measurements.
"""
import hashlib
import json
from collections import Counter

import oqs


CUT = tuple([(5, i) for i in range(4)] + [(6, i) for i in range(2, 8)])
TOP = (9, 0)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def u32(n):
    return n.to_bytes(4, 'big')


class TopTree:
    def __init__(self, pk, sk_seed):
        self.pk = pk
        self.seed = sk_seed
        self.prefix = hashlib.sha256(pk[:16] + bytes(48))

    def digest(self, kind, keypair, field1, field2, data):
        state = self.prefix.copy()
        address = b'\x06' + bytes(8) + bytes([kind]) + u32(keypair) + u32(field1) + u32(field2)
        state.update(address + data)
        return state.digest()[:16]

    def leaf(self, i):
        ends = bytearray()
        for chain in range(35):
            value = self.digest(5, i, chain, 0, self.seed)
            for step in range(15):
                value = self.digest(0, i, chain, step, value)
            ends.extend(value)
        return self.digest(1, i, 0, 0, ends)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)

    def fill(self, nodes, pos, build_leaf):
        if pos not in nodes:
            h, i = pos
            if h == 0:
                nodes[pos] = build_leaf(i)
            else:
                left = self.fill(nodes, (h - 1, 2 * i), build_leaf)
                right = self.fill(nodes, (h - 1, 2 * i + 1), build_leaf)
                nodes[pos] = self.parent(h, i, left, right)
        return nodes[pos]


def missing_leaf(i):
    raise ValueError(f'missing authenticated node above leaf {i}')


def load_record(tree, raw):
    check(len(raw) == 161 and raw[0] == 1, 'record framing')
    nodes = {pos: raw[1 + 16*j:17 + 16*j] for j, pos in enumerate(CUT)}
    check(tree.fill(nodes, TOP, missing_leaf) == tree.pk[16:], 'enrollment root')
    return nodes


def request(indices):
    ids = sorted(set(indices))
    check(1 <= len(ids) <= 32 and 0 <= ids[0] <= ids[-1] < 512, 'request range')
    return bytes([1, len(ids)]) + b''.join(i.to_bytes(2, 'big') for i in ids)


def parse(raw):
    check(len(raw) >= 2 and raw[0] == 1 and 1 <= raw[1] <= 32, 'request header')
    check(len(raw) == 2 + 2*raw[1], 'request length')
    ids = [int.from_bytes(raw[p:p+2], 'big') for p in range(2, len(raw), 2)]
    check(ids == sorted(set(ids)) and ids[-1] < 512, 'request coordinates')
    return ids


def frontier(ids, height):
    active = set(ids)
    out = []
    for h in range(height):
        out.extend((h, i) for i in sorted({i ^ 1 for i in active} - active))
        active = {i >> 1 for i in active}
    return out


def layout(raw):
    ids = parse(raw)
    groups = []
    for pos in CUT:
        h, j = pos
        local = [i for i in ids if i >> h == j]
        if local:
            groups.append((pos, local, frontier(local, h)))
    return groups


def recover(tree, trusted, raw, frame, targets):
    groups = layout(raw)
    check(set(targets) == set(parse(raw)), 'target leaves must come from this signer request')
    expected = 16 * sum(len(coords) for _, _, coords in groups)
    framed = frame is not None and len(frame) == expected
    result = dict(trusted)
    offset = 0
    builds = Counter()
    repaired = []
    for pos, local, coords in groups:
        base = {(0, i): targets[i] for i in local}
        part = dict(base)
        if framed:
            for coord in coords:
                part[coord] = frame[offset:offset + 16]
                offset += 16
        if not framed or tree.fill(part, pos, missing_leaf) != trusted[pos]:
            repaired.append(pos)
            part = dict(base)
            def from_seed(i):
                builds[i] += 1
                return tree.leaf(i)
            tree.fill(part, pos, from_seed)
            check(part[pos] == trusted[pos], 'seed reconstruction differs from enrollment')
        result.update(part)
    check(all(n == 1 for n in builds.values()) and not (builds.keys() & targets.keys()), 'duplicate or target leaf evaluated')
    paths = {}
    for i in targets:
        paths[i] = b''.join(result[h, (i >> h) ^ 1] for h in range(9))
    return paths, repaired, len(builds)


def payment_index(pk, message, signature):
    r = signature[:16]
    inner = hashlib.sha256(r + pk + b'\x00\x00' + message).digest()
    block = hashlib.sha256(r + pk[:16] + inner + bytes(4)).digest()
    tree_id = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree_id >> 45


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('invalid input accepted')


def replay(alg, wallet):
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        secret = signer.export_secret_key()
        check(len(pk) == 32 and len(secret) == 64 and secret[32:] == pk, 'stock key format')
        tree = TopTree(pk, secret[:16])
        host = {}
        check(tree.fill(host, TOP, tree.leaf) == pk[16:], 'stock top tree mismatch')
        record = b'\x01' + b''.join(host[pos] for pos in CUT)
        trusted = load_record(tree, record)
        must_reject(load_record, tree, record[:-1] + bytes([record[-1] ^ 1]))
        payments = []
        seen = set()
        for seq in range(128):
            msg = hashlib.sha256(b'Sitoshi/SLH/batch-subtree-repair/' + u32(wallet) + u32(seq)).digest()
            sig = signer.sign(msg)
            check(len(sig) == 7856 and signer.verify(msg, sig, pk), 'stock signature')
            i = payment_index(pk, msg, sig)
            stock_path = b''.join(host[h, (i >> h) ^ 1] for h in range(9))
            check(sig[-144:] == stock_path, 'message-derived position differs from stock path')
            payments.append((i, msg, sig))
            seen.add(i)
            if len(seen) == 16:
                break
        check(len(seen) == 16, 'fixture did not reach sixteen positions')
        raw = request(i for i, _, _ in payments)
        groups = layout(raw)
        frame = b''.join(host[c] for _, _, coords in groups for c in coords)
        targets = {i: tree.leaf(i) for i in seen}
        def trial(data, bad):
            paths, repaired, count = recover(tree, trusted, raw, data, targets)
            check(repaired == bad, 'wrong repair groups')
            budget = sum((1 << pos[0]) - len(ids) for pos, ids, _ in groups if pos in bad)
            check(count == budget, 'measured leaf work differs from group cover')
            for i, msg, sig in payments:
                rebuilt = sig[:-144] + paths[i]
                check(rebuilt == sig and signer.verify(msg, rebuilt, pk), 'reconstructed payment')
            return count
        check(trial(frame, []) == 0, 'valid reply used seed fallback')
        edits = []
        offset = 0
        for pos, _, coords in groups:
            if coords:
                edited = bytearray(frame)
                edited[offset] ^= 1
                count = trial(bytes(edited), [pos])
                check(count <= 63, 'single damaged group bound')
                edits.append(count)
            offset += 16 * len(coords)
        all_groups = [pos for pos, _, _ in groups]
        loss = [trial(data, all_groups) for data in (None, frame[:-1], frame + b'\x00')]
        check(len(set(loss)) == 1 and loss[0] <= 512 - len(seen), 'whole-frame fallback bound')
        ordinary = 16 * len(frontier(seen, 9))
        check(len(frame) <= ordinary, 'local proof exceeds whole-tree frontier')
        return {'wallet': wallet, 'stock_payments': len(payments), 'distinct_positions': len(seen), 'request_B': len(raw), 'reply_B': len(frame), 'same_positions_T2600_frontier_B': ordinary, 'single_group_repair_leaf_counts': edits, 'whole_reply_loss_leaves': loss[0]}


def main():
    for raw in (b'', bytes.fromhex('010200010001'), bytes.fromhex('01010200'), bytes.fromhex('0101000000')):
        must_reject(parse, raw)
    for pos in CUT:
        h, g = pos
        for i in range(g << h, (g + 1) << h):
            coords = frontier([i], h)
            check(sum(1 << level for level, _ in coords) == (1 << h) - 1 <= 63, 'single-target cover')
    names = oqs.get_enabled_sig_mechanisms()
    normalize = lambda name: ''.join(c for c in name.lower() if c.isalnum())
    alg = next((name for name in names if normalize(name) in ('slhdsapuresha2128s', 'slhdsasha2128s')), None)
    check(alg is not None, 'stock pure SLH-DSA-SHA2-128s unavailable')
    rows = [replay(alg, wallet) for wallet in range(2)]
    print(json.dumps({'status': 'passed', 'algorithm': alg, 'record_B': 161, 'wallets': rows, 'scope': 'Stock signature suffix reconstruction and counted extra sibling leaves. No physical-wallet or consensus timing.'}, sort_keys=True))


if __name__ == '__main__':
    main()
