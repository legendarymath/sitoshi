"""Enroll a watch-only top-tree path service during an ordinary SLH-DSA payment.

Run with the council's liboqs Python environment. The test uses fresh throwaway
keys. Only public WOTS endpoints compressed into leaves may cross the enrollment
interface. The signing interface accepts exactly one response per payment and
checks it against the signing device's public root. Missing or invalid data
selects the ordinary offline signer. Network framing and flash are unmeasured.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
TOP = 6
WOTS_BYTES = 35 * N
PATH_BYTES = HEIGHT * N
XMSS_BYTES = WOTS_BYTES + PATH_BYTES
SIG_BYTES = 7856


def require(ok, message):
    if not ok:
        raise ValueError(message)


def addr(layer, tree, kind, keypair=0, first=0, second=0):
    return struct.pack('>BQBIII', layer, tree, kind, keypair, first, second)


class Hashes:
    def __init__(self, pk_seed):
        self.seeded = hashlib.sha256(pk_seed + bytes(64 - N))

    def apply(self, address, data):
        state = self.seeded.copy()
        state.update(address)
        state.update(data)
        return state.digest()[:N]

    def parent(self, layer, tree, height, index, left, right):
        return self.apply(addr(layer, tree, 2, 0, height, index), left + right)


def chain(ctx, prefix, value, start, stop):
    for step in range(start, stop):
        value = ctx.apply(prefix + step.to_bytes(4, 'big'), value)
    return value


def digits(message):
    values = [digit for octet in message for digit in (octet >> 4, octet & 15)]
    checksum = sum(15 - x for x in values)
    return values + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


def secret_chains(ctx, secret, index, stops):
    out = bytearray()
    for i, stop in enumerate(stops):
        start = ctx.apply(addr(TOP, 0, 5, index, i), secret)
        prefix = addr(TOP, 0, 0, index, i)[:-4]
        out.extend(chain(ctx, prefix, start, 0, stop))
    return bytes(out)


def public_leaf(ctx, layer, tree, index, message, wots):
    ends = bytearray()
    for i, start in enumerate(digits(message)):
        value = wots[i * N:(i + 1) * N]
        prefix = addr(layer, tree, 0, index, i)[:-4]
        ends.extend(chain(ctx, prefix, value, start, 15))
    return ctx.apply(addr(layer, tree, 1, index), ends)


def fold(ctx, layer, tree, index, leaf, path):
    require(len(path) == PATH_BYTES, 'XMSS path length')
    for h in range(1, HEIGHT + 1):
        sibling = path[(h - 1) * N:h * N]
        left, right = (sibling, leaf) if index & 1 else (leaf, sibling)
        index >>= 1
        leaf = ctx.parent(layer, tree, h, index, left, right)
    return leaf


def top_input(ctx, pk, message, signature):
    # FIPS 205 pure mode with an empty context. Decode FORS and the first six
    # XMSS layers using public information from the completed stock payment.
    require(len(pk) == 32 and len(signature) == SIG_BYTES, 'stock framing')
    r = signature[:N]
    digest = hashlib.sha256(r + pk + b'\x00\x00' + message).digest()
    expanded = hashlib.sha256(r + pk[:N] + digest + bytes(4)).digest()[:30]
    md = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    index = int.from_bytes(expanded[28:], 'big') & 511
    pos = N
    roots = bytearray()
    for i in range(14):
        node = (i << 12) + ((md >> (12 * (13 - i))) & 4095)
        value = ctx.apply(addr(0, tree, 3, index, 0, node), signature[pos:pos + N])
        pos += N
        for h in range(1, 13):
            sibling = signature[pos:pos + N]
            pos += N
            pair = sibling + value if node & 1 else value + sibling
            node >>= 1
            value = ctx.apply(addr(0, tree, 3, index, h, node), pair)
        roots.extend(value)
    value = ctx.apply(addr(0, tree, 4, index), roots)
    for layer in range(TOP):
        wots = signature[pos:pos + WOTS_BYTES]
        path = signature[pos + WOTS_BYTES:pos + XMSS_BYTES]
        leaf = public_leaf(ctx, layer, tree, index, value, wots)
        value = fold(ctx, layer, tree, index, leaf, path)
        pos += XMSS_BYTES
        index, tree = tree & 511, tree >> 9
    require(tree == 0 and pos == SIG_BYTES - XMSS_BYTES, 'top boundary')
    return index, value


def fresh_path(ctx, secret, target, emit=None):
    # A depth-first walk has one missing leaf: the one used to sign. Each
    # sibling subtree is evaluated exactly once. The optional sink sees only
    # finished public leaves, in ascending index order, skipping the target.
    siblings = [None] * HEIGHT
    calls = 0

    def visit(first, h):
        nonlocal calls
        if h == 0:
            if first == target:
                return None
            ends = secret_chains(ctx, secret, first, [15] * 35)
            leaf = ctx.apply(addr(TOP, 0, 1, first), ends)
            calls += 1
            if emit is not None:
                emit(leaf)
            return leaf
        left = visit(first, h - 1)
        right = visit(first + (1 << (h - 1)), h - 1)
        if left is None or right is None:
            siblings[h - 1] = right if left is None else left
            return None
        return ctx.parent(TOP, 0, h, first >> h, left, right)

    require(visit(0, HEIGHT) is None and calls == LEAVES - 1, 'offline walk')
    return b''.join(siblings), calls


class HostTree:
    def __init__(self, ctx, root, exported, index, verified_leaf):
        require(len(exported) == (LEAVES - 1) * N, 'export length')
        offset = index * N
        packed = exported[:offset] + verified_leaf + exported[offset:]
        layer = [packed[i:i + N] for i in range(0, len(packed), N)]
        self.layers = [layer]
        for h in range(1, HEIGHT + 1):
            layer = [ctx.parent(TOP, 0, h, i // 2, layer[i], layer[i + 1])
                     for i in range(0, len(layer), 2)]
            self.layers.append(layer)
        require(hmac.compare_digest(layer[0], root), 'enrollment root mismatch')

    def answer(self, request):
        require(len(request) == 2, 'request length')
        index = int.from_bytes(request, 'big')
        require(index < LEAVES, 'request index')
        return b''.join(self.layers[h][(index >> h) ^ 1] for h in range(HEIGHT))


def sign_top(ctx, root, secret, index, lower_root, response=None, emit=None):
    wots = secret_chains(ctx, secret, index, digits(lower_root))
    if response is not None and len(response) == PATH_BYTES:
        own_leaf = public_leaf(ctx, TOP, 0, index, lower_root, wots)
        candidate = fold(ctx, TOP, 0, index, own_leaf, response)
        if hmac.compare_digest(candidate, root):
            return wots + response, 0
    path, calls = fresh_path(ctx, secret, index, emit)
    return wots + path, calls


def timed(function, *args):
    start = time.thread_time_ns()
    result = function(*args)
    return result, time.thread_time_ns() - start


def payment(signer, public_key, ctx, number):
    message = hashlib.sha256(b'Sitoshi SLH signer benchmark v1' + number.to_bytes(4, 'big')).digest()
    sig = signer.sign(message)
    require(signer.verify(message, sig, public_key), 'stock payment rejected')
    index, lower_root = top_input(ctx, public_key, message, sig)
    expected_top = sig[-XMSS_BYTES:]
    leaf = public_leaf(ctx, TOP, 0, index, lower_root, expected_top[:WOTS_BYTES])
    require(fold(ctx, TOP, 0, index, leaf, expected_top[WOTS_BYTES:]) == public_key[N:], 'public transcript oracle')
    return message, sig, index, lower_root, leaf


def run_key(key_no, other_path):
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(sk) == 64 and sk[32:] == pk, 'FIPS key layout')
        ctx = Hashes(pk[:N])
        root, secret = pk[N:], sk[:N]
        _, initial_sig, target, lower, verified_leaf = payment(signer, pk, ctx, 0)
        exported = bytearray()
        (enrolled, calls), enroll_ns = timed(sign_top, ctx, root, secret, target, lower, None, exported.extend)
        require(enrolled == initial_sig[-XMSS_BYTES:] and calls == 511, 'first signer differs')
        host, host_ns = timed(HostTree, ctx, root, bytes(exported), target, verified_leaf)
        damaged = bytearray(exported)
        damaged[0] ^= 1
        try:
            HostTree(ctx, root, bytes(damaged), target, verified_leaf)
        except ValueError as error:
            require(str(error) == 'enrollment root mismatch', 'unexpected enrollment error')
        else:
            raise ValueError('damaged enrollment accepted')
        for i, leaf in enumerate(host.layers[0]):
            path = host.answer(i.to_bytes(2, 'big'))
            require(fold(ctx, TOP, 0, i, leaf, path) == root, 'host path oracle')
        rows = []
        for n in range(1, 5):
            message, sig, index, lower, _ = payment(signer, pk, ctx, n)
            path = host.answer(index.to_bytes(2, 'big'))
            times = {}
            for warm in ((True, False) if (n + key_no) % 2 else (False, True)):
                (top, calls), ns = timed(sign_top, ctx, root, secret, index, lower, path if warm else None)
                rebuilt = sig[:-XMSS_BYTES] + top
                require(calls == (0 if warm else 511), 'secret sibling leaf count')
                require(rebuilt == sig and signer.verify(message, rebuilt, pk), 'stock byte oracle')
                times['warm_ns' if warm else 'offline_ns'] = ns
            rows.append(dict(index=index, warm_first=bool((n + key_no) % 2), **times))
        controls = {'unavailable': None, 'short': path[:-1], 'trailing': path + bytes(1),
                    'changed': bytes([path[0] ^ 1]) + path[1:],
                    'different_index': host.answer((index ^ 2).to_bytes(2, 'big'))}
        if other_path is not None:
            controls['different_key'] = other_path
        for label, reply in controls.items():
            top, calls = sign_top(ctx, root, secret, index, lower, reply)
            rebuilt = sig[:-XMSS_BYTES] + top
            require(calls == 511 and rebuilt == sig and signer.verify(message, rebuilt, pk), label)
        result = {'pk': pk.hex(), 'enrollment_public_bytes': len(exported), 'cold_top_ns_with_export': enroll_ns,
                  'host_build_ns': host_ns, 'host_logical_leaf_bytes': len(host.layers[0]) * N,
                  'host_logical_bytes_all_levels': sum(map(len, host.layers)) * N,
                  'paths_checked': LEAVES, 'fallbacks': sorted(controls), 'pairs': rows}
        return result, path


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = []
    previous = None
    for key_no in range(2):
        panel, previous = run_key(key_no, previous)
        panels.append(panel)
    rows = [row for panel in panels for row in panel['pairs']]
    print(json.dumps({'status': 'PASS', 'scheme': ALG, 'host_arch': platform.machine(), 'cpu': cpu,
                      'liboqs': oqs.oqs_version(), 'panels': panels, 'request_bytes': 2,
                      'response_bytes': PATH_BYTES, 'stock_signature_bytes': SIG_BYTES,
                      'median_paired_top_speedup': statistics.median(r['offline_ns'] / r['warm_ns'] for r in rows),
                      'scope': 'Python top-layer signing on one server thread with public lower-layer inputs reconstructed from stock payment fixtures. Warm timing includes WOTS signing, endpoint completion and root validation. Enrollment and host building are timed separately. The host learns the requested top index after wallet authorization. Transport, device RAM, flash, leakage and end-to-end device latency remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
