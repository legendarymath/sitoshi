"""Wire benchmark for the Booleanity component of SR-1. Public test fixtures only."""
import hashlib
import hmac
import json
import math
import platform
import statistics
import time


P = 2**251 + 17 * 2**192 + 1
GEN = 3
MASK = 2**64 - 1
QUERIES = 32
RATE = 8
FINAL = 32
DOMAIN = b'Sitoshi/SR1/BooleanFRI/experiment1/'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def enc(x):
    return x.to_bytes(32, 'little')


def field_root(n):
    w = pow(GEN, (P - 1) // n, P)
    require(n >= 2 and n & (n - 1) == 0 and pow(w, n // 2, P) == P - 1, 'root order')
    return w


def cube_root(x):
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if m**3 <= x:
            lo = m
        else:
            hi = m
    return lo


def hmac_trace(seed):
    primes = [p for p in range(2, 412) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    constants = [cube_root(p << 192) & MASK for p in primes]
    coords = bytearray()

    def put(x, bits):
        require(0 <= x < 1 << bits, 'word width')
        coords.extend((x >> i) & 1 for i in range(bits))

    def rot(x, n):
        return ((x >> n) | (x << (64 - n))) & MASK

    def compress(state, block, mode):
        w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
        for t in range(16, 80):
            x, y = w[t - 15], w[t - 2]
            total = w[t - 16] + (rot(x, 1) ^ rot(x, 8) ^ (x >> 7)) + w[t - 7] + (rot(y, 19) ^ rot(y, 61) ^ (y >> 6))
            w.append(total & MASK)
            if mode:
                put(w[-1], 64)
                put(total >> 64, 2)
        a, b, c, d, e, f, g, h = state
        for t, k in enumerate(constants):
            t1 = h + (rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)) + ((e & f) ^ (~e & g)) + k + w[t]
            sa = t1 + (rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))
            se = t1 + d
            a, b, c, d, e, f, g, h = sa & MASK, a, b, c, se & MASK, e, f, g
            if mode:
                if mode == 'inner' or t < 76:
                    put(a, 64)
                    put(e, 64)
                put(sa >> 64, 3)
                put(se >> 64, 3)
        sums = [x + y for x, y in zip(state, (a, b, c, d, e, f, g, h))]
        if mode == 'inner':
            for x in sums:
                put(x & MASK, 64)
                put(x >> 64, 1)
        return [x & MASK for x in sums]

    def second_block(data):
        require(len(data) == 64, 'HMAC data width')
        return data + b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big')

    def words(state):
        return b''.join(x.to_bytes(8, 'big') for x in state)

    key = b'Bitcoin seed'.ljust(128, b'\0')
    for x in seed:
        put(x, 8)
    inner = compress(iv, bytes(x ^ 0x36 for x in key), None)
    inner = compress(inner, second_block(seed), 'inner')
    outer = compress(iv, bytes(x ^ 0x5c for x in key), None)
    result = words(compress(outer, second_block(words(inner)), 'outer'))
    require(result == hmac.digest(b'Bitcoin seed', seed, 'sha512'), 'independent HMAC oracle')
    require(len(coords) == 30408, 'trace shape')
    return coords, result


def fft(values, inverse=False):
    a = list(values)
    n = len(a)
    root = field_root(n)
    if inverse:
        root = pow(root, -1, P)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    size = 2
    while size <= n:
        half = size // 2
        step = pow(root, n // size, P)
        twiddles = [1]
        for _ in range(1, half):
            twiddles.append(twiddles[-1] * step % P)
        for base in range(0, n, size):
            for k, tw in enumerate(twiddles):
                u = a[base + k]
                v = a[base + k + half] * tw % P
                a[base + k] = (u + v) % P
                a[base + k + half] = (u - v) % P
        size *= 2
    if inverse:
        inv = pow(n, -1, P)
        a = [x * inv % P for x in a]
    return a


def scale(coeff, base):
    result = []
    power = 1
    for c in coeff:
        result.append(c * power % P)
        power = power * base % P
    return result


def leaf(row):
    return digest(b'\x00' + b''.join(enc(x) for x in row))


def parent(left, right):
    return digest(b'\x01' + left + right)


def tree(rows):
    levels = [[leaf(row) for row in rows]]
    while len(levels[-1]) > 1:
        a = levels[-1]
        levels.append([parent(a[i], a[i + 1]) for i in range(0, len(a), 2)])
    return levels


def initial(n):
    return digest(DOMAIN + enc(P) + enc(n) + enc(RATE) + enc(QUERIES) + enc(FINAL))


def challenge(state, label):
    return int.from_bytes(hashlib.shake_256(DOMAIN + label + state).digest(64), 'little') % P


def positions(state, length):
    chosen = set()
    for i in range(10000):
        x = int.from_bytes(digest(DOMAIN + b'query' + state + enc(i))[:8], 'little') % length
        chosen.add(x)
        if len(chosen) == QUERIES:
            return sorted(chosen)
    raise ValueError('query sampling')


def fold(v, t, inv_i):
    # The inverse four-point Fourier transform gives x^j times each residue polynomial.
    s0, s1 = v[0] + v[2], v[1] + v[3]
    d0, d1 = v[0] - v[2], (v[1] - v[3]) * inv_i % P
    return ((s0 + s1 + t * (d0 + d1 + t * (s0 - s1 + t * (d0 - d1)))) * INV4) % P


INV4 = pow(4, -1, P)


def initial_mix(row, beta, inv_z):
    return [(y + beta * y * (y - 1) * den) % P for y, den in zip(row, inv_z)]


def commit(coords, allow_invalid=False):
    n = len(coords)
    length = RATE * n
    require(pow(GEN, length, P) != 1, 'coset overlaps trace domain')
    coeff = scale(fft(coords, True), GEN)
    values = fft(coeff + [0] * (length - n))
    bound, shift, state = n, GEN, initial(n)
    layers = []
    while bound > FINAL:
        w = field_root(length)
        stride = length // 4
        rows = list(zip(values[:stride], values[stride:2 * stride], values[2 * stride:3 * stride], values[3 * stride:]))
        levels = tree(rows)
        state = digest(state + levels[-1][0])
        alpha = challenge(state, b'fold')
        inv_i = pow(w, -stride, P)
        inv_w = pow(w, -1, P)
        t = alpha * pow(shift, -1, P) % P
        first = not layers
        if first:
            beta = challenge(state, b'quotient')
            inv_z = [pow((pow(shift * pow(w, j, P) % P, n, P) - 1) % P, -1, P) for j in range(RATE)]
        values = []
        for j, row in enumerate(rows):
            if first:
                row = initial_mix(row, beta, [inv_z[(j + k * stride) % RATE] for k in range(4)])
            values.append(fold(row, t, inv_i))
            t = t * inv_w % P
        layers.append((rows, levels))
        length, bound, shift = stride, bound // 4, pow(shift, 4, P)
    terminal = scale(fft(values, True), pow(shift, -1, P))
    if not allow_invalid:
        require(not any(terminal[bound:]), 'terminal degree')
    rem = b''.join(enc(x) for x in terminal[:bound])
    pos = positions(digest(state + rem), RATE * n)
    return layers, rem, pos


def siblings(active):
    return sorted((i ^ 1) for i in active if (i ^ 1) not in active)


def serialize(instance, shared):
    layers, rem, pos = instance
    wire = bytearray(b''.join(levels[-1][0] for _, levels in layers) + rem)
    counts = {'roots_and_remainder': len(wire), 'field_openings': 0, 'path_hashes': 0}
    for rows, levels in layers:
        indexes = sorted({i % len(rows) for i in pos})
        for i in indexes:
            wire.extend(b''.join(enc(v) for v in rows[i]))
        counts['field_openings'] += 128 * len(indexes)
        groups = [indexes] if shared else [[i] for i in indexes]
        for group in groups:
            active = set(group)
            for level in levels[:-1]:
                for sibling in siblings(active):
                    wire.extend(level[sibling])
                    counts['path_hashes'] += 32
                active = {i // 2 for i in active}
        pos = indexes
    require(sum(counts.values()) == len(wire), 'wire accounting')
    return bytes(wire), counts


def verify(wire, n, expected_root, shared):
    offset = 0

    def read(count):
        nonlocal offset
        require(offset + count <= len(wire), 'short packet')
        result = wire[offset:offset + count]
        offset += count
        return result

    def scalar():
        x = int.from_bytes(read(32), 'little')
        require(x < P, 'noncanonical scalar')
        return x

    shapes = []
    bound, length, shift, state = n, RATE * n, GEN, initial(n)
    while bound > FINAL:
        root = read(32)
        if not shapes:
            require(root == expected_root, 'statement commitment')
        state = digest(state + root)
        shapes.append((length, shift, root, state))
        length, bound, shift = length // 4, bound // 4, pow(shift, 4, P)
    coeff = [scalar() for _ in range(bound)]
    pos = positions(digest(state + b''.join(map(enc, coeff))), n * RATE)
    needed = {}
    for level, (size, base, root, transcript) in enumerate(shapes):
        stride = size // 4
        indexes = sorted({i % stride for i in pos})
        rows = {i: [scalar() for _ in range(4)] for i in indexes}
        for i, prior in needed.items():
            require(rows[i % stride][i // stride] == prior, 'layer link')
        groups = [indexes] if shared else [[i] for i in indexes]
        for group in groups:
            nodes = {i: leaf(rows[i]) for i in group}
            width = stride
            while width > 1:
                for i in siblings(nodes):
                    nodes[i] = read(32)
                nodes = {i // 2: parent(nodes[i], nodes[i + 1]) for i in nodes if i % 2 == 0}
                width //= 2
            require(nodes[0] == root, 'Merkle path')
        alpha, beta = challenge(transcript, b'fold'), challenge(transcript, b'quotient')
        w = field_root(size)
        iota = pow(w, stride, P)
        needed = {}
        for i, row in rows.items():
            x = base * pow(w, i, P) % P
            if level == 0:
                # Derive each denominator at the actual query point, independently of the prover cache.
                den = [pow((pow(x * pow(iota, k, P) % P, n, P) - 1) % P, -1, P) for k in range(4)]
                row = initial_mix(row, beta, den)
            needed[i] = fold(row, alpha * pow(x, -1, P) % P, pow(iota, -1, P))
        pos = indexes
    w = field_root(length)
    for i, expected in needed.items():
        x, value = shift * pow(w, i, P) % P, 0
        for c in reversed(coeff):
            value = (value * x + c) % P
        require(expected == value, 'remainder mismatch')
    require(offset == len(wire), 'trailing bytes')


def rejects(call):
    try:
        call()
    except ValueError as error:
        return str(error)
    raise RuntimeError('negative control accepted')


def main():
    seed = hashlib.sha512(DOMAIN + b'public fixture').digest()
    coords, mac = hmac_trace(seed)
    n = 1 << (len(coords) - 1).bit_length()
    # A power of two can fall between radix-four stages. Every executed stage here divides the bound exactly.
    values = list(coords) + [0] * (n - len(coords))
    start = time.thread_time_ns()
    instance = commit(values)
    prover_ns = time.thread_time_ns() - start
    root = instance[0][0][1][-1][0]
    results, controls = {}, {}
    for shared, name in [(False, 'individual'), (True, 'shared')]:
        wire, parts = serialize(instance, shared)
        times = []
        for _ in range(3):
            start = time.thread_time_ns()
            verify(wire, n, root, shared)
            times.append(time.thread_time_ns() - start)
        results[name] = {'bytes': len(wire), 'parts_bytes': parts, 'sha256': digest(wire).hex(), 'verify_thread_ns': times, 'median_verify_thread_ns': statistics.median(times), 'headroom_against_29999': 29999 - len(wire)}
        if shared:
            controls['trailing'] = rejects(lambda: verify(wire + bytes(1), n, root, True))
            controls['truncated'] = rejects(lambda: verify(wire[:-1], n, root, True))
            controls['path_flip'] = rejects(lambda: verify(wire[:-1] + bytes([wire[-1] ^ 1]), n, root, True))
            controls['wrong_public_root'] = rejects(lambda: verify(wire, n, bytes(32), True))
    # The invalid prover commits to its own trace, computes its real folds, and truncates its overdegree remainder.
    # Use a small complete instance so rejection does not depend on a stale branch or a mismatched public root.
    small = [i & 1 for i in range(128)]
    good = commit(small)
    verify(serialize(good, True)[0], len(small), good[0][0][1][-1][0], True)
    small[37] = 2
    bad = commit(small, allow_invalid=True)
    controls['recommitted_nonbit'] = rejects(lambda: verify(serialize(bad, True)[0], len(small), bad[0][0][1][-1][0], True))
    require(controls['recommitted_nonbit'] == 'remainder mismatch', 'wrong negative-control failure')
    saved = results['individual']['bytes'] - results['shared']['bytes']
    require(saved > 0, 'shared opening saving')
    print(json.dumps({'status': 'PASS', 'python': platform.python_version(), 'arch': platform.machine(), 'fixture_hmac': mac.hex(), 'trace_coordinates': len(coords), 'padded_domain': n, 'coset_points': n * RATE, 'query_positions': QUERIES, 'radix': 4, 'public_trace_root': root.hex(), 'commit_and_fold_thread_ns': prover_ns, 'encodings': results, 'paired_bytes_saved': saved, 'rejected_controls': controls, 'complete_recovery_proof_bytes': None, 'quantum_soundness_bits': None, 'scope': 'Public fixture. The first oracle is the unmasked trace on a coset of the 251-bit STARK field. FRI tests the degree of T + beta*(T^2-T)/(X^n-1). Only Booleanity is addressed. The verifier receives the trace commitment independently. Digest checking occurs in fixture generation. Neither HMAC transitions nor padding values are enforced by this argument. Wire totals exclude the external statement and Bitcoin transaction. Timings are Python thread CPU on this host.'}, sort_keys=True))


if __name__ == '__main__':
    main()
