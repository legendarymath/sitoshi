"""SIT-BIP-0501 research profile. Masked response for one BIP84 account and branch.

The outer verifier obtains D (32 bytes) and ordered compressed spending keys from
an independently validated payment statement as in T2721/T2726. D must bind the
network, coins and payment. This executable uses synthetic D values. Parent-key
disclosure requires the same explicit linkability opt-in as T2735.

Profile payload, in order: account point A[33], branch point B[33], hiding
commitment C[64], nonce point R[33], response z[32]. All scalar fields are big
endian. Compressed points must be canonical, finite secp256k1 points. The proof
system and its envelope are unspecified. These bytes have no witness-version or
leaf-version assignment. Never send the seed, paths, nonce scalar or blinder.

The public transcript fixes D, the two parent points, the count and all spending
keys in input order. C binds this context and one opening (seed, paths, blinder,
r). Before deriving any coefficient, the verifier also fixes R. For ordered
points P = (A, B, spending keys...), derive independent coefficients a_j with
indexed, domain-separated rejection sampling. The private relation recomputes
all BIP32 scalars s_j using A and B as the nonhardened HMAC inputs, opens C, and
checks z = r + sum(a_j*s_j) mod n. The public check is zG = R + sum(a_j*P_j).
A proof must bind both computations to the same public fields and enforce scalar
ranges, exact path parsing, SHA512/HMAC, and modular arithmetic inside the
private relation. The signer fixes its nonce and blinder deterministically from
the seed, complete context and paths. Proof-backend randomness is excluded from
coefficient generation. This property matters for retries and restored backups.

For a single fixed opening and fixed public prefix before fresh uniform weights,
the residual is (rG-R) + sum(a_j*(s_j*G-P_j)). A nonzero key residual fixes
exactly one value of its independent coefficient for each choice of the others.
A lone nonzero nonce residual always fails. This single-prefix argument leaves
adaptive Fiat-Shamir queries, quantum opening extraction, zero knowledge and
composition with a specific proof backend open. No discrete-log hardness is
needed for the single-prefix counting argument. Public verification still pays
for curve arithmetic. Circuit constraints and total proof bytes need measurement.
"""
import hashlib
import hmac
import itertools
import json

FIELD = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 1 << 31
DOMAIN = b'SIT-BIP-0501/BIP84-masked-response/experiment-1'


def u32(x):
    return x.to_bytes(4, 'big')


def word(x):
    return x.to_bytes(32, 'big')


def frame(tag, *fields):
    return b''.join(u32(len(x)) + x for x in (DOMAIN, tag, *fields))


def digest(tag, *fields):
    return hashlib.sha512(frame(tag, *fields)).digest()


def mac(key, data):
    return hmac.digest(key, data, 'sha512')


def sample(block, lower):
    for counter in range(1 << 32):
        x = int.from_bytes(block(u32(counter))[:32], 'big')
        if lower <= x < ORDER:
            return x
    raise ValueError('scalar sampler exhausted')


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    v, w = q
    if x == v and (y + w) % FIELD == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, FIELD) if p == q else
             (w-y) * pow(v-x, -1, FIELD)) % FIELD
    t = (slope*slope - x - v) % FIELD
    return t, (slope*(x-t) - y) % FIELD


def mul(k, p=G):
    out = None
    while k:
        if k & 1:
            out = add(out, p)
        p = add(p, p)
        k >>= 1
    return out


def encode(point):
    x, y = point
    return bytes([2 + (y & 1)]) + word(x)


def decode(raw):
    if len(raw) != 33 or raw[0] not in (2, 3):
        raise ValueError('point encoding')
    x = int.from_bytes(raw[1:], 'big')
    if x >= FIELD:
        raise ValueError('point x range')
    rhs = (x**3 + 7) % FIELD
    y = pow(rhs, (FIELD+1)//4, FIELD)
    if y*y % FIELD != rhs:
        raise ValueError('point off curve')
    if y & 1 != raw[0] & 1:
        y = FIELD-y
    return x, y


def master(seed):
    if len(seed) != 64:
        raise ValueError('seed length')
    out = mac(b'Bitcoin seed', seed)
    k = int.from_bytes(out[:32], 'big')
    if not 0 < k < ORDER:
        raise ValueError('invalid master')
    return k, out[32:]


def child(parent, data, index):
    k, chain = parent
    out = mac(chain, data + u32(index))
    tweak = int.from_bytes(out[:32], 'big')
    result = (k+tweak) % ORDER
    if tweak >= ORDER or result == 0:
        raise ValueError('invalid exact child index')
    return result, out[32:]


def account_node(seed, account):
    node = master(seed)
    for step in (84, 1, account):
        node = child(node, b'\x00' + word(node[0]), HARD+step)
    return node


def paths(account, branch, indices):
    if not 0 <= account < HARD or branch not in (0, 1):
        raise ValueError('BIP84 test-network profile')
    if not 1 <= len(indices) <= 256 or any(i < 0 or i >= HARD for i in indices):
        raise ValueError('terminal indices')
    return b''.join(map(u32, (account, branch, len(indices), *indices)))


def scalars(seed, account, branch, indices, a, b):
    acc = account_node(seed, account)
    br = child(acc, a, branch)
    return [acc[0], br[0], *(child(br, b, i)[0] for i in indices)]


def context(payment, a, b, keys):
    if len(payment) != 32 or not 1 <= len(keys) <= 256:
        raise ValueError('public statement')
    return digest(b'context', payment, a, b, u32(len(keys)), *keys)


def commitment(ctx, path, seed, blind, r):
    if len(blind) != 32 or not 0 < r < ORDER:
        raise ValueError('opening')
    return digest(b'opening', ctx, path, seed, blind, word(r))


def weights(ctx, c, point_r, count):
    prefix = digest(b'challenge', ctx, c, point_r)
    return [sample(lambda ctr: digest(b'coefficient', prefix, u32(j), ctr), 0)
            for j in range(count)]


def unpack(payload):
    if len(payload) != 195:
        raise ValueError('payload length')
    a, b, c = payload[:33], payload[33:66], payload[66:130]
    point_r, z = payload[130:163], int.from_bytes(payload[163:], 'big')
    if z >= ORDER:
        raise ValueError('noncanonical response')
    return a, b, c, point_r, z


def public_relation(payment, keys, payload):
    try:
        a, b, c, point_r, z = unpack(payload)
        points = [decode(raw) for raw in (a, b, *keys)]
        rhs = decode(point_r)
        coeffs = weights(context(payment, a, b, keys), c, point_r, len(points))
        for k, point in zip(coeffs, points, strict=True):
            rhs = add(rhs, mul(k, point))
        return mul(z) == rhs
    except ValueError:
        return False


def private_relation(payment, keys, payload, opening):
    seed, account, branch, indices, blind, r = opening
    try:
        a, b, c, point_r, z = unpack(payload)
        ctx = context(payment, a, b, keys)
        path = paths(account, branch, indices)
        if len(keys) != len(indices) or commitment(ctx, path, seed, blind, r) != c:
            return False
        ss = scalars(seed, account, branch, indices, a, b)
        aa = weights(ctx, c, point_r, len(ss))
        return z == (r + sum(x*y for x, y in zip(ss, aa, strict=True))) % ORDER
    except ValueError:
        return False


def wallet(seed, payment, account, branch, indices, a, b, keys):
    path = paths(account, branch, indices)
    ctx = context(payment, a, b, keys)
    r = sample(lambda ctr: mac(seed, frame(b'wallet nonce', ctx, path, ctr)), 1)
    blind = mac(seed, frame(b'wallet blind', ctx, path))[:32]
    c = commitment(ctx, path, seed, blind, r)
    point_r = encode(mul(r))
    ss = scalars(seed, account, branch, indices, a, b)
    aa = weights(ctx, c, point_r, len(ss))
    z = (r + sum(x*y for x, y in zip(ss, aa, strict=True))) % ORDER
    return a+b+c+point_r+word(z), (seed, account, branch, indices, blind, r)


def counting_gate():
    # Exhaust all nonce residuals and triples of key residuals over F_5.
    prime = 5
    triples = list(itertools.product(range(prime), repeat=3))
    for residue in triples:
        for offset in range(prime):
            hits = sum((offset + sum(x*y for x, y in zip(residue, a))) % prime == 0
                       for a in triples)
            expected = prime**2 if any(residue) else int(offset == 0)*prime**3
            assert hits == expected
    return len(triples)**2 * prime


def main():
    seed = bytes(range(64))
    payment = hashlib.sha256(b'synthetic full payment statement').digest()
    changed = hashlib.sha256(b'synthetic different payment').digest()
    account, branch = 7, 1
    acc = account_node(seed, account)
    a = encode(mul(acc[0]))
    b = encode(mul(child(acc, a, branch)[0]))
    panels = []
    for indices in ((0,), (0, 2, 0), tuple(range(16))):
        ss = scalars(seed, account, branch, indices, a, b)
        keys = [encode(mul(k)) for k in ss[2:]]
        wire, opening = wallet(seed, payment, account, branch, indices, a, b, keys)
        assert private_relation(payment, keys, wire, opening)
        assert public_relation(payment, keys, wire)
        assert wallet(seed, payment, account, branch, indices, a, b, keys)[0] == wire
        other, other_open = wallet(seed, changed, account, branch, indices, a, b, keys)
        assert public_relation(changed, keys, other) and private_relation(changed, keys, other, other_open)
        assert unpack(other)[3] != unpack(wire)[3]
        assert not public_relation(changed, keys, wire)
        assert not private_relation(payment, keys, wire, (*opening[:-1], 0))
        for bad in (wire[:-1], wire+b'\x00', wire[:-32]+word(ORDER),
                    wire[:130]+b'\x02'+word(FIELD)+wire[163:],
                    wire[:-32]+word((unpack(wire)[4]+1) % ORDER)):
            assert not public_relation(payment, keys, bad)
        if len(set(indices)) > 1:
            swapped = keys.copy()
            swapped[0], swapped[1] = swapped[1], swapped[0]
            assert not public_relation(payment, swapped, wire)
        panels.append({'inputs': len(indices), 'distinct_keys': len(set(keys)),
                       'public_payload_B': len(wire), 'additional_B_vs_T2735': len(wire)-130})

    # Recompute all descendants and a fresh commitment after each bad parent.
    ids = (0, 2, 0)
    for position in ('account', 'branch'):
        aa = encode(add(decode(a), G)) if position == 'account' else a
        honest_b = encode(mul(child(acc, aa, branch)[0]))
        bb = encode(add(decode(honest_b), G)) if position == 'branch' else honest_b
        keys = [encode(mul(k)) for k in scalars(seed, account, branch, ids, aa, bb)[2:]]
        wire, opening = wallet(seed, payment, account, branch, ids, aa, bb, keys)
        assert private_relation(payment, keys, wire, opening)
        assert not public_relation(payment, keys, wire)

    print(json.dumps({'status': 'verified', 'panels': panels,
                      'fixed_prefix_field_cases': counting_gate(),
                      'consistent_parent_substitutions_rejected': ['account', 'branch'],
                      'scope': 'Cleartext relation and exact small-field count. No serialized ZK proof, adaptive QROM bound, block CPU measurement or activation.'}))


if __name__ == '__main__':
    main()
