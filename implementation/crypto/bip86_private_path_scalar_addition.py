"""Compare native-field scalar-addition constraints for private BIP-86 derivation.

Straight-line arithmetic gate evaluator over the secp256k1 base field. A mul
allocates one product wire. An eq emits a linear constraint. Booleanity costs
one product constraint. Counts describe this explicit schedule before compiler
simplification. Host HMAC and curve operations supply and check fixtures. They
are outside both circuits. All seeds in this file are public test data.
"""
import hashlib
import hmac
import json
from collections import Counter
from pathlib import Path

import z3

P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
B = 1 << 64
MASK = B - 1
HARD = 1 << 31
PATH = (86 | HARD, 0 | HARD, 0 | HARD, 0, 0)
INTERNAL = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
OUTPUT = 'a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'


class Invalid(ValueError):
    pass


class Gates:
    def __init__(self):
        self.cost = Counter()

    def mul(self, a, b):
        self.cost['product'] += 1
        return a * b % P

    def eq(self, a, b):
        self.cost['linear'] += 1
        if (a - b) % P:
            raise Invalid('field equality')

    def bit(self, value):
        self.cost['product'] += 1
        if value * (value - 1) % P:
            raise Invalid('Boolean wire')

    def xor(self, a, b):
        return a + b - 2 * self.mul(a, b)


def scalar_wires(gates, value, nonzero):
    # Fixed 256-bit input interface. Both profiles receive exactly these bits.
    if not 0 <= value < 1 << 256:
        raise Invalid('fixture does not encode a 256-bit input')
    bits = [(value >> i) & 1 for i in range(256)]
    less = 0
    for i, bit in enumerate(bits):
        gates.bit(bit)
        if (N >> i) & 1:
            less = 1 - gates.mul(bit, 1 - less)
        else:
            less = gates.mul(1 - bit, less)
    gates.eq(less, 1)
    packed = sum(b << i for i, b in enumerate(bits))
    if nonzero:
        inverse = pow(packed, -1, P) if packed else 0
        gates.eq(gates.mul(packed, inverse), 1)
    return bits


def limb(bits, i):
    return sum(b << j for j, b in enumerate(bits[64*i:64*i + 64]))


def evaluate(profile, kind, k, tweak, q, odd, wrap, provided_carries=None):
    common = Gates()
    kb = scalar_wires(common, k, True)
    tb = scalar_wires(common, tweak, False)
    qb = scalar_wires(common, q, True)
    common.bit(wrap)
    if kind == 'tap':
        common.bit(odd)
    elif kind == 'ckd':
        common.eq(odd, 0)
    else:
        raise ValueError(kind)
    arithmetic = Gates()
    if profile == 'field_parity':
        selected = k
        low = kb[0]
        if kind == 'tap':
            selected += arithmetic.mul(odd, N - 2*k)
            low = arithmetic.xor(low, odd)
        arithmetic.eq(selected + tweak, q + wrap*N)
        arithmetic.eq(arithmetic.xor(low, tb[0]), arithmetic.xor(qb[0], wrap))
    elif profile == 'limbs64':
        if provided_carries is not None and len(provided_carries) != 3:
            raise ValueError('expected three internal carries')
        carry = 0
        for i in range(4):
            ni = (N >> (64*i)) & MASK
            ki = limb(kb, i)
            selected = ki
            if kind == 'tap':
                selected += arithmetic.mul(odd, ni - 2*ki)
            residual = selected + limb(tb, i) - limb(qb, i) - wrap*ni + carry
            if i == 3:
                following = 0
            elif provided_carries is not None:
                following = provided_carries[i]
            else:
                # Generate the witness using signed integers. The verifier below
                # checks its range and its equation independently in the field.
                integer_residual = ki + odd*(ni - 2*ki) + limb(tb, i) - limb(qb, i) - wrap*ni + carry
                following = integer_residual // B
            if i < 3:
                squared = arithmetic.mul(following, following)
                arithmetic.eq(arithmetic.mul(squared, following), following)
            arithmetic.eq(residual, B*following)
            carry = following
    else:
        raise ValueError(profile)
    return {'common': dict(common.cost), 'arithmetic': dict(arithmetic.cost)}


def checked_solver(name, conditions):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*conditions)
    result = solver.check()
    if result != z3.unsat:
        raise AssertionError((name, str(result), solver.reason_unknown() if result == z3.unknown else str(solver.model())))
    return str(result)


def prove():
    k, t, q, quotient = z3.Ints('k t q quotient')
    odd, wrap = z3.Ints('odd wrap')
    domain = [k >= 1, k < N, t >= 0, t < N, q >= 1, q < N,
              odd >= 0, odd <= 1, wrap >= 0, wrap <= 1]
    selected = z3.If(odd == 1, N-k, k)
    difference = selected + t - q - wrap*N
    bit_difference = k % 2 + odd + t % 2 - q % 2 - wrap
    result = {
        'false_accept': checked_solver('false accept', domain + [difference == quotient*P, bit_difference % 2 == 0, difference != 0]),
        'false_reject_parity': checked_solver('false reject parity', domain + [difference == 0, bit_difference % 2 != 0])
    }
    # For a word and an incoming ternary carry, every exact outgoing carry
    # must also be ternary. The residual magnitude is far below the field.
    a, b, c, nword, incoming, outgoing = z3.Ints('a b c nword incoming outgoing')
    words = [z3.And(x >= 0, x < B) for x in (a, b, c, nword)]
    for e in (0, 1):
        for h in (0, 1):
            residual = a + e*(nword-2*a) + b - c - h*nword + incoming
            result[f'carry_bound_{e}{h}'] = checked_solver('word carry', words + [incoming >= -1, incoming <= 1, residual == B*outgoing, z3.Or(outgoing < -1, outgoing > 1)])
            result[f'word_field_lift_{e}{h}'] = checked_solver('word field lift', words + [incoming >= -1, incoming <= 1, outgoing >= -1, outgoing <= 1, residual - B*outgoing == quotient*P, quotient != 0])
    return result


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3*x*x * pow(2*y, -1, P) % P
    else:
        slope = (v-y) * pow((u-x) % P, -1, P) % P
    new_x = (slope*slope-x-u) % P
    return new_x, (slope*(x-new_x)-y) % P


def point(k):
    result, step = None, G
    while k:
        if k & 1:
            result = add(result, step)
        step = add(step, step)
        k >>= 1
    return result


def ser(x):
    return x.to_bytes(32, 'big')


def fixture(seed):
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k, chain = int.from_bytes(digest[:32], 'big'), digest[32:]
    assert 0 < k < N
    steps = []
    for index in PATH:
        if index & HARD:
            prefix = b'\x00' + ser(k)
        else:
            x, y = point(k)
            prefix = bytes([2 + (y & 1)]) + ser(x)
        digest = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
        t, chain = int.from_bytes(digest[:32], 'big'), digest[32:]
        q = (k+t) % N
        assert t < N and q != 0, 'invalid child in fixed fixture'
        steps.append(('ckd', k, t, q, 0, int(k+t >= N)))
        k = q
    x, y = point(k)
    tag = hashlib.sha256(b'TapTweak').digest()
    t = int.from_bytes(hashlib.sha256(tag + tag + ser(x)).digest(), 'big')
    even_k = N-k if y & 1 else k
    q = (even_k+t) % N
    assert t < N and q != 0
    output = add((x, (-y) % P if y & 1 else y), point(t))
    assert output == point(q)
    steps.append(('tap', k, t, q, y & 1, int(even_k+t >= N)))
    return steps, ser(x).hex(), ser(output[0]).hex()


def require_reject(profile, args, carries=None):
    try:
        evaluate(profile, *args, provided_carries=carries)
    except Invalid:
        return
    raise AssertionError(('accepted invalid fixture', profile, args[0]))


def main():
    mnemonic = ' '.join(['abandon']*11 + ['about']).encode()
    published = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048)
    seeds = [published] + [hashlib.sha512(b'Sitoshi/BIP86/private-add/v1' + bytes([i])).digest() for i in range(15)]
    profiles = ('limbs64', 'field_parity')
    costs, path_cost, controls = {}, {}, Counter()
    observed = Counter()
    for index, seed in enumerate(seeds):
        steps, internal, output = fixture(seed)
        if index == 0:
            assert (internal, output) == (INTERNAL, OUTPUT), (internal, output)
        for profile in profiles:
            total = Counter()
            for kind, k, t, q, odd, wrap in steps:
                r = evaluate(profile, kind, k, t, q, odd, wrap)
                label = profile + '/' + kind
                assert costs.setdefault(label, r) == r
                total.update(r['arithmetic'])
                require_reject(profile, (kind, k, t, q, odd, 1-wrap))
                require_reject(profile, (kind, k, t, (q+1) % N, odd, wrap))
                controls[profile + '/changed_wrap_or_result'] += 2
                if kind == 'tap':
                    require_reject(profile, (kind, k, t, q, 1-odd, wrap))
                    controls[profile + '/changed_internal_parity'] += 1
            assert path_cost.setdefault(profile, dict(total)) == dict(total)
        observed[str((steps[-1][4], steps[-1][5]))] += 1
    # Deterministically cover all Taproot parity and wrap combinations even if
    # a particular fixture sample misses one. t=0 is a valid tweak.
    for profile in profiles:
        for odd in (0, 1):
            for selected, t in ((2, 0), (N-1, 2)):
                k = N-selected if odd else selected
                evaluate(profile, 'tap', k, t, (selected+t) % N, odd, int(selected+t >= N))
        for k, t, q, odd, wrap in [(0, 1, 1, 0, 0), (N, 0, 1, 0, 0), (1, N, 1, 0, 1), (1, N-1, 0, 0, 1), (1, N-1, N, 0, 0), (1, 0, 1, 2, 0), (1, 0, 1, 0, 2)]:
            require_reject(profile, ('tap', k, t, q, odd, wrap))
            controls[profile + '/domain'] += 1
        for k, t, q, wrap, expected in [(N-1, P-N+2, 1, 0, P), (1, 0, P-N+1, 1, -P)]:
            assert k+t-q-wrap*N == expected and expected % P == 0
            require_reject(profile, ('ckd', k, t, q, 0, wrap))
            controls[profile + '/field_alias'] += 1
    require_reject('limbs64', ('ckd', 1, 0, 1, 0, 0), [1, 0, 0])
    require_reject('limbs64', ('ckd', 1, 0, 1, 0, 0), [2, 0, 0])
    for kind in ('ckd', 'tap'):
        assert costs['limbs64/'+kind]['common'] == costs['field_parity/'+kind]['common']
    assert path_cost['field_parity']['product'] < path_cost['limbs64']['product']
    print(json.dumps({'status': 'PASS', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'z3_version': z3.get_version_string(), 'solver': prove(), 'wallets': len(seeds), 'path': "m/86'/0'/0'/0/0", 'published_output_x': OUTPUT, 'observed_tap_parity_wrap': dict(observed), 'per_operation_constraints': costs, 'six_operation_arithmetic_constraints': path_cost, 'path_product_constraints_saved': path_cost['limbs64']['product']-path_cost['field_parity']['product'], 'rejected_controls': dict(controls), 'rejected_carry_controls': 2, 'scope': 'Native secp256k1 base-field rows. Per-operation common costs include fresh input range checks. Path arithmetic totals exclude those shared costs. Seed derivation, hash evaluation, point multiplication, internal-point parity binding and transaction authorization remain outside the circuit. No serialized proof or execution-time estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
