"""SIT-BIP-0501 research annex. Opt-in disclosure of two BIP84 parent points.

Scope: one native P2WPKH payment, one account and one receiving or change
branch. All input positions participate in transaction order, including
repeated keys. The caller supplies the T2721 chain/payment/prevout digest and
the compressed spending keys from the T2726 interface. Core must separately
validate the spend. This executable uses an opaque synthetic payment digest.

The experimental auxiliary field is exactly serP(account) || serP(branch).
Both entries and every spending key must be canonical compressed, finite
secp256k1 points. The wallet must obtain explicit approval to disclose the
parent points: the account point links disclosures even across branches.
Chain codes, seed, salt, account number, branch index and child indices are
private. A wallet retaining the existing relation need not disclose either
point. This annex assigns no Bitcoin witness version, opcode or activation.

The secret seed is 64 bytes. Use BIP32 master derivation, then the hardened
path 84'/coin_type'/account'. The network fixes coin_type. For normal CKD,
feed the exact supplied parent encoding into HMAC. Bind the resulting account
scalar to the supplied account point, the branch scalar to the supplied branch
point, and each terminal scalar to its spending point. Use the weighted sum
below for all these bindings together. Never treat the supplied parents as
independently authenticated. Reject an invalid derivation at its specified
index. There is no implicit index skipping in this relation.

Transcript integers below are unsigned big-endian. The private commitment
binds a fresh wallet-generated secret 32-byte salt, seed, coin, account,
branch, input count and ordered child indices. The public transcript binds
that commitment, the opaque 32-byte payment digest, the count, and every
ordered compressed point. Its first two point positions designate account
and branch. Position-specific nonzero weights are derived after these fields
are fixed. A proof must check the commitment opening, derivations, and final
scalar equality to the public group sum inside the same knowledge statement.
The verifier computes the public sum itself. Its identity is a valid aggregate
result; the identity is never a valid individual public key.

The comparison control computes both parents privately and batches only the
terminal keys. Each profile below has a separate transcript domain. These
profiles are local to this experiment. A production proof still needs a
knowledge and adaptive Fiat-Shamir analysis, including quantum queries. The
executable measures cleartext operation counts and public preparation CPU.
It does not serialize a recovery proof or measure Bitcoin block validation.
"""

import ctypes as ct
import ctypes.util
import hashlib
import hmac
import json
import os
import statistics
import time
from contextlib import ExitStack


N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARD = 1 << 31
DOMAIN = b'Sitoshi/SR1/BIP84-parent-batch/experiment-1/'
PTR = ct.c_void_p
SIZE = ct.c_size_t


def u32(value):
    return value.to_bytes(4, 'big')


def scalar_bytes(value):
    return value.to_bytes(32, 'big')


class Curve:
    def __init__(self, lifetime):
        self.lib = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so')
        def bind(name, result, *args):
            fn = getattr(self.lib, name)
            fn.argtypes = args
            fn.restype = result
            return fn
        self.nid = bind('OBJ_txt2nid', ct.c_int, ct.c_char_p)
        self.group_new = bind('EC_GROUP_new_by_curve_name', PTR, ct.c_int)
        self.group_free = bind('EC_GROUP_free', None, PTR)
        self.ctx_new = bind('BN_CTX_new', PTR)
        self.ctx_free = bind('BN_CTX_free', None, PTR)
        self.point_new = bind('EC_POINT_new', PTR, PTR)
        self.point_free = bind('EC_POINT_free', None, PTR)
        self.bn_read = bind('BN_bin2bn', PTR, ct.c_char_p, ct.c_int, PTR)
        self.bn_free = bind('BN_free', None, PTR)
        self.mul = bind('EC_POINT_mul', ct.c_int, PTR, PTR, PTR, PTR, PTR, PTR)
        self.multisum = bind('EC_POINTs_mul', ct.c_int, PTR, PTR, PTR, SIZE, ct.POINTER(PTR), ct.POINTER(PTR), PTR)
        self.read = bind('EC_POINT_oct2point', ct.c_int, PTR, PTR, ct.c_char_p, SIZE, PTR)
        self.write = bind('EC_POINT_point2oct', SIZE, PTR, PTR, ct.c_int, PTR, SIZE, PTR)
        self.group = self.own(lifetime, self.group_new(self.nid(b'secp256k1')), self.group_free)
        self.ctx = self.own(lifetime, self.ctx_new(), self.ctx_free)

    @staticmethod
    def own(stack, obj, free):
        if not obj:
            raise RuntimeError('OpenSSL allocation failed')
        stack.callback(free, obj)
        return obj

    def point(self, stack):
        return self.own(stack, self.point_new(self.group), self.point_free)

    def bn(self, stack, scalar):
        return self.own(stack, self.bn_read(scalar_bytes(scalar), 32, None), self.bn_free)

    def encode(self, point):
        buf = ct.create_string_buffer(33)
        size = self.write(self.group, point, 2, buf, len(buf), self.ctx)
        if size not in (1, 33):
            raise RuntimeError('point serialization failed')
        return buf.raw[:size]

    def generator(self, scalar):
        with ExitStack() as stack:
            out = self.point(stack)
            if self.mul(self.group, out, self.bn(stack, scalar), None, None, self.ctx) != 1:
                raise RuntimeError('generator multiplication failed')
            return self.encode(out)

    def weighted_points(self, points, weights):
        if not points or len(points) != len(weights):
            raise ValueError('invalid public row count')
        with ExitStack() as stack:
            parsed = []
            for raw in points:
                if len(raw) != 33 or raw[0] not in (2, 3):
                    raise ValueError('expected a compressed finite point')
                point = self.point(stack)
                if self.read(self.group, point, raw, len(raw), self.ctx) != 1 or self.encode(point) != raw:
                    raise ValueError('invalid compressed point')
                parsed.append(point)
            array = PTR * len(points)
            factors = array(*(self.bn(stack, value) for value in weights))
            out = self.point(stack)
            if self.multisum(self.group, out, None, len(points), array(*parsed), factors, self.ctx) != 1:
                raise RuntimeError('public multiscalar multiplication failed')
            return self.encode(out)


def master(seed):
    raw = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(raw[:32], 'big')
    if not 0 < scalar < N:
        raise ValueError('invalid master scalar')
    return scalar, raw[32:]


def child(parent, data, index):
    secret, chain = parent
    raw = hmac.digest(chain, data + u32(index), 'sha512')
    tweak = int.from_bytes(raw[:32], 'big')
    derived = (secret + tweak) % N
    if tweak >= N or derived == 0:
        raise ValueError('invalid child at specified index')
    return derived, raw[32:]


def account_node(seed, coin, account):
    node = master(seed)
    for index in (84, coin, account):
        node = child(node, b'\x00' + scalar_bytes(node[0]), HARD + index)
    return node


def opening(seed, salt, coin, account, branch, indices):
    if len(seed) != 64 or len(salt) != 32 or not indices or branch not in (0, 1):
        raise ValueError('invalid private opening')
    if any(not 0 <= i < HARD for i in (account, coin, *indices)):
        raise ValueError('invalid path component')
    encoded = b''.join(u32(i) for i in (coin, account, branch, len(indices), *indices))
    return hashlib.sha512(DOMAIN + b'open\x00' + salt + seed + encoded).digest()


def weights(profile, payment, commitment, n_inputs, points):
    if len(payment) != 32 or len(commitment) != 64:
        raise ValueError('invalid transcript field width')
    header = DOMAIN + profile + b'\x00' + payment + commitment + u32(n_inputs)
    root = hashlib.sha512(header + b''.join(points)).digest()
    result = []
    for row in range(len(points)):
        counter = 0
        while True:
            raw = hashlib.sha256(DOMAIN + b'weight\x00' + root + u32(row) + u32(counter)).digest()
            value = int.from_bytes(raw, 'big')
            if 0 < value < N:
                result.append(value)
                break
            counter += 1
    return result


def evaluate(curve, seed, salt, payment, account, branch, indices, spending_keys, aux):
    coin = 1  # Fixed by this regtest profile.
    if len(indices) != len(spending_keys):
        raise ValueError('one spending key per input required')
    commitment = opening(seed, salt, coin, account, branch, indices)
    account_secret = account_node(seed, coin, account)
    private_muls = 0
    def private_point(scalar):
        nonlocal private_muls
        private_muls += 1
        return curve.generator(scalar)
    if aux is None:
        account_key = private_point(account_secret[0])
    else:
        if len(aux) != 66:
            raise ValueError('invalid auxiliary field length')
        account_key = aux[:33]
    branch_secret = child(account_secret, account_key, branch)
    branch_key = private_point(branch_secret[0]) if aux is None else aux[33:]
    secrets = [child(branch_secret, branch_key, i)[0] for i in indices]
    points = list(spending_keys)
    profile = b'terminal'
    if aux is not None:
        secrets = [account_secret[0], branch_secret[0]] + secrets
        points = [account_key, branch_key] + points
        profile = b'parents-and-terminal'
    start = time.thread_time_ns()
    coefficients = weights(profile, payment, commitment, len(indices), points)
    expected = curve.weighted_points(points, coefficients)
    public_ns = time.thread_time_ns() - start
    total = sum(k * d for k, d in zip(coefficients, secrets, strict=True)) % N
    return private_point(total) == expected, private_muls, public_ns


def fixture(curve, seed, account, branch, indices, replacement=None):
    node = account_node(seed, 1, account)
    account_key = curve.generator(node[0])
    if replacement == 'account':
        account_key = curve.generator((node[0] % (N - 1)) + 1)
    node = child(node, account_key, branch)
    branch_key = curve.generator(node[0])
    if replacement == 'branch':
        branch_key = curve.generator((node[0] % (N - 1)) + 1)
    keys = [curve.generator(child(node, branch_key, i)[0]) for i in indices]
    return account_key + branch_key, keys


def selftest(curve):
    seed = hashlib.sha512(b'SR1 public synthetic seed').digest()
    salt = hashlib.sha256(b'SR1 deterministic test salt').digest()
    payment = hashlib.sha256(b'sentinel for the externally computed payment digest').digest()
    account, branch = 7, 0
    def run(indices, keys, aux):
        return evaluate(curve, seed, salt, payment, account, branch, indices, keys, aux)
    for label, indices in [('one', [3]), ('sixteen', list(range(16))), ('sixty-four', list(range(64))), ('two-fifty-six', list(range(256))), ('repeated', [3, 1, 3])]:
        aux, keys = fixture(curve, seed, account, branch, indices)
        samples = {'terminal': [], 'folded': []}
        counts = {}
        for round_no in range(7):
            order = ('terminal', 'folded') if round_no % 2 else ('folded', 'terminal')
            for mode in order:
                accepted, muls, cpu = run(indices, keys, aux if mode == 'folded' else None)
                assert accepted and muls == (1 if mode == 'folded' else 3)
                counts[mode] = muls
                if round_no:
                    samples[mode].append(cpu)
        print(json.dumps({'panel': label, 'inputs': len(indices), 'auxiliary_bytes': len(aux), 'private_generator_calls': counts, 'public_prepare_cpu_ns': samples, 'median_public_prepare_us': {k: statistics.median(v) / 1000 for k, v in samples.items()}}), flush=True)
    indices = [3, 1, 3]
    for position in ('account', 'branch'):
        substituted_aux, consistent_descendants = fixture(curve, seed, account, branch, indices, position)
        assert not run(indices, consistent_descendants, substituted_aux)[0]
    aux, keys = fixture(curve, seed, account, branch, indices)
    assert not run(indices, [keys[1], keys[0], keys[2]], aux)[0]
    assert not run([3, 2, 3], keys, aux)[0]
    for bad in (aux[:-1], aux + b'\x00', b'\x00' + aux[1:], aux[:33] + b'\x02' + bytes([255]) * 32):
        try:
            run(indices, keys, bad)
        except ValueError:
            continue
        raise AssertionError('malformed auxiliary field accepted')
    print(json.dumps({'status': 'verified', 'consistent_descendant_substitutions_rejected': ['account', 'branch'], 'scope': 'cleartext relation and native public preparation; proof size, proof CPU, adaptive security and block validation remain open'}))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('selftest requires assertions enabled')
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with ExitStack() as lifetime:
        selftest(Curve(lifetime))
