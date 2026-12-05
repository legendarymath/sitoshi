'''Red-Team audit of the PQ signature-cache identity used in Turns 594 and 599.

A positive signature cache may skip native verification only when its key
fixes every input the verifier reads: algorithm, context, message, public
key and signature. Turn 599 keys ML-DSA-44 entries as
SHA256(domain || pk || msg || sig), with no length fields and no context.
Turn 594 length-prefixes pk and sig but not the message, and records the
empty context only in its domain string.

With real liboqs ML-DSA-44 signatures, this file counts checks that a cached
node accepts and a node without a cache rejects, for each key layout with and
without a width guard (canonical pk, msg and sig widths and an empty context
checked before lookup). SIT-BIP-0002 signs a fixed 32-byte digest with an
empty context, so neither benchmark is exploitable as written. The audit
records the invariant a production cache must keep if either width ever varies.
'''

import ctypes as c
import ctypes.util
import hashlib
import json
import os
import random
from pathlib import Path

import z3

PK, SK_ALLOC, SIG, MSG = 1312, 4096, 2420, 32
DOMAIN_599 = b'Sitoshi/bench/signature-cache/v1\x00ML-DSA-44\x00'
DOMAIN_594 = b'Sitoshi/bench/pure-empty-context/v1'
SCHEME_594 = 0
CTX = b'Sitoshi/SIT-BIP-0002'
SHIFTS = range(1, 9)
KEYS = 4
MUTATIONS = 200
VERIFY = 'python3 implementation/redteam/pq_signature_cache_identity_audit.py'

Byte = c.c_uint8
Buf = c.POINTER(Byte)
Size = c.c_size_t
Handle = c.c_void_p


def require(ok, message):
    if not ok:
        raise SystemExit('FAIL ' + message)


def load():
    path = os.environ.get('LIBOQS_PATH') or ctypes.util.find_library('oqs') or 'liboqs.so'
    lib = c.CDLL(path)
    table = {
        'OQS_init': (None, []),
        'OQS_version': (c.c_char_p, []),
        'OQS_SIG_new': (Handle, [c.c_char_p]),
        'OQS_SIG_free': (None, [Handle]),
        'OQS_SIG_keypair': (c.c_int, [Handle, Buf, Buf]),
        'OQS_SIG_sign': (c.c_int, [Handle, Buf, c.POINTER(Size), Buf, Size, Buf]),
        'OQS_SIG_verify': (c.c_int, [Handle, Buf, Size, Buf, Size, Buf]),
        'OQS_SIG_verify_with_ctx_str': (c.c_int, [Handle, Buf, Size, Buf, Size, Buf, Size, Buf]),
    }
    for name, (res, args) in table.items():
        fn = getattr(lib, name)
        fn.restype, fn.argtypes = res, args
    lib.OQS_init()
    return lib


def buf(data):
    return (Byte * len(data)).from_buffer_copy(data) if data else None


class MLDSA:
    def __init__(self, lib):
        self.lib = lib
        self.h = lib.OQS_SIG_new(b'ML-DSA-44')
        require(bool(self.h), 'ML-DSA-44 provider unavailable')

    def keypair(self):
        pk = (Byte * PK)()
        sk = (Byte * SK_ALLOC)()
        require(self.lib.OQS_SIG_keypair(self.h, pk, sk) == 0, 'keygen failed')
        return bytes(pk), sk

    def sign(self, sk, msg):
        out = (Byte * SIG)()
        n = Size(0)
        rc = self.lib.OQS_SIG_sign(self.h, out, c.byref(n), buf(msg), len(msg), sk)
        require(rc == 0, 'sign failed')
        require(n.value == SIG, 'unexpected signature width')
        return bytes(out)

    def verify(self, pk, msg, sig, ctx=b''):
        if len(pk) != PK:
            return False
        if ctx:
            rc = self.lib.OQS_SIG_verify_with_ctx_str(self.h, buf(msg), len(msg), buf(sig), len(sig),
                                                      buf(ctx), len(ctx), buf(pk))
        else:
            rc = self.lib.OQS_SIG_verify(self.h, buf(msg), len(msg), buf(sig), len(sig), buf(pk))
        return rc == 0


def le32(n):
    return n.to_bytes(4, 'little')


def token_599(pk, msg, sig, ctx):
    return hashlib.sha256(DOMAIN_599 + pk + msg + sig).digest()


def key_594(pk, msg, sig, ctx):
    return hashlib.sha256(DOMAIN_594 + bytes([SCHEME_594]) + msg + le32(len(pk)) + pk
                          + le32(len(sig)) + sig).digest()


def key_framed(pk, msg, sig, ctx):
    parts = [b'ML-DSA-44', ctx, msg, pk, sig]
    body = b''.join(le32(len(p)) + p for p in parts)
    return hashlib.sha256(b'Sitoshi/redteam/framed-cache/v1' + body).digest()


CONFIGS = {'turn599_token': token_599, 'turn594_key': key_594, 'framed_with_ctx': key_framed}
EXPECT = {
    ('turn599_token', False): (32, 4), ('turn599_token', True): (0, 0),
    ('turn594_key', False): (0, 4), ('turn594_key', True): (0, 0),
    ('framed_with_ctx', False): (0, 0), ('framed_with_ctx', True): (0, 0),
}


def cached_verdict(scheme, cache, keyfn, guarded, check):
    pk, msg, sig, ctx = check
    canonical = len(pk) == PK and len(msg) == MSG and len(sig) == SIG and ctx == b''
    if guarded and not canonical:
        return scheme.verify(pk, msg, sig, ctx), 'bypass'
    k = keyfn(pk, msg, sig, ctx)
    if k in cache:
        return True, 'hit'
    ok = scheme.verify(pk, msg, sig, ctx)
    if ok:
        cache.add(k)
    return ok, 'miss'


def run_cache(scheme, rng):
    fixtures = []
    for i in range(KEYS):
        pk, sk = scheme.keypair()
        msg = hashlib.sha256(b'sighash/' + bytes([i])).digest()
        sig = scheme.sign(sk, msg)
        require(scheme.verify(pk, msg, sig), 'genuine signature rejected')
        forged = []
        for k in SHIFTS:
            f = (pk, msg + sig[:k], sig[k:], b'')
            require(token_599(*f) == token_599(pk, msg, sig, b''), 'shift did not collide in token 599')
            forged.append(('shift%d' % k, f))
        forged.append(('context', (pk, msg, sig, CTX)))
        for name, f in forged:
            require(not scheme.verify(*f), 'forged check %s verified natively' % name)
        fixtures.append(((pk, msg, sig, b''), forged))
    table = []
    for cname, keyfn in CONFIGS.items():
        for guarded in (False, True):
            cache = set()
            shift_div = ctx_div = hits = 0
            for genuine, forged in fixtures:
                ok, how = cached_verdict(scheme, cache, keyfn, guarded, genuine)
                require(ok and how == 'miss', 'genuine admission must verify natively')
                ok, how = cached_verdict(scheme, cache, keyfn, guarded, genuine)
                require(ok and how == 'hit', 'genuine replay must hit the cache')
                hits += 1
                for name, f in forged:
                    ok, how = cached_verdict(scheme, cache, keyfn, guarded, f)
                    if ok != scheme.verify(*f):
                        if name == 'context':
                            ctx_div += 1
                        else:
                            shift_div += 1
            require((shift_div, ctx_div) == EXPECT[cname, guarded],
                    '%s guarded=%s gave %d/%d' % (cname, guarded, shift_div, ctx_div))
            table.append({'key': cname, 'width_guard': guarded, 'genuine_replay_hits': hits,
                          'divergent_shift': shift_div, 'divergent_context': ctx_div,
                          'forged_checks': KEYS * (len(SHIFTS) + 1)})
    pk, msg, sig, _ = fixtures[0][0]
    native_rejects = 0
    for t in range(MUTATIONS):
        parts = [bytearray(pk), bytearray(msg), bytearray(sig)]
        field = t % 3
        pos = rng.randrange(len(parts[field]))
        parts[field][pos] ^= 1 << rng.randrange(8)
        p, m, s = (bytes(x) for x in parts)
        require(token_599(p, m, s, b'') != token_599(pk, msg, sig, b''), 'fixed-width mutation kept token 599')
        require(key_594(p, m, s, b'') != key_594(pk, msg, sig, b''), 'fixed-width mutation kept key 594')
        native_rejects += not scheme.verify(p, m, s)
    return table, {'mutations': MUTATIONS, 'both_keys_changed': MUTATIONS, 'native_rejects': native_rejects}


def z3_lemmas():
    P, M, S = PK * 8, MSG * 8, SIG * 8
    out = []

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.set('timeout', 120000)
        solver.add(*constraints)
        r = str(solver.check())
        out.append({'name': name, 'expected': expected, 'result': r})
        require(r == expected, name + ' gave ' + r)

    p, m, s = z3.BitVec('p', P), z3.BitVec('m', M), z3.BitVec('s', S)
    p2, m2, s2 = z3.BitVec('p2', P), z3.BitVec('m2', M), z3.BitVec('s2', S)
    m3, s3 = z3.BitVec('m3', M + 8), z3.BitVec('s3', S - 8)
    check('fixed 1312/32/2420 widths: equal unframed streams with a different field', 'unsat',
          z3.Concat(p, m, s) == z3.Concat(p2, m2, s2), z3.Or(p != p2, m != m2, s != s2))
    check('33-byte message: unframed stream equals a 32-byte-message stream', 'sat',
          z3.Concat(p, m, s) == z3.Concat(p2, m3, s3))
    check('length-framed widths: equal streams across a one-byte shift', 'unsat',
          z3.Concat(z3.BitVecVal(MSG, 32), z3.BitVecVal(SIG, 32), p, m, s)
          == z3.Concat(z3.BitVecVal(MSG + 1, 32), z3.BitVecVal(SIG - 1, 32), p2, m3, s3))
    return out


def main():
    lib = load()
    scheme = MLDSA(lib)
    rng = random.Random(601)
    try:
        table, mutations = run_cache(scheme, rng)
    finally:
        lib.OQS_SIG_free(scheme.h)
    lemmas = z3_lemmas()
    div = {(r['key'], r['width_guard']): r['divergent_shift'] + r['divergent_context'] for r in table}
    forged_total = KEYS * (len(SHIFTS) + 1)
    verdict = ('Turn 599 token without guard: %d/%d forged checks accepted from cache; Turn 594 key: %d/%d '
               '(context only); width guard or framed key with context: 0. Not exploitable while SIT-BIP-0002 '
               'fixes a 32-byte digest and empty context.' % (div['turn599_token', False], forged_total,
                                                               div['turn594_key', False], forged_total))
    report = {
        'schema': 'sitoshi/redteam-pq-signature-cache-identity/1',
        'target': 'Turn 594 pq_mempool_block_verify_cache.cpp and Turn 599 pq_reference_cache_hash_prefix.py',
        'liboqs': lib.OQS_version().decode(),
        'cache_table': table,
        'fixed_width_mutations': mutations,
        'z3': lemmas,
        'verdict': verdict,
        'required_cache_rule': ('A node that skips native PQ verification on a cache hit must either derive the key '
                                'from a length-prefixed encoding of (alg_id, ctx, msg, pk, sig) or check canonical '
                                'pk/msg/sig widths and an empty context before lookup. A per-node random salt is '
                                'recommended, as in Bitcoin Core signature caches. A cache hit must never change a '
                                'validity verdict.'),
        'v0_4': 'unaffected: caches are node implementation, not R6.20 consensus text',
        'scope': 'ML-DSA-44 pure API, liboqs ctypes, synthetic 32-byte digests; forged widths are hypothetical inputs that SIT-BIP-0002 sighash cannot produce today.',
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Red-Team PQ cache identity audit: liboqs %s; %d ML-DSA-44 keys, %d forged checks; unguarded '
          'divergences 599=%d 594=%d framed=%d; guarded 0/0/0; %d fixed-width mutations changed both keys, '
          'native rejects %d/%d; Z3 %d/3' % (report['liboqs'], KEYS, forged_total, div['turn599_token', False],
                                            div['turn594_key', False], div['framed_with_ctx', False],
                                            MUTATIONS, mutations['native_rejects'], MUTATIONS, len(lemmas)))


if __name__ == '__main__':
    main()
