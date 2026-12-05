"""Check the native pure signing API used for a fixed-width wallet digest.

The ordinary liboqs API and the explicit empty-context API must interoperate
in both directions. Nonempty contexts exercise the provider interface only.
The fixture uses a synthetic digest and ephemeral keys. It does not implement
transaction sighash construction or prescribe a Bitcoin signing context.
"""

import ctypes as c
import ctypes.util
import hashlib
import json
import os


Byte = c.c_uint8
Buffer = c.POINTER(Byte)
Size = c.c_size_t
Handle = c.c_void_p
PROFILES = (
    (('ML-DSA-44',), 1312, 2560, 2420),
    (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 32, 64, 7856),
)


def load_library():
    path = os.environ.get('LIBOQS_PATH') or ctypes.util.find_library('oqs') or 'liboqs.so'
    lib = c.CDLL(path)
    signatures = {
        'OQS_init': (None, []),
        'OQS_version': (c.c_char_p, []),
        'OQS_SIG_alg_count': (c.c_int, []),
        'OQS_SIG_alg_identifier': (c.c_char_p, [Size]),
        'OQS_SIG_alg_is_enabled': (c.c_int, [c.c_char_p]),
        'OQS_SIG_new': (Handle, [c.c_char_p]),
        'OQS_SIG_free': (None, [Handle]),
        'OQS_SIG_keypair': (c.c_int, [Handle, Buffer, Buffer]),
        'OQS_SIG_sign': (c.c_int, [Handle, Buffer, c.POINTER(Size), Buffer, Size, Buffer]),
        'OQS_SIG_sign_with_ctx_str': (c.c_int, [Handle, Buffer, c.POINTER(Size), Buffer, Size, Buffer, Size, Buffer]),
        'OQS_SIG_verify': (c.c_int, [Handle, Buffer, Size, Buffer, Size, Buffer]),
        'OQS_SIG_verify_with_ctx_str': (c.c_int, [Handle, Buffer, Size, Buffer, Size, Buffer, Size, Buffer]),
    }
    for name, (restype, argtypes) in signatures.items():
        function = getattr(lib, name)
        function.restype, function.argtypes = restype, argtypes
    lib.OQS_init()
    return lib


def buf(data):
    return (Byte * len(data)).from_buffer_copy(data) if data else None


def enabled_name(lib, aliases):
    def normalized(value):
        return ''.join(ch for ch in value.lower() if ch.isalnum())

    allowed = {normalized(name) for name in aliases}
    for index in range(lib.OQS_SIG_alg_count()):
        name = lib.OQS_SIG_alg_identifier(index)
        if name and normalized(name.decode()) in allowed and lib.OQS_SIG_alg_is_enabled(name):
            return name
    raise RuntimeError('Required native pure provider unavailable: ' + ', '.join(aliases))


def check_profile(lib, profile, msg):
    aliases, pk_bytes, sk_bytes, sig_bytes = profile
    name = enabled_name(lib, aliases)
    handle = lib.OQS_SIG_new(name)
    if not handle:
        raise RuntimeError('OQS_SIG_new failed for ' + name.decode())
    pk, sk = (Byte * pk_bytes)(), (Byte * sk_bytes)()
    rows = []

    def record(case, passed):
        rows.append({'case': case, 'passed': bool(passed)})

    def sign(context):
        # None selects the ordinary API. b'' selects the explicit context API.
        out, used = (Byte * sig_bytes)(), Size()
        args = (handle, out, c.byref(used), buf(msg), len(msg))
        if context is None:
            rc = lib.OQS_SIG_sign(*args, sk)
        else:
            rc = lib.OQS_SIG_sign_with_ctx_str(*args, buf(context), len(context), sk)
        if rc != 0:
            return None
        if used.value != sig_bytes:
            raise RuntimeError(f'{name.decode()} returned signature length {used.value}')
        return bytes(out)

    def verifies(message, signature, context):
        args = (handle, buf(message), len(message), buf(signature), len(signature))
        if context is None:
            return lib.OQS_SIG_verify(*args, pk) == 0
        return lib.OQS_SIG_verify_with_ctx_str(*args, buf(context), len(context), pk) == 0

    try:
        if lib.OQS_SIG_keypair(handle, pk, sk) != 0:
            raise RuntimeError('Key generation failed for ' + name.decode())
        ordinary = sign(None)
        if ordinary is None:
            raise RuntimeError('Ordinary signing failed for ' + name.decode())
        record('ordinary signature verifies with explicit empty context', verifies(msg, ordinary, b''))
        changed_msg = msg[:-1] + bytes([msg[-1] ^ 1])
        for label, context in [('empty', b''), ('single NUL', b'\x00'), ('255 binary bytes', bytes(range(255)))]:
            signature = sign(context)
            if signature is None:
                record(label + ' signing', False)
                continue
            record(label + ' round trip', verifies(msg, signature, context))
            record(label + ' changed digest rejected', not verifies(changed_msg, signature, context))
            if not context:
                record('explicit empty signature verifies with ordinary API', verifies(msg, signature, None))
                record('empty and single NUL are distinct', not verifies(msg, signature, b'\x00'))
                continue
            adjacent = context[:-1] + bytes([context[-1] ^ 1])
            record(label + ' changed final context byte rejected', not verifies(msg, signature, adjacent))
            record(label + ' truncated context rejected', not verifies(msg, signature, context[:-1]))
            record(label + ' ordinary verification rejected', not verifies(msg, signature, None))
            framed = b'\x00' + bytes([len(context)]) + context + msg
            record(label + ' caller-preframed message rejected by ordinary pure API', not verifies(framed, signature, None))
        record('explicit signing API rejects a 256-byte context', sign(bytes(range(256))) is None)
        return {'provider': name.decode(), 'signature_bytes': sig_bytes, 'checks': rows}
    finally:
        c.memset(sk, 0, sk_bytes)
        lib.OQS_SIG_free(handle)


def main():
    lib = load_library()
    digest = hashlib.sha256(b'Sitoshi wallet pure-signature context boundary fixture').digest()
    results = [check_profile(lib, profile, digest) for profile in PROFILES]
    passed = all(row['passed'] for result in results for row in result['checks'])
    print(json.dumps({'liboqs': lib.OQS_version().decode(), 'fixture_digest_hex': digest.hex(),
                      'profiles': results, 'passed': passed}, sort_keys=True))
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
