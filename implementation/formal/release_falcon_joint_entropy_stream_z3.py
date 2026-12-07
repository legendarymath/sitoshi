"""Compare two negotiated relay records for Falcon first-disclosure witness fields.

Run from any directory. The deterministic randomness is public fixture material.
It is installed only in the isolated fixture subprocess. No private keys are saved.
"""
import bisect
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SUITE = 'Falcon-padded-512'
N = 512
Q = 12289
M = 1 << 18
L = Q * M
LIMIT = 2047
COUNT = 256
MARK = '// release-falcon-joint-entropy-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def endpoints():
    # Fixed integer approximation to a Gaussian of width 165. Every allowed
    # signed coefficient receives at least one slot. No training on the corpus.
    unit = 1 << 40
    denominator = 2 * 165**2 * 64
    weights = []
    for v in range(-LIMIT, LIMIT + 1):
        w = unit * max(0, denominator - v*v) // denominator
        for _ in range(6):
            w = w*w // unit
        weights.append(w)
    mass = sum(weights)
    spare = M - len(weights)
    ends = [0]
    cumulative = 0
    for i, w in enumerate(weights, 1):
        cumulative += w
        ends.append(i + spare*cumulative//mass)
    require(ends[-1] == M and all(a < b for a, b in zip(ends, ends[1:])), 'CDF')
    return ends


CDF = endpoints()


def formal():
    # A normalized encoder input has quotient d in [k,256k) on division
    # by f and remainder r in [0,f). The emitted state substitutes r+c
    # for r in a radix-total digit. Check the inverse for every interval.
    proofs = {}
    for total in (Q, M):
        k = L // total
        f, c, r, d, x = z3.Ints('f c r d x')
        state = d*total + r + c
        statements = {
            'inverse_and_range': ([f >= 1, c >= 0, c+f <= total, r >= 0, r < f,
                                   d >= k, d < 256*k],
                                  z3.Or(state < L, state >= 256*L, state/total != d,
                                        state % total - c != r)),
            'spill_preserves_lower_bound': ([f >= 1, f <= total, x >= 256*k*f], x/256 < k*f),
            'entry_meets_lower_bound': ([f >= 1, f <= total, x >= L], x < k*f),
            'three_spills_suffice': ([f >= 1, x >= 0, x < 256*L], x/(256**3) >= 256*k*f),
        }
        for name, (assumptions, violation) in statements.items():
            solver = z3.Solver()
            solver.set(timeout=5000)
            solver.add(*assumptions, violation)
            result = solver.check()
            require(result == z3.unsat, f'{total} {name} {result}')
            proofs[f'{total}_{name}'] = str(result)
    # Keep a satisfiable control for the actual maximum normalized state.
    d, r = z3.Ints('edge_d edge_r')
    control = z3.Solver()
    control.add(d >= M, d < 256*M, r >= 0, r < Q, d*Q+r == 256*L-1)
    require(control.check() == z3.sat and 256*L <= 1 << 40, 'state-width control')
    proofs['largest_normalized_state'] = 'sat'
    return proofs


def unpack_fields(pk, sig):
    require(len(pk) == 897 and pk[0] == 9 and len(sig) == 666 and sig[0] == 0x39, 'suite headers')
    bits = ''.join(format(b, '08b') for b in pk[1:])
    key = [int(bits[i:i+14], 2) for i in range(0, len(bits), 14)]
    require(len(key) == N and max(key) < Q, 'key coefficient')
    bits = ''.join(format(b, '08b') for b in sig[41:])
    pos = 0
    response = []
    for _ in range(N):
        require(pos+8 <= len(bits), 'short coefficient')
        low = int(bits[pos:pos+8], 2)
        start = pos+8
        end = bits.find('1', start, start+16)
        require(end >= 0, 'unary quotient')
        magnitude = (low & 127) + 128*(end-start)
        require(low < 128 or magnitude != 0, 'negative zero')
        response.append(-magnitude if low >= 128 else magnitude)
        pos = end+1
    require('1' not in bits[pos:], 'signature padding')
    return key, response, sig[1:41], (pos+7)//8


def pack_fields(key, response, nonce):
    kb = ''.join(format(v, '014b') for v in key)
    pk = bytes([9]) + int(kb, 2).to_bytes(896, 'big')
    parts = []
    for v in response:
        low = (128 if v < 0 else 0) | (abs(v) & 127)
        parts.append(format(low, '08b') + '0'*(abs(v)//128) + '1')
    bits = ''.join(parts)
    require(len(bits) <= 625*8, 'reconstructed signature exceeds suite width')
    bits += '0'*(-len(bits) % 8)
    body = int(bits, 2).to_bytes(len(bits)//8, 'big')
    return pk, bytes([0x39])+nonce+body.ljust(625, b'\x00')


def joint(key, response, nonce):
    spilled = bytearray()
    state = L

    def put(state, total, start, freq):
        threshold = 256*(L//total)*freq
        while state >= threshold:
            spilled.append(state & 255)
            state >>= 8
        quotient, remainder = divmod(state, freq)
        return quotient*total + remainder + start

    for v in reversed(response):
        i = v + LIMIT
        state = put(state, M, CDF[i], CDF[i+1]-CDF[i])
    for v in reversed(key):
        state = put(state, Q, v, 1)
    return bytes([2])+nonce+state.to_bytes(5, 'big')+spilled[::-1]


def decode(record):
    require(46 <= len(record) <= 46+6*N and record[0] == 2, 'joint record header or length')
    state = int.from_bytes(record[41:46], 'big')
    require(L <= state < 256*L, 'initial state')
    pos = 46
    key = []
    response = []
    for symbols, total in ((key, Q), (response, M)):
        for _ in range(N):
            quotient, slot = divmod(state, total)
            if total == Q:
                symbols.append(slot)
                state = quotient
            else:
                i = bisect.bisect_right(CDF, slot)-1
                symbols.append(i-LIMIT)
                state = quotient*(CDF[i+1]-CDF[i]) + slot-CDF[i]
            while state < L:
                require(pos < len(record), 'short normalization stream')
                state = 256*state + record[pos]
                pos += 1
    require(pos == len(record) and state == L, 'terminal state or trailing data')
    return pack_fields(key, response, record[1:41])


def control_record(key, nonce, sig, used):
    rank = 0
    for digit in key:
        rank = rank*Q+digit
    return bytes([1])+nonce+rank.to_bytes(870, 'big')+sig[41:41+used]


def decode_control(record):
    require(911 < len(record) <= 1536 and record[0] == 1, 'control frame')
    rank = int.from_bytes(record[41:911], 'big')
    digits = []
    for _ in range(N):
        rank, v = divmod(rank, Q)
        digits.append(v)
    require(rank == 0, 'control rank')
    keybits = ''.join(format(v, '014b') for v in reversed(digits))
    pk = bytes([9])+int(keybits, 2).to_bytes(896, 'big')
    sig = bytes([0x39])+record[1:41]+record[911:].ljust(625, b'\x00')
    return pk, sig


def vector(*items):
    result = bytearray([len(items)])
    for item in items:
        size = len(item)
        require(size <= 65535, 'fixture vector limit')
        result.extend(bytes([size]) if size < 253 else b'\xfd'+size.to_bytes(2, 'little'))
        result.extend(item)
    return bytes(result)


def fixtures():
    # Resolve the library the Python binding actually loaded. All signatures
    # use the normal liboqs entry points with a dedicated public test RNG.
    with oqs.Signature(SUITE):
        pass
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        path = line.split()[-1]
        if path.startswith('/') and Path(path).name.startswith('liboqs.so'):
            paths.add(path)
    require(len(paths) == 1, 'expected one mapped liboqs shared library')
    lib = ctypes.CDLL(paths.pop())
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    calls = 0

    @callback_type
    def public_bytes(dest, size):
        nonlocal calls
        try:
            domain = b'Sitoshi/FalconJoint/PublicFixture/v1'+calls.to_bytes(8, 'big')
            calls += 1
            ctypes.memmove(dest, hashlib.shake_256(domain).digest(size), size)
        except BaseException:
            os._exit(2)

    lib.OQS_randombytes_custom_algorithm(public_bytes)
    rows = []
    for i in range(COUNT):
        msg = hashlib.sha256(b'Sitoshi/FalconJoint/Payment/v1'+i.to_bytes(4, 'big')).digest()
        with oqs.Signature(SUITE) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        rows.append([msg.hex(), pk.hex(), sig.hex()])
    require(calls > 0, 'public fixture RNG was unused')
    print('FIXTURES '+json.dumps(rows, separators=(',', ':')))


def read_fixtures():
    result = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--fixtures'],
                            capture_output=True, text=True, timeout=90)
    require(result.returncode == 0, result.stderr[-1500:])
    lines = [v[9:] for v in result.stdout.splitlines() if v.startswith('FIXTURES ')]
    require(len(lines) == 1, 'missing fixture output')
    return json.loads(lines[0])


def measure(rows):
    sizes = dict(canonical=0, control=0, joint=0)
    deltas = []
    keys = set()
    digest = hashlib.sha256()
    with oqs.Signature(SUITE) as verifier:
        for mh, ph, sh in rows:
            msg, pk, sig = map(bytes.fromhex, (mh, ph, sh))
            key, response, nonce, used = unpack_fields(pk, sig)
            record = joint(key, response, nonce)
            control = control_record(key, nonce, sig, used)
            restored_pk, restored_sig = decode(record)
            require((restored_pk, restored_sig) == (pk, sig) == decode_control(control), 'field mismatch')
            require(verifier.verify(msg, restored_sig, restored_pk), 'payment verification')
            changed = bytes([msg[0] ^ 1])+msg[1:]
            require(not verifier.verify(changed, restored_sig, restored_pk), 'message binding')
            canonical = vector(pk, sig)
            require(vector(restored_pk, restored_sig) == canonical, 'reconstructed witness vector')
            digest.update(msg+canonical)
            keys.add(pk)
            a, b = len(vector(control)), len(vector(record))
            sizes['canonical'] += len(canonical)
            sizes['control'] += a
            sizes['joint'] += b
            deltas.append(a-b)
    require(len(rows) == len(keys) == COUNT, 'distinct corpus')
    for invalid in (record[:-1], record+b'\x00', record[:41]+bytes(5)+record[46:]):
        try:
            decode(invalid)
        except ValueError:
            continue
        raise ValueError('invalid stream accepted')
    return dict(bytes=sizes, control_minus_joint_B=sum(deltas), min_delta_B=min(deltas),
                max_delta_B=max(deltas), joint_smaller=sum(d > 0 for d in deltas),
                joint_equal=sum(d == 0 for d in deltas), signed_payments=COUNT,
                corpus_sha256=digest.hexdigest())


def archive(metrics):
    original = DRAFT.read_bytes()
    sizes = metrics['bytes']
    delta = metrics['control_minus_joint_B']
    direction = 'saved' if delta >= 0 else 'added'
    section = (f'{MARK}\n== Falcon first-disclosure relay with a joint entropy stream\n\n'
               f'Across {COUNT} independently keyed Falcon-padded-512 payments, the canonical '
               f'two-field witness vectors occupied {sizes["canonical"]:,} bytes. A relay record '
               f'with a fixed-radix key and the unpadded signature body occupied {sizes["control"]:,} '
               f'bytes in total. The joint stream occupied {sizes["joint"]:,} bytes and {direction} '
               f'{abs(delta):,} bytes against that control. Both relay totals include the format byte, '
               f'item count and CompactSize length for every payment.\n\n'
               f'Both decoders restored all {COUNT} original field pairs byte for byte. '
               f'Liboqs verified every restored signature on its payment digest. Z3 checked the '
               f'inverse digit step and normalization bounds for both coding alphabets. The '
               f'40-bit bound applies to the normalized entropy state. This experiment measures '
               f'serialized relay fields. Block weight, CPU pricing, transport integration and '
               f'physical signer behavior are outside its scope.\n'
               f'// corpus-sha256 {metrics["corpus_sha256"]}\n// end release-falcon-joint-entropy-v1\n')
    insert = section.encode()
    if MARK.encode() in original:
        require(insert in original.replace(b'\r\n', b'\n'), 'archived receipt differs from replay')
        return 'reproduced'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='joint_entropy_', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
        f.write(original.rstrip(b'\r\n')+b'\n\n'+insert)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'check.pdf')],
                           cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'draft changed during compilation')
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v1.3 digest')
    proofs = formal()
    rows = read_fixtures()
    require(rows == read_fixtures(), 'fresh process did not reproduce signed corpus')
    result = measure(rows)
    result.update(proofs=proofs, z3=z3.get_version_string(), public_v13_sha256=PUBLIC_HASH,
                  table_sha256=sha(b''.join(v.to_bytes(4, 'big') for v in CDF)),
                  scope='Negotiated relay of two signed fields. Byte comparison only.')
    result['draft'] = archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--fixtures']:
        fixtures()
    else:
        main()
