"""Verify a word-sized full-domain Falcon relay codec and archive its receipt.

Input is the 512 canonical public coefficients. This evaluates an alternative
negotiated relay encoding. It does not change Falcon signing or consensus.
Run from the repository root with the RunPod Python environment.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
F6 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f6_ovis_raise_q31_merge.py'
F6_SHA = '5eee899240df5c795ab19762994a360d84e059d64fa2c4266eb049a4f124d009'
Q, N = 12289, 512
SUITE = 'Falcon-padded-512'
TAG = '// release-falcon-word-codec-v1'


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def schedule():
    # Pair digits in radix r. Emit whole low bytes until the quotient
    # alphabet fits in 31 bits. The rounded-up final bucket can be partial.
    rows = []
    radix, count, offset = Q, N, 0
    while count > 1:
        span = radix * radix
        emitted, scale = 0, 1
        while (span + scale - 1) // scale > 2**31:
            emitted += 1
            scale *= 256
        count //= 2
        rows.append((radix, emitted, offset))
        offset += count * emitted
        radix = (span + scale - 1) // scale
    tail = ((radix - 1).bit_length() + 7) // 8
    return rows, radix, tail, offset + tail


C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
struct level { uint32_t radix; unsigned bytes; size_t offset; };
static const struct level levels[9] = { @ROWS@ };
enum { body = @BODY@, tail = @TAIL@ };
static const uint32_t root_radix = @ROOT@U;

static void put_le(uint8_t *out, uint64_t value, unsigned bytes) {
    for (unsigned i = 0; i < bytes; ++i) {
        out[i] = (uint8_t)value;
        value >>= 8;
    }
}
static uint64_t get_le(const uint8_t *in, unsigned bytes) {
    uint64_t value = 0;
    while (bytes > 0) value = (value << 8) | in[--bytes];
    return value;
}
int pack(const uint16_t *digits, uint8_t *out, size_t len) {
    uint32_t work[512];
    if (len != body) return 0;
    for (unsigned i = 0; i < 512; ++i) {
        if (digits[i] >= 12289) return 0;
        work[i] = digits[i];
    }
    unsigned pairs = 256;
    for (unsigned j = 0; j < 9; ++j, pairs /= 2) {
        const struct level s = levels[j];
        for (unsigned i = 0; i < pairs; ++i) {
            uint64_t value = work[2*i] + (uint64_t)s.radix * work[2*i+1];
            put_le(out + s.offset + i*s.bytes, value, s.bytes);
            work[i] = (uint32_t)(value >> (8*s.bytes));
        }
    }
    put_le(out + body - tail, work[0], tail);
    return 1;
}
int unpack(const uint8_t *in, size_t len, uint16_t *digits) {
    uint32_t work[512];
    if (len != body) return 0;
    uint64_t root = get_le(in + body - tail, tail);
    if (root >= root_radix) return 0;
    work[0] = (uint32_t)root;
    unsigned pairs = 1;
    for (int j = 8; j >= 0; --j, pairs *= 2) {
        const struct level s = levels[j];
        for (unsigned k = pairs; k > 0; --k) {
            unsigned i = k - 1;
            uint64_t low = get_le(in + s.offset + i*s.bytes, s.bytes);
            uint64_t value = ((uint64_t)work[i] << (8*s.bytes)) | low;
            if (value >= (uint64_t)s.radix * s.radix) return 0;
            work[2*i+1] = (uint32_t)(value / s.radix);
            work[2*i] = (uint32_t)(value % s.radix);
        }
    }
    for (unsigned i = 0; i < 512; ++i) digits[i] = (uint16_t)work[i];
    return 1;
}
'''


def native(tmp, rows, root, tail, size):
    literals = ', '.join('{%dU,%d,%d}' % row for row in rows)
    source = C_SOURCE.replace('@ROWS@', literals).replace('@BODY@', str(size)).replace('@TAIL@', str(tail)).replace('@ROOT@', str(root))
    path = tmp / 'codec.c'
    path.write_text(source, encoding='ascii')
    binary = tmp / 'codec.so'
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(path), '-o', str(binary)], check=True)
    lib = ct.CDLL(str(binary))
    u8, u16 = ct.POINTER(ct.c_uint8), ct.POINTER(ct.c_uint16)
    lib.pack.argtypes = [u16, u8, ct.c_size_t]
    lib.unpack.argtypes = [u8, ct.c_size_t, u16]
    lib.pack.restype = lib.unpack.restype = ct.c_int
    return lib


def formal(rows, size):
    # Each wire pair (hi, lo) reconstructs one value. A valid value has a
    # unique radix-r digit pair. Check both decompositions at every level.
    a, b, c, d, h, k, lo, low2 = z3.Ints('a b c d h k lo low2')
    proofs = []
    for radix, emitted, _ in rows:
        scale = 256**emitted
        upper = (radix**2 + scale - 1) // scale
        require(radix <= 2**31 and upper <= 2**31 and emitted <= 4 and upper * scale <= 2**64, 'native arithmetic range')
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(a >= 0, a < radix, c >= 0, c < radix, b >= 0, b < radix, d >= 0, d < radix)
        solver.add(a + radix*b == c + radix*d, z3.Or(a != c, b != d))
        require(solver.check() == z3.unsat, ('digit uniqueness', radix))
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(lo >= 0, lo < scale, low2 >= 0, low2 < scale)
        solver.add(h*scale + lo == k*scale + low2, z3.Or(h != k, lo != low2))
        require(solver.check() == z3.unsat, ('wire uniqueness', radix))
        proofs.append({'radix': radix, 'low_bytes': emitted, 'digit_collision': 'unsat', 'wire_collision': 'unsat'})
    require(size == 870 and 256**(size-1) < Q**N <= 256**size, 'full coefficient-domain fixed-length capacity')
    return proofs


def reference_layer(digits, rows, tail):
    wire = bytearray()
    for radix, emitted, _ in rows:
        parents = []
        scale = 256**emitted
        for a, b in zip(digits[::2], digits[1::2]):
            hi, lo = divmod(a + radix*b, scale)
            wire.extend(lo.to_bytes(emitted, 'little'))
            parents.append(hi)
        digits = parents
    require(len(digits) == 1, 'reference root')
    return bytes(wire) + digits[0].to_bytes(tail, 'little')


def canonical_key(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(896, 'big')


def exercise(lib, rows, root, tail, size):
    Digits, Body = ct.c_uint16 * N, ct.c_uint8 * size
    recovered = Digits()

    def check(digits):
        src, wire = Digits(*digits), Body()
        require(lib.pack(src, wire, size) == 1, 'pack rejected coefficients')
        require(bytes(wire) == reference_layer(digits, rows, tail), 'independent wire mismatch')
        require(lib.unpack(wire, size, recovered) == 1 and list(recovered) == digits, 'native round trip')
        return wire

    for panel in ([0]*N, [Q-1]*N, [0, Q-1]*(N//2)):
        check(panel)
    require(lib.pack(Digits(Q, *([0]*(N-1))), Body(), size) == 0, 'invalid input digit')
    require(all(lib.unpack(Body(), length, recovered) == 0 for length in (size-1, size+1)), 'strict length')
    require(lib.unpack(Body.from_buffer_copy(bytes(size-tail) + root.to_bytes(tail, 'little')), size, recovered) == 0, 'invalid root accepted')
    holes = 0
    for j, (radix, emitted, offset) in enumerate(rows):
        scale = 256**emitted
        hi, lo = divmod(radix**2, scale)
        if lo == 0:
            continue
        # The upper layers validly encode the last quotient. Set its low
        # bytes to the very first excluded value in the partial bucket.
        pairs = N >> (j+1)
        wire = bytearray(offset + pairs*emitted)
        wire[offset:offset+emitted] = lo.to_bytes(emitted, 'little')
        wire.extend(reference_layer([hi] + [0]*(pairs-1), rows[j+1:], tail))
        require(len(wire) == size and lib.unpack(Body.from_buffer_copy(wire), size, recovered) == 0, ('partial bucket accepted', j))
        holes += 1
    require(holes > 0, 'missing partial-bucket controls')

    bodies, keys = [], set()
    with oqs.Signature(SUITE) as signer:
        for i in range(256):
            key = signer.generate_keypair()
            require(len(key) == 897 and key[0] == 9, 'unexpected Falcon public-key encoding')
            keys.add(bytes(key))
            msg = hashlib.sha256(b'Sitoshi/Falcon/word-codec/v1' + i.to_bytes(4, 'big')).digest()
            signature = signer.sign(msg)
            require(len(signature) == 666, 'unexpected padded signature size')
            integer = int.from_bytes(key[1:], 'big')
            digits = [(integer >> (14*j)) & 16383 for j in reversed(range(N))]
            wire = check(digits)
            restored = canonical_key(recovered)
            require(restored == key and signer.verify(msg, signature, restored), 'restored payment key')
            require(not signer.verify(bytes([msg[0] ^ 1]) + msg[1:], signature, restored), 'changed payment verified')
            bodies.append(wire)
    require(len(keys) == len(bodies) == 256, 'independent key count')
    samples = []
    for _ in range(9):
        start = time.thread_time_ns()
        accepted = sum(lib.unpack(wire, size, recovered) for wire in bodies)
        samples.append(time.thread_time_ns() - start)
        require(accepted == len(bodies), 'timed decode')
    return holes, samples


def archive(tmp, section):
    original = DRAFT.read_bytes()
    marker = TAG.encode('ascii')
    require(original.count(marker) <= 1, 'duplicate archive section')
    if marker in original:
        require(section.encode('utf-8') in original, 'existing archive section differs')
        return 'already present'
    fd, name = tempfile.mkstemp(dir=DRAFT.parent, prefix='release_falcon_word_', suffix='.typ')
    candidate = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(original + b'\n\n' + section.encode('utf-8') + b'\n')
        shutil.copymode(DRAFT, candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'draft-check.pdf')], check=True)
        require(digest(PUBLIC) == PUBLIC_SHA and DRAFT.read_bytes() == original, 'release or draft changed during verification')
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    require(digest(PUBLIC) == PUBLIC_SHA and digest(F6) == F6_SHA, 'archived artifact hash mismatch')
    import sys
    replay = subprocess.run([sys.executable, str(F6)], cwd=ROOT, capture_output=True, text=True, timeout=60)
    f6_line = next((s for s in replay.stdout.splitlines() if s.startswith('PASS:') and 'F6_TABLE_RECOVERED' in s), '')
    require(replay.returncode == 0 and '19/19' in f6_line and 'f4dc88111a1dd538' in f6_line, 'F6 arithmetic replay: ' + replay.stderr[-600:])
    rows, root, tail, size = schedule()
    proofs = formal(rows, size)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='release_falcon_words_') as name:
        tmp = Path(name)
        holes, samples = exercise(native(tmp, rows, root, tail, size), rows, root, tail, size)
        section = TAG + '\n== Falcon public-key relay with 64-bit arithmetic\n\nThe reference encoder pairs adjacent Falcon coefficients and emits low bytes at nine successive levels. Its fixed body occupies 870 bytes. A fixed-length injection over all 512 coefficients in the range 0 through 12,288 needs at least 870 bytes. Adding a one-byte format tag gives 871 bytes per disclosed key, saving 26 bytes against the canonical 897-byte key. The bound covers the full coefficient domain. It makes no assumption about the distribution of generated keys.\n\nThe RunPod gate compared the native body with a separate arbitrary-precision encoder. All 256 independently generated public keys were restored byte for byte and verified their original payment signatures. All 256 changed payment digests were rejected. Z3 excluded both digit-pair and wire-split collisions at all nine levels. The C decoder also rejected the first excluded value at each of the ' + str(holes) + ' partial-bucket levels. This alternative relay encoding requires peer agreement. Witness serialization and charged weight keep their existing definitions.\n\nAt Turn 2356 the 12-row SIT-BIP-0002 candidate still had an open timing veto. F7 reported drift for OV-Is and both QRUOV-q31 profiles, with minimum anchor-relative coverage 0.7372 on one host. The deterministic F6 table replay passed 19 of 19 checks. Independent CPU measurements and Red-Team timing closure remain outstanding as of that turn.\n'
        draft_status = archive(tmp, section)
    print(json.dumps({'status': 'PASS', 'algorithm': SUITE, 'body_B': size, 'with_one_format_tag_B': size+1, 'canonical_key_B': 897, 'distinct_keys_verified': 256, 'changed_payment_rejections': 256, 'partial_bucket_rejections': holes, 'proofs': proofs, 'z3': z3.get_version_string(), 'cpu': cpu, 'decode_batch_thread_ns': samples, 'median_decode_ns_per_key': statistics.median(samples)/256, 'timing_scope': 'Public body to coefficient array, including Python loop and ctypes calls. Excludes canonical serialization, signing and signature verification.', 'F6_arithmetic_replay': f6_line, 'public_v13_sha256': PUBLIC_SHA, 'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()
