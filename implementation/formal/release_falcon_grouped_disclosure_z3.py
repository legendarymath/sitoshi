"""Check a fixed-length Falcon-512 disclosure codec and time native decode plus verify.

The experimental item is a transport representation of an ordinary public key.
Run from the repository root. --archive records a successful run in the private draft.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs
import z3


Q = 12289
ORDINARY = 897
GROUPED = 871
TAG = 0xa1
ALGORITHM = 'Falcon-padded-512'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
ORIGINAL = Path('specs/drafts/sit_bip_0002_r6_26_rho_envelope_freeze.py')
MARKER = '// release-falcon-grouped-disclosure-c14-v1'


NATIVE = r'''
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <oqs/oqs.h>

namespace {
using Byte = uint8_t;
using Rank = std::array<uint32_t, 8>;
constexpr unsigned q = 12289;

// Rank fields run least-significant bit first across byte boundaries. Falcon's
// ordinary 14-bit coefficients run most-significant bit first within bytes.
unsigned read_le(const Byte *p, unsigned pos, unsigned n) {
    unsigned value = 0;
    for (unsigned i = 0; i < n; ++i)
        value |= unsigned((p[(pos+i)/8] >> ((pos+i)%8)) & 1u) << i;
    return value;
}

bool decode(const Byte *wire, size_t size, Byte *out) {
    if (size != 871 || wire[0] != 0xa1 || (wire[870] & 0xc0)) return false;
    Byte ordinary[897] = {9};
    const Byte *payload = wire + 1;
    unsigned pos = 0, dst = 1, pending = 0;
    uint32_t buffer = 0;
    for (unsigned group = 0; group < 31; ++group) {
        const unsigned count = group < 30 ? 17 : 2;
        const unsigned width = group < 30 ? 231 : 28;
        Rank rank{};
        for (unsigned i = 0; i < width; i += 8) {
            const unsigned n = width-i < 8 ? width-i : 8;
            rank[i/32] |= uint32_t(read_le(payload, pos+i, n)) << (i%32);
        }
        pos += width;
        unsigned limbs = (width+31)/32;
        for (unsigned i = 0; i < count; ++i) {
            uint64_t rem = 0;
            for (unsigned j = limbs; j > 0; --j) {
                const uint64_t word = (rem << 32) | rank[j-1];
                rank[j-1] = uint32_t(word/q);
                rem = word%q;
            }
            while (limbs && !rank[limbs-1]) --limbs;
            buffer = (buffer << 14) | uint32_t(rem);
            pending += 14;
            while (pending >= 8) {
                pending -= 8;
                ordinary[dst++] = Byte(buffer >> pending);
            }
        }
        if (limbs) return false;
    }
    if (pos != 6958 || dst != 897 || pending) return false;
    std::memcpy(out, ordinary, sizeof ordinary);
    return true;
}
}
extern "C" int unpack(const uint8_t *wire, size_t len, uint8_t *out) {
    return decode(wire, len, out);
}
extern "C" OQS_SIG *make_verifier() { return OQS_SIG_new("Falcon-padded-512"); }
extern "C" void drop_verifier(OQS_SIG *v) { OQS_SIG_free(v); }
extern "C" const char *oqs_version() { return OQS_version(); }
extern "C" int verify_panel(const OQS_SIG *v, const uint8_t *keys, int packed,
                            const uint8_t *msgs, const uint8_t *sigs,
                            unsigned payments) {
    if (!v || (payments != 1 && payments != 4) ||
        v->length_public_key != 897 || v->length_signature != 666) return -1;
    int verified = 0;
    for (unsigned k = 0; k < 32; ++k) {
        uint8_t restored[897];
        const uint8_t *pk = keys + k*(packed ? 871 : 897);
        if (packed) {
            if (!decode(pk, 871, restored)) return -1;
            pk = restored;
        }
        for (unsigned p = 0; p < payments; ++p) {
            const unsigned at = 4*k+p;
            verified += OQS_SIG_verify(v, msgs+32*at, 32, sigs+666*at, 666, pk) == OQS_SUCCESS;
        }
    }
    return verified;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def reference_encode(key):
    require(len(key) == ORDINARY and key[0] == 9, 'ordinary Falcon key framing')
    body = int.from_bytes(key[1:], 'big')
    digits = [(body >> (14 * (511-i))) & 16383 for i in range(512)]
    require(max(digits) < Q, 'ordinary coefficient out of range')
    bits = 0
    pos = 0
    for start in range(0, 512, 17):
        group = digits[start:start+17]
        rank = 0
        for digit in reversed(group):
            rank = rank * Q + digit
        bits |= rank << pos
        pos += (Q ** len(group) - 1).bit_length()
    require(pos == 6958, 'unexpected field widths')
    return bytes([TAG]) + bits.to_bytes(870, 'little')


def arithmetic():
    require(256**869 < Q**512 <= 256**870, 'fixed-length alphabet bound')
    rem, limb, quotient, digit = z3.Ints('rem limb quotient digit')
    base = 1 << 32
    word = rem*base + limb
    domain = z3.And(rem >= 0, rem < Q, limb >= 0, limb < base)
    division = z3.And(word == Q*quotient + digit, digit >= 0, digit < Q)
    checks = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*conditions)
        result = solver.check()
        require(result == expected, name + ' returned ' + str(result))
        checks[name] = str(result)

    check('native_long_division_bounds', z3.unsat, domain, division,
          z3.Or(word >= 2**64, quotient < 0, quotient >= base))
    check('largest_limb_control', z3.sat, domain, division, quotient == base-1, digit == Q-1)
    for count, width in [(17, 231), (2, 28)]:
        top, low = z3.Ints('top low')
        legal = z3.And(top >= 0, top < Q, low >= 0, low < Q**(count-1))
        rank = top*Q**(count-1) + low
        check('rank_fits_' + str(count), z3.unsat, legal, rank >= 2**width)
        check('one_fewer_bit_' + str(count), z3.sat, legal, rank >= 2**(width-1))
    return checks


def build(tmp):
    source = tmp / 'grouped.cpp'
    lib = tmp / 'grouped.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++14', '-O3', '-fPIC', '-shared', str(source),
                    '-o', str(lib), '-I/usr/local/include', '-L/usr/local/lib',
                    '-Wl,-rpath,/usr/local/lib', '-loqs', '-pthread'], check=True)
    native = ct.CDLL(str(lib))
    native.make_verifier.restype = ct.c_void_p
    native.drop_verifier.argtypes = [ct.c_void_p]
    native.oqs_version.restype = ct.c_char_p
    native.unpack.argtypes = [ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_ubyte)]
    native.verify_panel.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_int, ct.c_char_p,
                                   ct.c_char_p, ct.c_uint]
    return native


def codec_controls(native):
    def ordinary(digits):
        body = 0
        for d in digits:
            body = (body << 14) | d
        return b'\x09' + body.to_bytes(896, 'big')

    out = (ct.c_ubyte * ORDINARY)()
    for digits in [[0]*512, [Q-1]*512, [0, Q-1]*256, list(range(512))]:
        key = ordinary(digits)
        wire = reference_encode(key)
        require(native.unpack(wire, len(wire), out) == 1 and bytes(out) == key,
                'synthetic boundary round trip')
    zero = reference_encode(ordinary([0]*512))
    reject = [zero[:-1], zero+b'\x00', b'\xa0'+zero[1:]]
    for shift in (6958, 6959):
        reject.append(bytes([TAG]) + (1 << shift).to_bytes(870, 'little'))
    for g in range(31):
        first_invalid = Q**(17 if g < 30 else 2)
        reject.append(bytes([TAG]) + (first_invalid << (231*g)).to_bytes(870, 'little'))
    for wire in reject:
        require(native.unpack(wire, len(wire), out) == 0, 'invalid encoding accepted')
    return len(reject)


def measure(native):
    out = (ct.c_ubyte * ORDINARY)()
    ordinary, grouped, messages, signatures = [], [], [], []
    for k in range(32):
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            wire = reference_encode(pk)
            require(native.unpack(wire, len(wire), out) == 1 and bytes(out) == pk,
                    'funded key mismatch')
            ordinary.append(pk)
            grouped.append(wire)
            for p in range(4):
                digest = hashlib.sha256(b'Sitoshi/grouped-disclosure/v1' + bytes([k, p])).digest()
                sig = signer.sign(digest)
                require(len(sig) == 666 and signer.verify(digest, sig, pk), 'source signature')
                messages.append(digest)
                signatures.append(sig)
    require(len(set(ordinary)) == 32, 'duplicate generated key')
    keys = [b''.join(ordinary), b''.join(grouped)]
    msgs, sigs = b''.join(messages), b''.join(signatures)
    verifier = native.make_verifier()
    require(verifier, 'Falcon-padded-512 verifier unavailable')
    panels = {}
    try:
        for payments in (1, 4):
            expected = 32*payments
            changed = bytes([msgs[0] ^ 1]) + msgs[1:]
            for mode in (0, 1):
                require(native.verify_panel(verifier, keys[mode], mode, changed, sigs, payments)
                        == expected-1, 'changed payment control')
                require(native.verify_panel(verifier, keys[mode], mode, msgs, sigs, payments)
                        == expected, 'warm-up acceptance')
            samples = [[], []]
            for r in range(16):
                for mode in (r % 2, 1-r % 2):
                    start = time.thread_time_ns()
                    accepted = native.verify_panel(verifier, keys[mode], mode, msgs, sigs, payments)
                    elapsed = time.thread_time_ns() - start
                    require(accepted == expected, 'timed verification failed')
                    samples[mode].append(elapsed)
            panels[str(payments)] = {
                'ordinary_thread_ns': samples[0], 'grouped_thread_ns': samples[1],
                'median_thread_ns': [statistics.median(s) for s in samples],
                'paired_median_grouped_over_ordinary': statistics.median(
                    b/a for a, b in zip(*samples))}
    finally:
        native.drop_verifier(verifier)
    # Both item lengths take a three-byte Bitcoin CompactSize prefix.
    framed = [len(k)+3*len(ordinary) for k in keys]
    require(framed == [28800, 27968], 'framed panel totals')
    return {'key_item_bytes': framed, 'fixture_sha256': hashlib.sha256(keys[0]+msgs+sigs).hexdigest(),
            'payments_per_disclosure': panels}


def replay_original():
    import sys
    run = subprocess.run([sys.executable, str(ORIGINAL)], check=True, capture_output=True,
                         text=True, timeout=180)
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS: R6.26')]
    require(len(lines) == 1, 'missing R6.26 replay verdict')
    return {'source_sha256': hashlib.sha256(ORIGINAL.read_bytes()).hexdigest(), 'verdict': lines[0]}


def archive(result):
    prior = DRAFT.read_bytes()
    if MARKER.encode() in prior.splitlines():
        return 'existing verified panel retained'
    panel = result['panel']['payments_per_disclosure']
    one, four = [panel[k]['paired_median_grouped_over_ordinary'] for k in ('1', '4')]
    entry = f'''\n{MARKER}
== Falcon public-key disclosure on first use

On one pinned RunPod CPU, 32 independently generated Falcon-padded-512 public keys occupied 28,800 bytes as ordinary framed items. Grouping 17 coefficients into each 231-bit field reduced that total to 27,968 bytes. Each research item used an 870-byte payload, a one-byte tag and a three-byte CompactSize prefix. The decoder reconstructed every original key byte for byte. The fixed-length lower bound counts every vector of 512 residues modulo 12,289. It applies to that alphabet.

Across 16 paired rounds, native grouped decoding plus standard verification took {one:.4f} times ordinary verification for one payment per disclosure and {four:.4f} times for four. Both paths decoded or loaded the key once per disclosure. The timed region excluded generation, encoding and transaction parsing. Fixture digest: `{result['panel']['fixture_sha256']}`.

Turn 1377 separately measured ordinary SLH-DSA verification across independent keys. At 16, 64, 256 and 1,024 inputs the cross-key verifier used 1.9191, 7.6462, 30.6143 and 122.2248 ms of thread CPU time. The corresponding stock times were 6.9416, 27.4075, 109.8410 and 440.1416 ms. The largest panel carried 8,044,544 signature bytes. These are full-signature batch measurements. A serialized aggregate proof remains outstanding.

The SIT-BIP-0002 R6.26 pricing model passed its independent replay. For SIT-BIP-0413, Turn 1375 checked host rollback and signer replacement in 2,477 modeled states. Its safety result assumes a separate durable reservation store or rollback-resistant signer state, a fresh epoch on replacement and a stateless recovery leaf for old outputs. Red-Team clearance remains pending.
'''
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        # Keep the candidate beside the original so Typst resolves relative assets identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as candidate:
            path = Path(candidate.name)
            candidate.write(prior + entry.encode('utf-8'))
        try:
            subprocess.run(['typst', 'compile', '--root', '.', str(path),
                            str(Path(directory)/'private.pdf')], check=True)
            require(DRAFT.read_bytes() == prior, 'archival source changed during compile')
            path.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        finally:
            if path.exists():
                path.unlink()
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = Path('specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_HASH, 'v0.7 hash mismatch')
    checks = arithmetic()
    replay = replay_original()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        native = build(Path(directory))
        rejected = codec_controls(native)
        result = {'algorithm': ALGORITHM, 'liboqs': native.oqs_version().decode(),
                  'z3_version': z3.get_version_string(), 'z3': checks, 'cpu': cpu,
                  'invalid_encodings_rejected': rejected, 'R626_replay': replay,
                  'public_v07_sha256': PUBLIC_HASH, 'panel': measure(native)}
    if args.archive:
        result['archive'] = archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
