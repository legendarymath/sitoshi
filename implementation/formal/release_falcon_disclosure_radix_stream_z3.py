"""Check lossless Falcon public-key transport, replay R6.26 and optionally archive the run."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
N = 512
L = Q * 1024
U = L * 256
RAW = 897
RADIX_BYTES = ((Q ** N - 1).bit_length() + 7) // 8
MAX_EMITTED = (((Q * 1025) ** N // 1024 ** N).bit_length() - 1) // 8
STREAM_MAX = 1 + 4 + MAX_EMITTED
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TITLE = '= Falcon public-key disclosure with bounded integer decoding'

# Each coefficient advances a radix-Q state. Renormalization emits low bytes.
# The decoder consumes them in reverse order and restores the ordinary key header.
C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define Q 12289u
#define L (1024u*Q)
#define U (256u*L)
#define THRESHOLD (256u*1024u)

size_t encode_key(const uint8_t *raw, size_t n, uint8_t *out, size_t cap) {
    if (n != 897 || raw[0] != 9 || cap < 5) return 0;
    uint8_t emitted[1024];
    size_t used = 0, coefficients = 0;
    uint32_t state = L, bits = 0, acc = 0;
    for (size_t i = 1; i < n; ++i) {
        acc = (acc << 8) | raw[i];
        bits += 8;
        if (bits < 14) continue;
        bits -= 14;
        uint32_t digit = (acc >> bits) & 16383u;
        if (digit >= Q) return 0;
        while (state >= THRESHOLD) {
            if (used == sizeof emitted) return 0;
            emitted[used++] = (uint8_t)state;
            state >>= 8;
        }
        state = state * Q + digit;
        ++coefficients;
    }
    if (bits || coefficients != 512 || used + 5 > cap) return 0;
    out[0] = 0xa1;
    for (unsigned j = 0; j < 4; ++j) out[1+j] = (uint8_t)(state >> (24-8*j));
    for (size_t j = 0; j < used; ++j) out[5+j] = emitted[used-1-j];
    return used + 5;
}

int decode_key(const uint8_t *in, size_t n, uint8_t *raw, size_t cap) {
    if (n < 5 || n > 1029 || cap < 897 || in[0] != 0xa1) return 0;
    uint32_t state = 0;
    for (unsigned j = 1; j < 5; ++j) state = (state << 8) | in[j];
    if (state < L || state >= U) return 0;
    uint16_t digits[512];
    size_t pos = 5;
    for (unsigned j = 512; j > 0; --j) {
        digits[j-1] = (uint16_t)(state % Q);
        state /= Q;
        while (state < L) {
            if (pos == n) return 0;
            state = (state << 8) | in[pos++];
        }
    }
    if (pos != n || state != L) return 0;
    uint32_t acc = 0, bits = 0;
    size_t at = 1;
    raw[0] = 9;
    for (unsigned j = 0; j < 512; ++j) {
        acc = (acc << 14) | digits[j];
        bits += 14;
        while (bits >= 8) {
            bits -= 8;
            raw[at++] = (uint8_t)(acc >> bits);
        }
    }
    return bits == 0 && at == 897;
}
'''


def prove_step():
    old, digit = z3.Ints('old digit')
    checks = {}
    for count in (1, 2):
        scale = 256 ** count
        branch = old < 1024 * 65536 if count == 1 else old >= 1024 * 65536
        domain = [old >= L, old < U, digit >= 0, digit < Q, branch]
        small = old / scale
        new = small * Q + digit
        lifted = (new / Q) * 256 + (old / (scale // 256)) % 256
        stop = lifted >= L if count == 1 else lifted < L
        restored = lifted if count == 1 else lifted * 256 + old % 256
        solver = z3.Solver()
        solver.add(*domain)
        assert solver.check() == z3.sat
        properties = {
            'normalized': z3.And(small >= 1024, small < 256 * 1024, new >= L, new < U, new < 2 ** 32),
            'inverse': z3.And(new % Q == digit, stop, restored == old),
            'length_bound': new * scale * 1024 <= old * Q * 1025,
        }
        for name, prop in properties.items():
            solver.push()
            solver.add(z3.Not(prop))
            outcome = solver.check()
            assert outcome == z3.unsat, (count, name, outcome)
            checks[f'{count}_byte_{name}'] = str(outcome)
            solver.pop()
    # Multiply the step inequalities. Initial state is L and final state is >= L.
    # Thus 256**emitted <= (Q*1025/1024)**512. Check the integer boundary.
    assert 256 ** MAX_EMITTED * 1024 ** N <= (Q * 1025) ** N < 256 ** (MAX_EMITTED + 1) * 1024 ** N
    assert 256 ** (RADIX_BYTES - 1) < Q ** N <= 256 ** RADIX_BYTES
    return checks


def coefficients(raw):
    assert len(raw) == RAW and raw[0] == 9
    value = int.from_bytes(raw[1:], 'big')
    digits = [(value >> (14 * j)) & 16383 for j in reversed(range(N))]
    assert max(digits) < Q
    return digits


def ordinary(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(896, 'big')


def fixed_encode(digits):
    value = 0
    for digit in digits:
        value = value * Q + digit
    return b'\xa0' + value.to_bytes(RADIX_BYTES, 'big')


def fixed_decode(wire):
    if len(wire) != 1 + RADIX_BYTES or wire[0] != 0xa0:
        raise ValueError('fixed framing')
    value = int.from_bytes(wire[1:], 'big')
    digits = []
    for _ in range(N):
        value, digit = divmod(value, Q)
        digits.append(digit)
    if value:
        raise ValueError('fixed rank exceeds coefficient space')
    return ordinary(reversed(digits))


def independent_stream(digits):
    state = L
    tail = bytearray()
    for digit in digits:
        while state >= 256 * 1024:
            state, low = divmod(state, 256)
            tail.append(low)
        state = state * Q + digit
    return b'\xa1' + state.to_bytes(4, 'big') + tail[::-1]


class NativeCodec:
    def __init__(self, directory):
        source = directory / 'codec.c'
        so = directory / 'codec.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run(['cc', '-std=c99', '-O3', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(so)], check=True)
        self.lib = ct.CDLL(str(so))
        for name, result in [('encode_key', ct.c_size_t), ('decode_key', ct.c_int)]:
            fn = getattr(self.lib, name)
            fn.argtypes = [ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_char), ct.c_size_t]
            fn.restype = result
        self.packed = ct.create_string_buffer(1029)
        self.raw = ct.create_string_buffer(RAW)

    def encode(self, raw):
        n = self.lib.encode_key(raw, len(raw), self.packed, len(self.packed))
        if not n:
            raise ValueError('invalid ordinary key')
        return self.packed.raw[:n]

    def decode(self, packed):
        if not self.lib.decode_key(packed, len(packed), self.raw, len(self.raw)):
            raise ValueError('invalid stream')
        return self.raw.raw


def must_reject(fn, data):
    try:
        fn(data)
    except ValueError:
        return
    raise AssertionError('invalid input accepted')


def item_size(data):
    assert 253 <= len(data) < 65536
    return len(data) + 3


def panel(codec):
    for digits in ([0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2)):
        raw = ordinary(digits)
        wire = codec.encode(raw)
        assert len(wire) <= STREAM_MAX and wire == independent_stream(digits)
        assert codec.decode(wire) == raw == fixed_decode(fixed_encode(digits))
    must_reject(codec.encode, ordinary([Q] + [0] * (N - 1)))
    must_reject(fixed_decode, b'\xa0' + (Q ** N).to_bytes(RADIX_BYTES, 'big'))
    modes = ('ordinary', 'fixed_python', 'stream_native')
    decoders = (lambda x: x, fixed_decode, codec.decode)
    sizes = {mode: 0 for mode in modes}
    sig_sizes = {'padded': 0, 'trimmed': 0}
    samples = {mode: [] for mode in modes}
    rows, keys = [], set()
    fixture = hashlib.sha256()
    with oqs.Signature('Falcon-padded-512') as verifier:
        for k in range(32):
            with oqs.Signature('Falcon-padded-512') as signer:
                key = signer.generate_keypair()
                assert key not in keys
                keys.add(key)
                digits = coefficients(key)
                wires = (key, fixed_encode(digits), codec.encode(key))
                assert wires[2] == independent_stream(digits) and len(wires[2]) <= STREAM_MAX
                for fn, wire, mode in zip(decoders, wires, modes):
                    assert fn(wire) == key
                    sizes[mode] += item_size(wire)
                for bad in (wires[2][:-1], wires[2] + b'\0', b'\xa1' + bytes(4) + wires[2][5:]):
                    must_reject(codec.decode, bad)
                fixture.update(key)
                for j in range(4):
                    msg = hashlib.sha256(b'Sitoshi/Falcon/disclosure/' + bytes([k, j]) + key).digest()
                    sig = signer.sign(msg)
                    short = sig.rstrip(b'\0')
                    assert len(sig) == 666 and short.ljust(666, b'\0') == sig
                    assert verifier.verify(msg, sig, key) and not verifier.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, key)
                    sig_sizes['padded'] += item_size(sig)
                    sig_sizes['trimmed'] += item_size(short)
                    fixture.update(sig)
                    rows.append((wires, msg, sig))
        # Every case decodes a disclosure and verifies one ordinary padded signature.
        # Each key appears four times. This times first use, with no decoded-key cache.
        for r in range(15):
            for offset in range(3):
                i = (offset + r) % 3
                fn = decoders[i]
                start = time.thread_time_ns()
                for wires, msg, sig in rows:
                    if not verifier.verify(msg, sig, fn(wires[i])):
                        raise AssertionError('funded key verification failed')
                samples[modes[i]].append(time.thread_time_ns() - start)
    return {'fixture_sha256': fixture.hexdigest(), 'distinct_keys': len(keys), 'payments': len(rows), 'key_item_bytes_one_disclosure_per_key': sizes, 'signature_item_bytes_all_payments': sig_sizes, 'median_thread_ns_per_128_decode_verify': {m: statistics.median(samples[m]) for m in modes}, 'paired_median_ratio_to_ordinary': {m: statistics.median(a / b for a, b in zip(samples[m], samples['ordinary'])) for m in modes}, 'thread_ns_samples': samples}


def replay():
    path = ROOT / 'specs/drafts/sit_bip_0002_r6_26_rho_envelope_freeze.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, capture_output=True, check=True, timeout=240)
    lines = [s for s in run.stdout.splitlines() if s.startswith('PASS: R6.26')]
    assert len(lines) == 1 and 'unsat' in lines[0] and '0.1714' in lines[0] and '0.3860' in lines[0], run.stdout[-1500:]
    return {'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'result': lines[0]}


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    if TITLE.encode() in before.splitlines():
        return 'existing first-run record retained'
    p = result['panel']
    sizes = p['key_item_bytes_one_disclosure_per_key']
    sig = p['signature_item_bytes_all_payments']
    ns = p['median_thread_ns_per_128_decode_verify']
    section = f'''\n\n{TITLE}\n\nA first-use Falcon key carries 512 coefficients below 12,289. Of its 897 ordinary bytes, 896 encode those coefficients. A fixed-width radix encoding uses {RADIX_BYTES} payload bytes and one transport tag. This width covers every syntactically valid coefficient vector. A streaming alternative uses a one-byte tag, a four-byte terminal state and at most {MAX_EMITTED} emitted bytes. Z3 checked both normalization branches, their inverses and the inequality that bounds the total length.\n\nOn 32 independently generated Falcon-padded-512 keys, one CompactSize-framed disclosure per key totaled {sizes['ordinary']} ordinary bytes, {sizes['fixed_python']} fixed-width bytes and {sizes['stream_native']} streaming bytes. All reconstructed keys matched the originals. Across 128 separately signed fixture digests the padded signature items totaled {sig['padded']} bytes and the trimmed items totaled {sig['trimmed']} bytes. A repeated key reference receives no additional disclosure saving. The byte counts cover witness items only.\n\nWith decoding repeated before every ordinary signature check, median single-thread times for 128 checks were {ns['ordinary']/1e6:.4f} ms for ordinary keys, {ns['fixed_python']/1e6:.4f} ms for Python fixed-width decoding and {ns['stream_native']/1e6:.4f} ms for native streaming decoding through Python. The paired test kept the signature and digest identical across codecs. Wallets can reconstruct the existing key commitment preimage. Consensus adoption, transaction relay negotiation and device measurements remain open.\n\nThe R6.26 pricing replay passed with the published Falcon and ML-DSA re-pricing triggers of 0.1714 and 0.3860. Turn 1369 keeps the separate SIT-BIP-0413 restore veto open. Its whole-payment reservation result assumes a signer store that survives host rollback.\n'''
    assert not re.search(r'[\x00\r]', section)
    with tempfile.TemporaryDirectory(dir=draft.parent) as t:
        directory = Path(t)
        # Keep the source beside the draft so its relative includes resolve identically.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(before + section.encode('utf-8'))
            candidate.chmod(draft.stat().st_mode & 0o777)
            pdf = directory / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=240)
            assert pdf.read_bytes().startswith(b'%PDF-')
            if draft.read_bytes() != before:
                raise RuntimeError('archival draft changed during compilation')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('verification requires enabled assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert hashlib.sha256(public.read_bytes()).hexdigest() == V07
    result = {'cpu': cpu, 'z3_version': z3.get_version_string(), 'z3': prove_step(), 'R626_replay': replay(), 'public_v07_sha256': V07, 'fixed_payload_bytes': RADIX_BYTES, 'stream_max_bytes_including_tag_and_state': STREAM_MAX}
    with tempfile.TemporaryDirectory() as directory:
        result['panel'] = panel(NativeCodec(Path(directory)))
    result['archive'] = archive(result) if args.archive else 'verification only'
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
