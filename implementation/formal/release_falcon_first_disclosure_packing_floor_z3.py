"""Certify a fixed-header Falcon transport size and check stock witness reconstruction."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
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
TAG = 9
GROUP = 17
SCHEME = 'Falcon-padded-512'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SECTION = '== Falcon first disclosure at the fixed-header packing limit'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def width(n):
    return (Q ** n - 1).bit_length()


def certify_size():
    # With a separately framed, fixed header, every possible residue vector
    # requires its own payload. This is a worst-case fixed-length bound.
    count = Q ** N
    require(256 ** 869 < count <= 256 ** 870, 'fixed-length capacity')
    groups = [GROUP] * (N // GROUP) + [N % GROUP]
    used = sum(width(n) for n in groups)
    require(sum(groups) == N and used == 6958, 'attaining layout')
    # A group uses its own minimum whole number of bits. The inequality
    # 5*w >= 68*n is an exact integer certificate for every n <= 16.
    # Independent groups may be mixed freely and may cross byte boundaries.
    sizes = range(1, GROUP)
    require(all(5 * width(n) >= 68 * n for n in sizes), 'small-group certificate')
    counts = [z3.Int(f'groups_of_{n}') for n in sizes]
    bits = z3.Sum([width(n) * c for n, c in zip(sizes, counts)])
    coeffs = z3.Sum([n * c for n, c in zip(sizes, counts)])
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*[c >= 0 for c in counts], coeffs == N, bits <= 870 * 8)
    require(solver.check() == z3.unsat, 'small-group exclusion did not return UNSAT')
    return {'payload_floor_bytes': 870, 'minimum_maximum_group': GROUP,
            'layout_bits': used, 'padding_bits': 870 * 8 - used,
            'small_group_query': 'unsat', 'z3_version': z3.get_version_string()}


def stock_key(coeffs):
    value = 0
    for c in coeffs:
        require(0 <= c < Q, 'residue out of range')
        value = (value << 14) | c
    return bytes([TAG]) + value.to_bytes(896, 'big')


def encode(key):
    require(len(key) == 897 and key[0] == TAG, 'unexpected liboqs key framing')
    value = int.from_bytes(key[1:], 'big')
    coeffs = [(value >> (14 * i)) & 16383 for i in reversed(range(N))]
    require(stock_key(coeffs) == key, 'stock coefficient encoding')
    payload = 0
    offset = 0
    for start in range(0, N, GROUP):
        part = coeffs[start:start + GROUP]
        rank = 0
        for c in reversed(part):
            rank = Q * rank + c
        payload |= rank << offset
        offset += width(len(part))
    return bytes([TAG]) + payload.to_bytes((offset + 7) // 8, 'little')


DECODER = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* The caller selects this experimental transport codec out of band. */
int expand_key(const unsigned char *src, size_t len, unsigned char *out) {
    if (len != 871 || src[0] != 9 || (src[870] & 0xc0)) return 0;
    unsigned char result[897] = {9};
    unsigned bit = 0, dst = 1, pending = 0;
    uint32_t window = 0;
    for (unsigned first = 0; first < 512; first += 17) {
        unsigned n = first == 510 ? 2 : 17;
        unsigned width = n == 2 ? 28 : 231;
        unsigned words = (width + 31) / 32;
        uint32_t rank[8] = {0};
        for (unsigned j = 0; j < width; ++j, ++bit) {
            uint32_t b = (src[1 + bit / 8] >> (bit % 8)) & 1u;
            rank[j / 32] |= b << (j % 32);
        }
        for (unsigned j = 0; j < n; ++j) {
            uint32_t rem = 0;
            for (unsigned k = words; k > 0; --k) {
                uint64_t v = ((uint64_t)rem << 32) | rank[k - 1];
                rank[k - 1] = (uint32_t)(v / 12289);
                rem = (uint32_t)(v % 12289);
            }
            window = (window << 14) | rem;
            pending += 14;
            while (pending >= 8) {
                pending -= 8;
                result[dst++] = (unsigned char)(window >> pending);
            }
            window &= (1u << pending) - 1u;
        }
        for (unsigned k = 0; k < words; ++k) if (rank[k]) return 0;
    }
    if (dst != 897 || pending != 0 || bit != 6958) return 0;
    memcpy(out, result, sizeof(result));
    return 1;
}
'''


def build_decoder(folder):
    src = folder / 'decode.c'
    lib = folder / 'decode.so'
    src.write_text(DECODER, encoding='ascii')
    subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror',
                    '-fPIC', '-shared', str(src), '-o', str(lib)], check=True)
    dll = ctypes.CDLL(str(lib))
    expand = dll.expand_key
    expand.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_ubyte)]
    expand.restype = ctypes.c_int
    buf = (ctypes.c_ubyte * 897)()

    def decode(blob):
        if expand(blob, len(blob), buf) != 1:
            return None
        return bytes(buf)

    return decode


def boundary_tests(decode):
    for coeffs in ([0] * N, [Q - 1] * N, [0, Q - 1] * 256, list(range(N))):
        key = stock_key(coeffs)
        require(decode(encode(key)) == key, 'residue boundary')
    zero = encode(stock_key([0] * N))
    def record(value):
        return bytes([TAG]) + value.to_bytes(870, 'little')
    bad = [zero[:-1], zero + b'\x00', b'\x00' + zero[1:], record(1 << 6958),
           record(1 << 6959), record(Q ** 17), record((Q ** 17) << (29 * 231)),
           record((Q ** 2) << (30 * 231))]
    require(all(decode(b) is None for b in bad), 'noncanonical encoding accepted')


def witness(key, signature):
    # Two-item witness stack. Both stock item lengths use CompactSize fd+uint16.
    def item(data):
        require(253 <= len(data) <= 65535, 'fixture item length')
        return b'\xfd' + len(data).to_bytes(2, 'little') + data
    return b'\x02' + item(key) + item(signature)


def payments(decode):
    rows = []
    with oqs.Signature(SCHEME) as verifier:
        for i in range(32):
            message = hashlib.sha256(b'Sitoshi/transport-test/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(SCHEME) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(message)
            compact = encode(key)
            restored = decode(compact)
            require(len(compact) == 871 and len(sig) == 666 and restored == key, 'payment reconstruction')
            require(witness(restored, sig) == witness(key, sig), 'stock witness changed')
            require(verifier.verify(message, sig, restored), 'stock verification')
            rows.append((message, sig, key, compact))
        samples = []
        for trial in range(8):
            sample = {}
            for mode in (('stock', 'compact') if trial % 2 == 0 else ('compact', 'stock')):
                start = time.thread_time_ns()
                for msg, sig, key, compact in rows:
                    candidate = decode(compact) if mode == 'compact' else key
                    require(candidate is not None and verifier.verify(msg, sig, candidate), 'timed verification')
                sample[mode] = time.thread_time_ns() - start
            samples.append(sample)
    return {'payments': len(rows), 'stock_witness_bytes_each': len(witness(rows[0][2], rows[0][1])),
            'transport_saved_vs_stock_bytes': sum(len(r[2]) - len(r[3]) for r in rows),
            'trial_panel_thread_ns': samples,
            'median_paired_compact_over_stock': statistics.median(s['compact'] / s['stock'] for s in samples)}


def replay_original():
    path = ROOT / 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
    p = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                       text=True, timeout=180)
    if p.returncode:
        raise RuntimeError(f'original mixed-row replay exited {p.returncode}\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}')
    return {'script': path.name, 'exit_code': p.returncode,
            'script_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'output_tail': p.stdout[-600:]}


def record_draft(panel):
    before = DRAFT.read_bytes()
    note = f'''{SECTION}

A first-use Falcon-padded-512 payment can carry its public key in 871 transport bytes when the peers have already selected this codec. The first byte identifies the key type. The remaining 870 bytes hold thirty groups of seventeen residues and one group of two. This is the shortest fixed-length payload that covers every vector of 512 residues modulo 12,289. The minimum group size result applies to the largest group used in a layout that rounds each group's width independently to whole bits. Z3 excluded every such layout with groups of at most sixteen residues.

The native integer decoder restored all {panel['payments']} independent stock keys and their complete two-item witnesses. Compared with the 872-byte experimental transport from Turns 1691 and 1692, this saves one more byte per first disclosure. Each reconstructed witness still occupies {panel['stock_witness_bytes_each']} bytes. The timing harness measures decoding, Python dispatch and warm liboqs verification on a single pinned CPU. Block validation and consumer-node timing qualification remain open.

== Recovery proof evidence after the R8 audit

For SIT-BIP-0501 R8, Turn 1694 reported a 5,927,711-byte proof-format calculation. Its four BIP-86 fixtures all failed the literal output-key comparison and all passed with the Taproot tweak applied. The hardened-index check rejected all four non-hardened fixtures. The final output key supplies the on-chain target. The audit's generic multi-target estimate depends on the number of eligible keys. It provides no measured quantum attack time. R9's FAEST calibration measured stock signatures. A serialized and independently verified R9 recovery proof is still required to establish its transaction weight and verifier time.
'''
    new = note.encode('utf-8')
    if SECTION.encode() in before:
        require(new in before, 'existing archival section differs; review before updating')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as name:
        candidate = Path(name) / 'candidate.typ'
        # Compile beside the actual source so relative Typst imports keep their base.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            preview = Path(f.name)
        try:
            candidate.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + new)
            preview.write_bytes(candidate.read_bytes())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview),
                            str(Path(name) / 'private.pdf')], cwd=ROOT, check=True, timeout=120)
            candidate.chmod(DRAFT.stat().st_mode)
            require(DRAFT.read_bytes() == before, 'draft changed during private compile')
            os.replace(candidate, DRAFT)
        finally:
            preview.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    proof = certify_size()
    replay = replay_original()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as name:
        decode = build_decoder(Path(name))
        boundary_tests(decode)
        panel = payments(decode)
    archive = record_draft(panel) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'pinned_cpu': cpu, 'size_certificate': proof,
                      'native_panel': panel, 'original_proposal_replay': replay, 'archive': archive,
                      'timing_scope': 'Warm Python/liboqs panel, including native expansion and Python copies on the compact path.'}, sort_keys=True))


if __name__ == '__main__':
    main()
