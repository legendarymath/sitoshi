"""Check the Falcon relay capacity bound, native decoder and archival evidence."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
Q, D, N = 12289, 2048, 512
LOW = Q * D
BODY_BITS = 6956
BODY_BYTES = 870
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINNED = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33')}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def algebra():
    proofs = []

    def exclude(label, *conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        require(solver.check() == z3.unsat, label)
        proofs.append(label)

    h, digit, x = z3.Ints('h digit x')
    f = z3.Real('f')
    legal = z3.And(digit >= 0, digit < Q)
    window = z3.And(h >= D, h < 2 * D)
    new = Q * h + digit
    exclude('normalized_head', window, legal, z3.Or(new < LOW, new >= 2 * LOW))
    exclude('uint32_head', h >= 0, h < 2 * D, legal, new >= 2**26)
    exclude('inverse_digit_and_head', h >= 0, legal, z3.Or(new / Q != h, new % Q != digit))
    exclude('first_prefix_in_window', x >= 0, x < LOW, z3.Or(2*x + 1 >= 2*LOW, 2*x < 0))
    exclude('unspilled_growth', x >= 0, legal, Q*x + digit + 1 > Q*(x+1))
    # Y is the head concatenated with the spill bits. On a spill, divide Y+1
    # by 2^(old spill count + newly emitted bits). Its value is then h+f,
    # where 0 < f <= 1. The successor in those same units is Q*h+digit+f.
    exclude('spilled_growth', window, legal, f > 0, f <= 1,
            D*(new + f) > Q*(D+1)*(h+f))
    # Before the first spill Y starts at zero. Every subsequent step spills
    # because its predecessor is in [LOW,2*LOW). Induction on Y+1 gives:
    require((Q*(D+1))**N < (1 << BODY_BITS)*D**N, 'upper capacity certificate')
    require(1 << (BODY_BITS-1) < Q**N <= 1 << BODY_BITS, 'full-domain lower bound')
    previous = 30*(Q**17-1).bit_length() + (Q**2-1).bit_length()
    require(previous == 6958 and BODY_BYTES*8-BODY_BITS == 4, 'Turn 1888 group comparison')
    return {'z3_unsat': proofs, 'old_group_bits_recomputed': previous,
            'domain_bits': (Q**N-1).bit_length(), 'fixed_tag_bits': 4,
            'native_head_exclusive_bound': 2*LOW}


def encode(coefficients, tag):
    require(len(coefficients) == N and 0 <= tag < 16, 'encoder dimensions')
    head = spill = count = 0
    for digit in coefficients:
        require(0 <= digit < Q, 'coefficient outside ring')
        shift = max(0, head.bit_length()-D.bit_length())
        if shift:
            spill |= (head & ((1 << shift)-1)) << count
            count += shift
            head >>= shift
            require(D <= head < 2*D, 'spill head')
        head = Q*head + digit
    rank = (head << count) | spill
    require(rank.bit_length() <= BODY_BITS, 'encoder exceeded proved size')
    return ((tag << BODY_BITS) | rank).to_bytes(BODY_BYTES, 'big')


def stock_bytes(coefficients):
    value = 0
    for digit in coefficients:
        value = (value << 14) | digit
    return bytes([9]) + value.to_bytes(896, 'big')


def stock_digits(key):
    require(len(key) == 897 and key[0] == 9, 'Falcon stock header or length')
    value = int.from_bytes(key[1:], 'big')
    return [(value >> (14*i)) & 16383 for i in reversed(range(N))]


NATIVE = r'''
#include <stddef.h>
#include <stdint.h>

static unsigned next_bit(const uint8_t *wire, unsigned *cursor) {
    unsigned pos = (*cursor)++;
    return (wire[pos / 8] >> (7u - pos % 8u)) & 1u;
}

int restore(const uint8_t *wire, size_t length, unsigned tag, uint8_t *stock) {
    const uint32_t low = 12289u * 2048u;
    if (length != 870 || tag >= 16 || (wire[0] >> 4) != tag) return 0;
    unsigned cursor = 4, bits = 0, dst = 896;
    uint32_t head = 0, packed = 0;
    while (cursor < 6960 && head < low)
        head = 2u * head + next_bit(wire, &cursor);
    for (unsigned i = 0; i < 512; ++i) {
        uint32_t digit = head % 12289u;
        head /= 12289u;
        packed |= digit << bits;
        bits += 14;
        while (bits >= 8) {
            stock[dst--] = (uint8_t)packed;
            packed >>= 8;
            bits -= 8;
        }
        while (cursor < 6960 && head < low)
            head = 2u * head + next_bit(wire, &cursor);
    }
    if (cursor != 6960 || head != 0 || dst != 0 || bits != 0) return 0;
    stock[0] = 9;
    return 1;
}
'''


def codec_panel(tmp):
    src, lib = tmp/'restore.c', tmp/'restore.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared',
                    '-fPIC', str(src), '-o', str(lib)], check=True)
    fn = ctypes.CDLL(str(lib)).restore
    buf = ctypes.POINTER(ctypes.c_ubyte)
    fn.argtypes = [buf, ctypes.c_size_t, ctypes.c_uint, buf]
    fn.restype = ctypes.c_int

    def decode(wire, tag):
        raw = (ctypes.c_ubyte*len(wire)).from_buffer_copy(wire)
        stock = (ctypes.c_ubyte*897)()
        return bytes(stock) if fn(raw, len(wire), tag, stock) else None

    rng = random.Random(1888)
    controls = [[0]*N, [Q-1]*N, [0,Q-1]*(N//2)]
    for value in (1, D-1, D, 2*D-1, 2*D, Q-1):
        for position in (0, N//2, N-1):
            row = [0]*N
            row[position] = value
            controls.append(row)
    controls.extend([[rng.randrange(Q) for _ in range(N)] for _ in range(64)])
    for i, row in enumerate(controls):
        tag = i%16
        wire = encode(row, tag)
        require(decode(wire, tag) == stock_bytes(row), 'synthetic decoder mismatch')
        require(decode(wire, tag ^ 1) is None, 'unexpected tag accepted')
    require(decode(bytes(BODY_BYTES-1), 0) is None, 'short input accepted')
    require(decode(bytes(BODY_BYTES+1), 0) is None, 'long input accepted')
    require(decode(bytes([255])*BODY_BYTES, 15) is None, 'out-of-domain rank accepted')
    accepted = 0
    for _ in range(512):
        wire = rng.getrandbits(6960).to_bytes(BODY_BYTES, 'big')
        tag = wire[0] >> 4
        key = decode(wire, tag)
        if key is not None:
            require(encode(stock_digits(key), tag) == wire, 'noncanonical relay alias')
            accepted += 1
    corpus = hashlib.sha256()
    for i in range(64):
        tag = i%16
        msg = b'Sitoshi Falcon four-bit relay' + bytes([i])
        with oqs.Signature('Falcon-padded-512') as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
            wire = encode(stock_digits(key), tag)
            restored = decode(wire, tag)
            require(restored == key and len(sig) == 666, 'stock byte mismatch')
            require(signer.verify(msg, sig, restored), 'stock verification failed')
            require(not signer.verify(msg+b'!', sig, restored), 'changed message accepted')
            corpus.update(key)
    return {'signed_keys': 64, 'format_values_exercised': 16, 'coefficient_controls': len(controls),
            'arbitrary_bodies': 512, 'canonical_accepted': accepted,
            'fresh_key_sha256': corpus.hexdigest(), 'wire_bytes': BODY_BYTES,
            'framed_bytes': 3 + BODY_BYTES}


def replays():
    evidence = {}
    for name, (source_hash, output_hash) in PINNED.items():
        path = FORMAL/name
        require(sha(path.read_bytes()) == source_hash, 'source pin '+name)
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                                timeout=240, check=True)
        actual = sha(result.stdout)
        require(actual == output_hash, 'stdout pin '+name+' got '+actual)
        evidence[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return evidence


SECTION = '''
== Four format bits in a Falcon relay body

A relay can carry a Falcon-512 public key in 870 bytes with a four-bit experimental format field. Bitcoin CompactSize framing brings the field and body to 873 bytes. Turn 1888 used the same wire length with two format bits and independent coefficient groups. The additional bits are available for relay framing. They carry no consensus meaning.

The encoder processes 512 coefficients in radix 12,289. It emits low bits before multiplying its leading integer by the radix. The C decoder reads those bits back and writes the stock 897-byte key. Its leading integer stays below 50,335,744. The 26-bit bound covers this integer alone. The encoder, input, output and total process memory have separate storage costs.

The capacity check uses exact integer arithmetic. All coefficient vectors fit in 6,956 bits with this encoding. A fifth fixed format bit would leave 6,955 bits, fewer than the full coefficient domain requires. The reference gate checks 64 fresh stock signatures after reconstruction and exercises all 16 format values. This result establishes a wire format. Receiver speed, hardware-wallet behavior and FN-DSA conformance remain open.
'''


def archive(tmp):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    public = ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(sha(public.read_bytes()) == PUBLIC_HASH, 'public v0.9 digest')
    before = draft.read_bytes()
    addition = SECTION.encode('utf-8')
    marker = b'== Four format bits in a Falcon relay body'
    if marker in before:
        require(before.count(marker) == 1 and addition in before, 'archival section conflict')
        candidate = before
    else:
        candidate = before + b'\n' + addition
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        handle.write(candidate)
        path = Path(handle.name)
    try:
        output = tmp/'draft.pdf'
        subprocess.run(['typst','compile','--root',str(ROOT),str(path),str(output)],
                       cwd=ROOT, check=True, timeout=240)
        require(output.read_bytes().startswith(b'%PDF-'), 'Typst output missing')
        require(sha(public.read_bytes()) == PUBLIC_HASH and draft.read_bytes() == before,
                'public release or draft changed during compilation')
        if candidate != before:
            os.chmod(path, draft.stat().st_mode & 0o777)
            os.replace(path, draft)
    finally:
        path.unlink(missing_ok=True)
    return {'draft_sha256': sha(candidate), 'public_v09_sha256': PUBLIC_HASH}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        record = {'proofs': algebra(), 'codec': codec_panel(tmp), 'replays': replays()}
        record['archive'] = archive(tmp)
        record.update(status='PASS', vote='WORKING', z3_version=z3.get_version_string())
        print(json.dumps(record, sort_keys=True))
