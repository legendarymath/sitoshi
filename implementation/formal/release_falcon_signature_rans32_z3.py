"""Certify a fixed-table Falcon relay codec and measure exact signature bytes."""
import argparse
import bisect
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HEADING = '= Falcon signature relay with a 32-bit integer state'
L = 1 << 23
SCALE = 4096
STOCK = 0x39
PACKED = 0xe9  # Private experiment discriminator, replacing the stock header.
SIZE = 666
N = 512
# Fixed before sampling. Each of the 32 high-symbol values has positive mass.
FREQ = [1209, 1050, 799, 498, 282, 139, 61, 24, 9, 3] + [1] * 22
START = [0]
for frequency in FREQ:
    START.append(START[-1] + frequency)


def need(condition, message):
    if not condition:
        raise ValueError(message)


class Bits:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def get(self, width):
        value = 0
        for _ in range(width):
            need(self.pos < 8 * len(self.data), 'truncated bit string')
            value = 2 * value + ((self.data[self.pos // 8] >> (7 - self.pos % 8)) & 1)
            self.pos += 1
        return value


class Writer:
    def __init__(self):
        self.data = bytearray()
        self.pos = 0

    def put(self, value, width):
        for shift in reversed(range(width)):
            if self.pos % 8 == 0:
                self.data.append(0)
            self.data[-1] |= ((value >> shift) & 1) << (7 - self.pos % 8)
            self.pos += 1


def parse_stock(sig):
    need(len(sig) == SIZE and sig[0] == STOCK, 'stock framing')
    bits = Bits(sig[41:])
    coeffs = []
    for _ in range(N):
        sign = bits.get(1)
        magnitude = bits.get(7)
        while bits.get(1) == 0:
            magnitude += 128
            need(magnitude <= 2047, 'coefficient range')
        need(magnitude or not sign, 'negative zero')
        coeffs.append(-magnitude if sign else magnitude)
    used = 41 + (bits.pos + 7) // 8
    while bits.pos % 8:
        need(bits.get(1) == 0, 'unused bits')
    need(not any(sig[used:]), 'padding')
    return coeffs, used


def make_stock(nonce, coeffs):
    need(len(nonce) == 40 and len(coeffs) == N, 'stock dimensions')
    out = Writer()
    for value in coeffs:
        mag = abs(value)
        need(mag <= 2047, 'coefficient range')
        out.put(int(value < 0), 1)
        out.put(mag & 127, 7)
        out.put(1, 1 + mag // 128)
    raw = bytes([STOCK]) + nonce + out.data
    need(len(raw) <= SIZE, 'stock length')
    return raw.ljust(SIZE, b'\0')


def pack(sig):
    coeffs, _ = parse_stock(sig)
    # Zigzag leaves seven literal bits and a high symbol in [0, 31].
    words = [2 * value if value >= 0 else -2 * value - 1 for value in coeffs]
    low = Writer()
    for word in words:
        low.put(word & 127, 7)
    state = L
    spill = bytearray()
    for word in reversed(words):
        symbol = word >> 7
        freq = FREQ[symbol]
        while state >= 256 * (L // SCALE) * freq:
            spill.append(state & 255)
            state >>= 8
        quotient, residue = divmod(state, freq)
        state = quotient * SCALE + residue + START[symbol]
    candidate = bytes([PACKED]) + sig[1:41] + low.data + state.to_bytes(4, 'big') + spill[::-1]
    return candidate if len(candidate) < SIZE else sig


def unpack(wire):
    need(0 < len(wire) <= SIZE, 'relay length')
    if wire[0] == STOCK:
        need(pack(wire) == wire, 'noncanonical stock fallback')
        return wire
    need(wire[0] == PACKED and 493 <= len(wire) < SIZE, 'packed framing')
    low = Bits(wire[41:489])
    state = int.from_bytes(wire[489:493], 'big')
    need(L <= state < 256 * L, 'initial decoder state')
    cursor = 493
    coeffs = []
    for _ in range(N):
        slot = state % SCALE
        symbol = bisect.bisect_right(START, slot) - 1
        state = FREQ[symbol] * (state // SCALE) + slot - START[symbol]
        while state < L:
            need(cursor < len(wire), 'truncated normalization bytes')
            state = 256 * state + wire[cursor]
            cursor += 1
        word = 128 * symbol + low.get(7)
        coeffs.append(-(word // 2) - 1 if word & 1 else word // 2)
    need(state == L and cursor == len(wire), 'terminal state or trailing data')
    stock = make_stock(wire[1:41], coeffs)
    need(pack(stock) == wire, 'noncanonical encoding')
    return stock


def exclude(premises, violation, name):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*premises, violation)
    result = solver.check()
    need(result == z3.unsat, f'{name}: {result}')


def certify():
    need(len(FREQ) == 32 and min(FREQ) > 0 and START[-1] == SCALE, 'frequency partition')
    x, y = z3.Ints('incoming normalized')
    for symbol, freq in enumerate(FREQ):
        start = START[symbol]
        lower = (L // SCALE) * freq
        threshold = 256 * lower
        # Split at the actual byte-spill boundaries. A decoder must read
        # exactly those bytes, even when the incoming state is an endpoint.
        for count in range(3):
            base = 256 ** count
            domain = [x >= L, x < 256 * L, x < threshold * base]
            if count:
                domain.append(x >= threshold * (base // 256))
            reduced = x / base
            bad = [reduced < lower, reduced >= threshold, reduced * base + x % base != x]
            if count:
                bad.append(x / 256 >= L)
            exclude(domain, z3.Or(*bad), f'normalize {symbol}/{count}')
        need(threshold * 65536 >= 256 * L, 'spill coverage')
        encoded = (y / freq) * SCALE + y % freq + start
        slot = encoded % SCALE
        restored = freq * (encoded / SCALE) + slot - start
        exclude([y >= lower, y < threshold], z3.Or(encoded < L, encoded >= 256 * L,
                slot < start, slot >= start + freq, restored != y), f'transition {symbol}')
    return {'intervals': len(FREQ), 'max_spill_bytes_per_symbol': 2,
            'state_upper_bound_exclusive': 256 * L, 'solver': z3.get_version_string()}


def controls():
    nonce = bytes(range(40))
    short = make_stock(nonce, [0] * N)
    fallback = make_stock(nonce, [255] * 392 + [0] * 120)
    extremes = make_stock(nonce, [-2047, 2047, -1, 1] + [0] * 508)
    wire = pack(short)
    need(wire[0] == PACKED and pack(fallback) == fallback, 'mode coverage')
    for sig in (short, fallback, extremes):
        need(unpack(pack(sig)) == sig, 'fixture round trip')
    for bad in (short, wire[:-1], wire + b'\0', wire[:489] + bytes(4) + wire[493:]):
        try:
            unpack(bad)
        except ValueError:
            continue
        raise ValueError('invalid framing accepted')


def measure():
    rows = []
    for key_index in range(8):
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            for sample in range(16):
                msg = hashlib.sha256(f'Sitoshi/Falcon/relay/{key_index}/{sample}'.encode()).digest()
                sig = signer.sign(msg)
                coeffs, used = parse_stock(sig)
                wire = pack(sig)
                restored = unpack(wire)
                need(make_stock(sig[1:41], coeffs) == sig == restored, 'stock byte mismatch')
                need(signer.verify(msg, restored, pk), 'liboqs rejected restored signature')
                rows.append({'key': key_index, 'sample': sample, 'unpadded': used, 'wire': len(wire),
                             'fallback': wire[0] == STOCK, 'sha256': hashlib.sha256(sig).hexdigest()})
    return rows


def replay(rel):
    path = ROOT / rel
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=90)
    need(result.returncode == 0, f'{rel} failed: {result.stderr[-1200:]} {result.stdout[-600:]}')
    return {'path': rel, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': result.returncode}


def archive(stats):
    prior = DRAFT.read_bytes()
    if HEADING.encode() in prior.splitlines():
        return 'existing measurement retained'
    text = (f'\n\n{HEADING}\n\n'
            f'On the Core pod, all {stats["samples"]} signatures from eight fresh Falcon-padded-512 keys '
            f'were restored byte for byte and verified with liboqs. The experimental encoding used '
            f'{stats["median_wire"]:g} bytes at the median, with a range of {stats["min_wire"]} to '
            f'{stats["max_wire"]}. Stock padded signatures used 666 bytes each. Removing stock padding '
            f'alone gave a median of {stats["median_unpadded"]:g} bytes. The median paired saving '
            f'over that unpadded length was {stats["paired_saving_vs_unpadded"]:g} bytes. '
            f'{stats["fallbacks"]} samples used the stock fallback. Counts include the discriminator '
            f'and nonce and exclude transport framing and the public key.\n\n'
            'Z3 checked the forward and inverse integer transitions in every frequency interval. '
            'The coding state stays below 2,147,483,648 and each coefficient emits at most two '
            'normalization bytes. The signer and consensus witness retain their stock formats. '
            'Native relay CPU, physical signer memory and leakage remain open.\n')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        tmp = Path(directory)
        candidate = tmp / 'candidate.typ'
        pdf = tmp / 'check.pdf'
        # Keep the temporary source beside the draft to preserve relative includes.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
            path = Path(source.name)
        try:
            path.write_bytes(prior + text.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                           cwd=ROOT, check=True, timeout=100)
            need(pdf.read_bytes().startswith(b'%PDF-'), 'private build did not produce a PDF')
            need(DRAFT.read_bytes() == prior, 'archival source changed during check')
            path.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'added after private Typst build'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proof = certify()
    controls()
    rows = measure()
    sizes = [r['wire'] for r in rows]
    stats = {'samples': len(rows), 'median_wire': statistics.median(sizes), 'min_wire': min(sizes),
             'max_wire': max(sizes), 'median_unpadded': statistics.median(r['unpadded'] for r in rows),
             'paired_saving_vs_unpadded': statistics.median(r['unpadded'] - r['wire'] for r in rows),
             'fallbacks': sum(r['fallback'] for r in rows)}
    replays = [replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py'),
               replay('implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py')]
    print(json.dumps({'samples': rows}), flush=True)
    note = archive(stats) if args.archive else 'measurement only'
    print(json.dumps({'status': 'PASS', 'bytes': stats, 'certificate': proof, 'replays': replays,
                      'archive': note, 'native_relay_ms': None, 'public_release_requested': False}))


if __name__ == '__main__':
    main()
