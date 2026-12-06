"""Check fixed-width Falcon relay groups and benchmark two native decoders."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import thread_time_ns

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
COUNT = 512
BODY_BITS = 870 * 8
SCHEME = 'Falcon-padded-512'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def width(count):
    return (Q**count - 1).bit_length()


def group_proof():
    # Each group independently represents every tuple of its length. Allowing
    # fractional group counts strengthens the exclusion of groups up to 16.
    counts = [z3.Real('groups_%d' % k) for k in range(1, 17)]
    solver = z3.Solver()
    solver.add(*[n >= 0 for n in counts])
    solver.add(z3.Sum([k*n for k, n in enumerate(counts, 1)]) == COUNT)
    bits = z3.Sum([width(k)*n for k, n in enumerate(counts, 1)])
    solver.add(bits <= BODY_BITS)
    require(solver.check() == z3.unsat, 'short-group exclusion failed')
    # An integer partition is an attainable control. Its last two bits are pad.
    groups, tail = divmod(COUNT, 17)
    used = groups*width(17) + width(tail)
    require((groups, tail, width(17), used) == (30, 2, 231, 6958), '17-group layout')
    require(16*width(32) == BODY_BITS and width(32) == 435, '32-group layout')
    # Prove uint32 quotient storage is safe at every base-q division step.
    rem, word = z3.Ints('remainder word')
    solver = z3.Solver()
    solver.add(rem >= 0, rem < Q, word >= 0, word < 2**32)
    solver.add(rem*2**32 + word >= Q*2**32)
    require(solver.check() == z3.unsat, 'limb quotient overflow')
    return {'max_group_16_within_6960_bits': 'unsat', 'group_17_partition': [17]*groups + [tail], 'group_17_used_bits': used, 'uint32_quotient_overflow': 'unsat'}


def coefficients(stock):
    require(len(stock) == 897 and stock[0] == 9, 'unexpected stock key encoding')
    packed = int.from_bytes(stock[1:], 'big')
    values = [(packed >> (14*i)) & 16383 for i in reversed(range(COUNT))]
    require(max(values) < Q, 'stock coefficient outside field')
    return values


def encode(values, group):
    packed = bits = 0
    for start in range(0, COUNT, group):
        chunk = values[start:start+group]
        value = 0
        for coefficient in reversed(chunk):
            value = value*Q + coefficient
        size = width(len(chunk))
        packed = (packed << size) | value
        bits += size
    require(bits <= BODY_BITS, 'relay body overflow')
    return bytes([9]) + (packed << (BODY_BITS-bits)).to_bytes(870, 'big')


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>

// Fixed 871-byte input and 897-byte output records. The caller checks lengths.
// Both benchmark layouts use the same bit order and division kernel.
template<unsigned Group> bool restore(const uint8_t* input, uint8_t* output) {
    constexpr unsigned width = Group == 17 ? 231 : 435;
    constexpr uint32_t q = 12289;
    if (input[0] != 9) return false;
    output[0] = 9;
    unsigned position = 0, output_pos = 1, pending = 0;
    uint32_t buffer = 0;
    for (unsigned first = 0; first < 512; first += Group) {
        const unsigned count = std::min(Group, 512u-first);
        const unsigned bits = count == Group ? width : 28;
        const unsigned active = (bits+31)/32;
        std::array<uint32_t, (width+31)/32> words{};
        for (unsigned k = bits; k > 0; --k, ++position) {
            uint32_t bit = (input[1+position/8] >> (7-position%8)) & 1u;
            words[(k-1)/32] |= bit << ((k-1)%32);
        }
        for (unsigned i = 0; i < count; ++i) {
            uint32_t rem = 0;
            for (unsigned j = active; j > 0; --j) {
                const uint64_t dividend = (uint64_t(rem) << 32) | words[j-1];
                words[j-1] = static_cast<uint32_t>(dividend / q);
                rem = static_cast<uint32_t>(dividend % q);
            }
            buffer = (buffer << 14) | rem;
            pending += 14;
            while (pending >= 8) {
                pending -= 8;
                output[output_pos++] = static_cast<uint8_t>(buffer >> pending);
            }
        }
        for (auto word : words) if (word) return false;
    }
    for (; position < 6960; ++position)
        if ((input[1+position/8] >> (7-position%8)) & 1u) return false;
    return output_pos == 897 && pending == 0;
}

template<unsigned Group> int batch(const uint8_t* in, uint8_t* out, unsigned count) {
    for (unsigned i = 0; i < count; ++i)
        if (!restore<Group>(in+871*i, out+897*i)) return 0;
    return 1;
}
extern "C" int decode17(const uint8_t* p, uint8_t* out, unsigned n) { return batch<17>(p,out,n); }
extern "C" int decode32(const uint8_t* p, uint8_t* out, unsigned n) { return batch<32>(p,out,n); }
'''


def panel(directory):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    source, library = directory/'decoder.cpp', directory/'decoder.so'
    source.write_text(NATIVE)
    subprocess.run(['g++', '-std=c++17', '-O3', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
    lib = ctypes.CDLL(str(library))
    fixtures = []
    with oqs.Signature(SCHEME) as signer:
        for i in range(32):
            pk = signer.generate_keypair()
            message = b'Sitoshi Falcon relay group study ' + bytes([i])
            signature = signer.sign(message)
            require(len(signature) == 666 and signer.verify(message, signature, pk), 'stock fixture')
            fixtures.append((pk, message, signature))
    require(len({pk for pk, _, _ in fixtures}) == len(fixtures), 'duplicate key')
    n = len(fixtures)
    expected = b''.join(pk for pk, _, _ in fixtures)
    calls = {}
    for group in (17, 32):
        fn = getattr(lib, 'decode%d' % group)
        fn.argtypes = [ctypes.c_char_p, ctypes.c_void_p, ctypes.c_uint]
        fn.restype = ctypes.c_int
        records = b''.join(encode(coefficients(pk), group) for pk, _, _ in fixtures)
        require(len(records) == 871*n, 'input record length')
        output = ctypes.create_string_buffer(897*n)
        require(fn(records, output, n) == 1 and output.raw == expected, 'stock byte mismatch')
        with oqs.Signature(SCHEME) as verifier:
            for i, (_, message, signature) in enumerate(fixtures):
                require(verifier.verify(message, signature, output.raw[897*i:897*(i+1)]), 'restored-key verification')
        # Exercise carries at the field boundary, including the two-coefficient tail.
        for value in (0, Q-1):
            wire = encode([value]*COUNT, group)
            stock_body = sum(value << (14*i) for i in range(COUNT)).to_bytes(896, 'big')
            require(fn(wire, output, 1) == 1 and output.raw[:897] == bytes([9])+stock_body, 'boundary key')
        bad_group = (Q**group << (BODY_BITS-width(group))).to_bytes(870, 'big')
        require(fn(bytes([9])+bad_group, output, 1) == 0, 'noncanonical group accepted')
        require(fn(bytes([8])+records[1:871], output, 1) == 0, 'wrong header accepted')
        if group == 17:
            for pad in (1, 2, 3):
                require(fn(records[:870]+bytes([records[870] | pad]), output, 1) == 0, 'nonzero padding accepted')
        require(fn(records, output, n) == 1 and output.raw == expected, 'warmup mismatch')
        calls[group] = (fn, records, output)
    rows = []
    for trial in range(32):
        row = {}
        order = (17, 32) if trial%2 == 0 else (32, 17)
        for group in order:
            fn, records, output = calls[group]
            start = thread_time_ns()
            ok = fn(records, output, n)
            elapsed = thread_time_ns()-start
            require(ok == 1 and elapsed > 0 and output.raw == expected, 'timed decode')
            row[str(group)] = elapsed
        rows.append(row)
    return {'cpu': cpu, 'keys': n, 'payload_bytes': 871, 'accumulator_bytes': {'17': 32, '32': 56}, 'median_ns_per_key': {g: median(r[g] for r in rows)/n for g in ('17', '32')}, 'median_paired_time_17_over_32': median(r['17']/r['32'] for r in rows), 'paired_batch_thread_ns': rows, 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'stock_keys_sha256': hashlib.sha256(expected).hexdigest()}


def archival_checks():
    releases = ROOT/'specs/releases'
    pdf = releases/'Sitoshi-PQ-BTC-v0.9.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'public PDF checksum')
    manifest = (releases/'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC_HASH in line and pdf.name in line for line in manifest), 'public checksum manifest')
    results = {}
    for name, digest in REPLAYS.items():
        script = ROOT/'implementation/formal'/name
        require(hashlib.sha256(script.read_bytes()).hexdigest() == digest, 'replay source mismatch '+name)
        output = subprocess.check_output([sys.executable, str(script)], cwd=ROOT, timeout=90)
        require(bool(output.strip()), 'empty replay output '+name)
        results[name] = {'source_sha256': digest, 'stdout_sha256': hashlib.sha256(output).hexdigest(), 'exit_code': 0}
    return results


def archive(result, directory):
    path = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    marker = '// release-falcon512-minimum-radix-group-v1'
    times = result['median_ns_per_key']
    section = f'''\n\n{marker}\n== Falcon relay key decoding\nTurn 1877 restored 32 stock Falcon public keys from 871-byte payloads and verified their signatures. Each stock key occupies 897 bytes. The 26-byte saving applies to the relay payload.\n\nAn independent native decoder split 512 coefficients into thirty groups of 17 and one pair. Their fixed-width encodings use 6,958 bits, leaving two zero padding bits in the 870-byte body. Both layouts carry a one-byte header. Z3 excluded every partition with at most 16 coefficients per group under the same 6,960-bit budget. The proof assumes that each group independently encodes every possible coefficient tuple in a fixed number of bits.\n\nThe 17-coefficient decoder used a 32-byte integer accumulator. The 32-coefficient control used 56 bytes. Across 32 alternating paired trials on one pinned server core, median decode time per key was {times['17']:.1f} ns and {times['32']:.1f} ns respectively. Both decoders restored the same 32 independently generated keys byte for byte. Signature verification ran outside the timer. These measurements cover warm decoding with the relay layout already selected. Total device RAM, format negotiation and physical leakage remain open.\n\nAt the Turn 1879 vote snapshot, three members had approved and Red-Team retained its W2-F1 veto. Turn 1875 measured a W3.1 host margin of 11.268 on one server core. The largest of its four paired median PQ-share ratios was 0.9994 for SLH-DSA. Consumer-host qualification remains open.\n'''
    present = marker.encode() in original
    candidate = original if present else original + section.encode()
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
        temp = Path(handle.name)
        handle.write(candidate)
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(directory/'archive-check.pdf')], cwd=ROOT, check=True)
        require(path.read_bytes() == original, 'archival draft changed during compilation')
        if not present:
            shutil.copymode(path, temp)
            os.replace(temp, path)
        return 'existing section compiled' if present else 'added after draft compilation'
    finally:
        temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = group_proof()
    replays = archival_checks()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        timings = panel(directory)
        draft = archive(timings, directory) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'z3_version': z3.get_version_string(), 'proofs': proofs, 'panel': timings, 'replays': replays, 'public_v09_sha256': PUBLIC_HASH, 'draft': draft, 'scope': 'Group-size optimality applies to independent fixed-width groups. Timings compare two builds of the same native kernel on public keys. The accumulator count excludes other stack and output storage.'}, sort_keys=True))


if __name__ == '__main__':
    main()
