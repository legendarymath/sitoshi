"""Check Falcon's portable fpr_rint on x86-64. Run with --record to update the draft."""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
REV = '94b421ebb82405c843dba4e9aa521a56ee5a333d'
HEADER = 'src/sig/falcon/pqclean_falcon-padded-512_clean/fpr.h'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
UNIT = 1 << 52
MASK = UNIT - 1


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def repository_replays():
    results = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = Path(__file__).with_name(name)
        require(sha(path.read_bytes()) == source_hash, f'Source changed: {name}')
        proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                              check=True, timeout=90)
        actual = sha(proc.stdout)
        require(actual == output_hash, f'Replay output changed: {name}, {actual}')
        results[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return results


def pinned_header():
    candidates = [os.environ.get('LIBOQS_SRC'), '/workspace/sitoshi/liboqs',
                  '/workspace/sitoshi/tools/liboqs', '/workspace/liboqs', '/opt/liboqs']
    for directory in candidates:
        if directory and Path(directory).is_dir() and shutil.which('git'):
            proc = subprocess.run(['git', '-C', directory, 'show', f'{REV}:{HEADER}'],
                                  capture_output=True, timeout=10)
            if proc.returncode == 0:
                return proc.stdout
    url = f'https://raw.githubusercontent.com/open-quantum-safe/liboqs/{REV}/{HEADER}'
    with urllib.request.urlopen(url, timeout=25) as response:
        return response.read()


def prove_fractional_rounding():
    # m is the exact positive 53-bit significand. Its scaled value is m / 2**k.
    # Compare guard/sticky/parity rounding to the distances to adjacent integers.
    m = z3.BitVec('significand', 64)
    checked = []
    for k in range(1, 54):
        denominator = 1 << k
        lower = z3.LShR(m, k)
        remainder = m & (denominator - 1)
        guard = (m & (denominator >> 1)) != 0
        sticky = (m & ((denominator >> 1) - 1)) != 0
        odd = (lower & 1) != 0
        up = z3.And(guard, z3.Or(sticky, odd))
        rounded = z3.If(up, lower + 1, lower)
        distance = z3.If(up, denominator - remainder, remainder)
        alternative = z3.If(up, remainder, denominator - remainder)
        solver = z3.SolverFor('QF_BV')
        solver.set(timeout=5000)
        solver.add(z3.UGE(m, UNIT), z3.ULT(m, UNIT * 2))
        solver.add(z3.Or(z3.UGT(distance, alternative),
                         z3.And(distance == alternative, (rounded & 1) != 0)))
        result = solver.check()
        require(result == z3.unsat, f'Fractional shift {k}: {result}')
        checked.append(k)
    return checked


def oracle(word):
    exponent = (word >> 52) & 2047
    if exponent == 0:
        require((word & MASK) == 0, 'Corpus contains a subnormal')
        return 0
    significand = UNIT | (word & MASK)
    shift = 1075 - exponent
    if shift <= 0:
        magnitude = significand << -shift
    else:
        divisor = 1 << shift
        lower, remainder = divmod(significand, divisor)
        distance_up = divisor - remainder
        magnitude = lower + int(remainder > distance_up or
                                (remainder == distance_up and lower % 2 == 1))
    return -magnitude if word >> 63 else magnitude


def corpus():
    yield 0
    yield 1 << 63
    for e in range(-1022, 63):
        fractions = {0, 1, MASK - 1, MASK}
        for bit in (30, 31, 32, 33, 51):
            fractions.update((1 << bit) + delta for delta in (-1, 0, 1))
        k = 52 - e
        if 1 <= k <= 53:
            step = 1 << k
            first = UNIT // step
            last = (2 * UNIT - 1) // step
            # Include even/odd lower neighbors, carries around 2**32 and the top bin.
            for q in {first, first + 1, last - 1, last, (1 << 32) - 1, 1 << 32}:
                for delta in (-1, 0, 1):
                    f = q * step + step // 2 + delta - UNIT
                    if 0 <= f <= MASK:
                        fractions.add(f)
        for f in sorted(fractions):
            magnitude = ((e + 1023) << 52) | f
            yield magnitude
            yield magnitude | (1 << 63)


def native_checks(temp):
    require(platform.machine().lower() in {'x86_64', 'amd64'}, 'This gate needs x86-64')
    header = pinned_header()
    require(b'fpr_rint' in header, 'Pinned header lacks fpr_rint')
    (temp / 'fpr.h').write_bytes(header)
    source = temp / 'probe.c'
    source.write_text('#include <stdint.h>\n#include <stddef.h>\n#include "fpr.h"\n'
                      'int64_t probe(uint64_t x) { return fpr_rint(x); }\n')
    compiler = shutil.which('gcc')
    require(compiler, 'GCC is required for the two-build comparison')
    probes = []
    for name, flags in [('ordinary', []), ('general_registers', ['-mgeneral-regs-only'])]:
        library = temp / (name + '.so')
        subprocess.run([compiler, '-std=c99', '-Os', '-shared', '-fPIC', *flags,
                        str(source), '-o', str(library)], check=True, timeout=30)
        fn = ctypes.CDLL(str(library)).probe
        fn.argtypes = [ctypes.c_uint64]
        fn.restype = ctypes.c_int64
        probes.append((name, fn))
    controls = {0x3fe0000000000000: 0, 0x3ff8000000000000: 2,
                0x4004000000000000: 2, 0xc00c000000000000: -4,
                0x43dfffffffffffff: (1 << 63) - 1024}
    for word, answer in controls.items():
        require(oracle(word) == answer, f'Exact oracle control failed at {word:016x}')
    digest = hashlib.sha256()
    count = 0
    tie_classes = set()
    exponents = set()
    for word in corpus():
        answer = oracle(word)
        for name, fn in probes:
            actual = fn(word)
            require(actual == answer, f'{name} at {word:016x}: {actual} != {answer}')
        digest.update(struct.pack('>Qq', word, answer))
        count += 1
        biased = (word >> 52) & 2047
        if biased:
            exponents.add(biased)
        k = 1075 - biased
        m = UNIT | (word & MASK)
        if 1 <= k <= 53 and m % (1 << k) == 1 << (k - 1):
            tie_classes.add((k, (m >> k) & 1, word >> 63))
    # At k=53 all representable ties have lower neighbor zero. At k=52 it is one.
    expected_ties = {(k, p, s) for k in range(1, 54) for s in (0, 1)
                     for p in ((0,) if k == 53 else (1,) if k == 52 else (0, 1))}
    require(tie_classes == expected_ties, 'Missing a reachable tie, parity or sign class')
    require(exponents == set(range(1, 1086)), 'Missing a normal exponent class')
    return {'revision': REV, 'header_sha256': sha(header), 'native_words_per_build': count,
            'input_answer_sha256': digest.hexdigest(), 'reachable_signed_tie_classes': len(tie_classes),
            'normal_exponents': len(exponents), 'compiler': subprocess.check_output(
                [compiler, '-dumpfullversion'], text=True).strip()}


def record(native):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    heading = '== Falcon portable signer rounding at integer midpoints'
    section = (heading + '\n\nTurn 1810 reproduced signer outputs across four caller rounding modes on x86-64. '
               'A separate check compared the portable rounding helper from liboqs revision '
               f'`{REV[:12]}` with an exact integer oracle. The ordinary and general-register GCC builds '
               f'each matched all {native["native_words_per_build"]:,} inputs, including both signs of zero '
               f'and {native["reachable_signed_tie_classes"]} reachable combinations of shift, sign and lower-neighbor parity at an exact tie. '
               'Z3 separately proved that the guard, sticky and parity rule selects a nearest integer, with even ties, '
               'for every normal significand at each of 53 fractional shifts. The native comparison samples the C implementation. '
               'The proof covers the mathematical rounding rule. Physical signer leakage, target-device memory and FN-DSA conformance remain open.\n')
    original = draft.read_bytes()
    section_bytes = section.encode()
    if heading.encode() in original:
        require(original.count(heading.encode()) == 1 and section_bytes in original,
                'Existing rounding section differs from the verified result')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='falcon_round_', suffix='.typ', delete=False) as fp:
        candidate = Path(fp.name)
        fp.write(original + b'\n\n' + section_bytes)
    try:
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft compile produced no PDF')
        require(draft.read_bytes() == original, 'Draft changed during compile; rerun on fresh text')
        shutil.copymode(draft, candidate)
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after draft compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    published = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(sha(published.read_bytes()) == PUBLIC_HASH, 'Public v0.9 digest mismatch')
    replays = repository_replays()
    shifts = prove_fractional_rounding()
    with tempfile.TemporaryDirectory(prefix='falcon_round_') as work:
        native = native_checks(Path(work))
    archive = record(native) if args.record else 'replay only'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'archive': archive,
                      'public_v09_sha256': PUBLIC_HASH, 'repository_replays': replays,
                      'native': native, 'fractional_shifts_proved': len(shifts),
                      'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
