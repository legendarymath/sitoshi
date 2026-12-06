"""Check a private FE-1 word reader and archive the scope of the x86 evidence."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
NATIVE = r'''
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

// The caller owns an immutable input of n bytes for the duration of the call.
extern "C" std::uint64_t read_window(const unsigned char* input, std::size_t n,
                                      std::size_t offset) {
    if (offset >= n) return 0;
    std::uint64_t word = 0;
    const std::size_t count = std::min(sizeof(word), n - offset);
    std::memcpy(&word, input + offset, count);
    static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ ||
                  __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__,
                  "read_window requires little- or big-endian integers");
    if (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
        return __builtin_bswap64(word);
    return word;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def exclude(*constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'Expected UNSAT, got {result}: {constraints}')


def prefix_proof():
    # The two words share precisely the bytes supplied by the operand. Leave
    # their other bits independent. Equality on the longest available prefix
    # entails equality on every shorter prefix a coefficient may consume.
    first, second = z3.BitVecs('first second', 64)
    cases = 0
    for available in range(9):
        for shift in range(8):
            prefix = min(57, available * 8 - shift)
            if prefix <= 0:
                continue
            shared = z3.Extract(63, 64 - 8 * available, first) == z3.Extract(63, 64 - 8 * available, second)
            def leading(word):
                return z3.Extract(63, 64 - prefix, word << shift)
            exclude(shared, leading(first) != leading(second))
            cases += 1
    # For each byte actually copied, offset + i is representable and in range.
    for width in (32, 64):
        n, offset, i = z3.BitVecs(f'n{width} offset{width} i{width}', width)
        exclude(z3.ULT(offset, n), z3.ULT(i, 8), z3.ULT(i, n - offset),
                z3.Or(z3.ULT(offset + i, offset), z3.UGE(offset + i, n)))
    return {'nonempty_prefix_cases_unsat': cases, 'address_widths_unsat': [32, 64]}


def check_native(tmp):
    source = tmp / 'reader.cpp'
    library = tmp / 'reader.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    read = ctypes.CDLL(str(library)).read_window
    octet = ctypes.c_ubyte
    read.argtypes = [ctypes.POINTER(octet), ctypes.c_size_t, ctypes.c_size_t]
    read.restype = ctypes.c_uint64
    largest_offset = ctypes.c_size_t(-1).value
    require(read(None, 0, 0) == 0, 'Empty input mismatch')
    cases = 0
    for n in [*range(65), 685, 3672, 8192]:
        data = hashlib.shake_256(f'FE1 release window/{n}'.encode()).digest(n)
        storage = (octet * max(1, n))()
        if n:
            ctypes.memmove(storage, data, n)
        for pos in [*range(n + 1), n + 1, largest_offset]:
            expected = int.from_bytes(data[pos:pos + 8].ljust(8, b'\x00'), 'big')
            require(read(storage, n, pos) == expected, f'Word mismatch at length {n}, offset {pos}')
            cases += 1
    return {'native_vs_python_words': cases, 'source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest()}


def replay(path):
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    require(result.returncode == 0, f'{path.name} failed\n{result.stdout[-3000:]}')
    return result.stdout


def replay_repository():
    proofs = {}
    for name, digest in [('release_mldsa44_hint_reference_crossover_z3.py', '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c'), ('release_sr1h_scalar_range_prefix_deficits_z3.py', '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb')]:
        path = FORMAL / name
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f'Proof changed since Turn 1984: {name}')
        replay(path)
        proofs[name] = digest
    harness = ROOT / 'specs/drafts/sit_bip_0501_r10_1_r925d_fallback_apply.py'
    digest = hashlib.sha256(harness.read_bytes()).hexdigest()
    require(digest == 'db52826ffde82ab81eba41024568b1dc7d74e69dd3cfcfeef74000361d4bad95', 'SR-1 harness changed since Turn 1984')
    output = replay(harness)
    require(re.search(r'KAT gf 0 fix 0\s*\|\s*oracle n=300\s*\|\s*full width equal True', output), 'SR-1 oracle receipt missing')
    prices = re.search(r'D_arch (\d+)\s*\|\s*live (\d+)\s*\|\s*D_prime (\d+)', output)
    require(prices is not None, 'SR-1 charge receipt missing')
    archived, live, selected = map(int, prices.groups())
    require(archived == 2080000 and live > 0 and selected == max(archived, live), 'SR-1 charge selection disagrees with the receipt')
    return {'formal_source_sha256': proofs, 'sr1_native': {'source_sha256': digest, 'archive_wu': archived, 'fresh_live_wu': live, 'selected_wu': selected, 'oracle_columns': 300, 'full_width_equal': True}}


SECTION = '''// release-fe1-private-window-prefix-v1
== FE-1 decoder correction after v1.1

The R6.5.7 single-thread checks establish the tested coefficient values and bit counts. A validating node must also isolate the input of each simultaneous check. Turn 1981 compared 393,216 calls on 16 threads against their single-thread answers. The Turn 1975 shared-buffer implementation disagreed on 338,219 calls. The reference and the replacement with an 8,208-byte private buffer each disagreed on zero. The shared-buffer implementation is unsuitable for parallel validation.

The formal replay checks a smaller implementation of the word read. It copies up to eight available bytes into one local word. At each of eight starting bit offsets, Z3 excludes an influence from padding on any fully present prefix of up to 57 bits. This result assumes an immutable input span. The decoder must still check the number of available bits before consuming a coefficient, and V4 must check exact tail consumption. The proof covers this read operation only. The 1,602 WU price still requires a reentrant full implementation to meet the timing gate. The local-word reader has no full-decoder timing result.
'''


def update_archive(tmp):
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = section.splitlines()[0]
    if marker in original:
        require(original.count(marker) == 1 and section in original, 'Existing archive section needs reconciliation')
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(DRAFT), str(tmp / 'draft-check.pdf')], cwd=ROOT, check=True)
        return {'changed': False, 'typst': 'PASS'}
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        candidate = Path(out.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'Draft changed during compile; retry against the current draft')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return {'changed': True, 'typst': 'PASS'}


def main():
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        result = {'z3': z3.get_version_string(), 'prefix': prefix_proof(), 'reader': check_native(tmp), 'repository_replay': replay_repository()}
        result['archive'] = update_archive(tmp)
        result['archive']['sha256'] = hashlib.sha256(DRAFT.read_bytes()).hexdigest()
        result.update(status='PASS', public_release_created=False, local_word_full_decoder_timing='unmeasured')
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
