"""Compare a flat flash readback with the ELF used for a Falcon wallet RAM analysis.

Run the independent GNU binutils fixtures with --self-test. For a board capture:
  python3 implementation/crypto/falcon_firmware_flash_receipt.py \
      --elf wallet.elf --flash board-flash.bin --base 0x08000000

The capture must cover every file-backed PT_LOAD segment. The comparison uses
physical load addresses, including the flash source of initialized RAM. If a
release also supplies a flat image for exactly the captured interval, pass
--expected-bin release.bin to check the gaps and padding as well. Acquire and
retain the capture, board identifier and signing transcript together. Matching
bytes alone cannot establish which board executed a signing operation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def load_segments(image):
    if len(image) < 16 or image[:4] != b'\x7fELF' or image[6] != 1:
        raise ValueError('invalid ELF identification')
    elf_class, encoding = image[4:6]
    if elf_class not in (1, 2) or encoding not in (1, 2):
        raise ValueError('unsupported ELF class or byte order')
    order = '<' if encoding == 1 else '>'
    header = struct.Struct(order + ('HHIIIIIHHHHHH' if elf_class == 1 else 'HHIQQQIHHHHHH'))
    phdr = struct.Struct(order + ('IIIIIIII' if elf_class == 1 else 'IIQQQQQQ'))
    if len(image) < 16 + header.size:
        raise ValueError('truncated ELF header')
    h = header.unpack_from(image, 16)
    kind, version, table, stride, count = h[0], h[2], h[4], h[8], h[9]
    if kind != 2 or version != 1 or h[7] != 16 + header.size:
        raise ValueError('expected a linked ET_EXEC firmware image')
    if count in (0, 0xffff) or stride != phdr.size or table < h[7] or table + count * stride > len(image):
        raise ValueError('invalid or unsupported program header table')
    segments = []
    address_limit = 1 << (32 if elf_class == 1 else 64)
    for index in range(count):
        p = phdr.unpack_from(image, table + index * stride)
        if p[0] != 1:
            continue
        if elf_class == 1:
            offset, virtual, physical, filesz, memsz = p[1:6]
        else:
            offset, virtual, physical, filesz, memsz = p[2:7]
        if filesz > memsz or virtual + memsz > address_limit or physical + filesz > address_limit:
            raise ValueError('invalid load extent')
        if not filesz:
            continue
        if offset + filesz > len(image):
            raise ValueError('truncated load segment')
        segments.append((physical, virtual, offset, filesz, memsz))
    if not segments:
        raise ValueError('no file-backed load segments')
    return sorted(segments)


def compare(elf, flash, base, expected_bin=None):
    if base < 0 or not flash:
        raise ValueError('expected a nonempty capture with a nonnegative base')
    rows = []
    covered = 0
    previous_end = None
    for physical, virtual, offset, size, memsz in load_segments(elf):
        start = physical - base
        if start < 0 or start + size > len(flash):
            raise ValueError(f'capture misses file-backed load at {physical:#x}')
        if previous_end is not None and physical < previous_end:
            raise ValueError('overlapping physical load ranges require a board-specific loader description')
        previous_end = physical + size
        reference = elf[offset:offset + size]
        observed = flash[start:start + size]
        if observed != reference:
            delta = next(i for i, pair in enumerate(zip(observed, reference)) if pair[0] != pair[1])
            raise ValueError(f'flash mismatch at {physical + delta:#x}')
        covered += size
        rows.append({'flash_start': physical, 'runtime_start': virtual, 'file_bytes': size,
                     'runtime_memory_bytes': memsz, 'matched_sha256': sha256(observed)})
    if expected_bin is not None and expected_bin != flash:
        raise ValueError('flat release image differs from captured interval')
    return {'schema': 'sitoshi/firmware-flash-readback/1', 'elf_sha256': sha256(elf),
            'capture_sha256': sha256(flash), 'capture_base': base, 'capture_bytes': len(flash),
            'file_backed_bytes_matched': covered, 'capture_bytes_outside_elf_loads': len(flash) - covered,
            'flat_image_sha256': sha256(expected_bin) if expected_bin is not None else None,
            'matched_loads': rows}


def must_reject(elf, flash, base, reason, expected_bin=None):
    try:
        compare(elf, flash, base, expected_bin)
    except ValueError as exc:
        if reason not in str(exc):
            raise AssertionError(f'expected {reason!r}, observed {str(exc)!r}') from exc
    else:
        raise AssertionError(f'accepted invalid case: {reason}')


ASSEMBLY = '''.section .text
.global _start
_start:
.byte 0x11, 0x22, 0x33, 0x44
.section .data
.byte 0xaa, 0xbb, 0xcc, 0xdd
.section .bss
.space 32
'''
LINKER = '''ENTRY(_start)
PHDRS { code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }
SECTIONS {
  .text 0x08000000 : { *(.text) } :code
  .data 0x20000000 : AT(0x08000100) { *(.data) } :data
  .bss (NOLOAD) : { *(.bss) } :data
}
'''


def self_test():
    base = 0x08000000
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / 'probe.s').write_text(ASSEMBLY, encoding='ascii')
        (work / 'layout.ld').write_text(LINKER, encoding='ascii')
        for bits, target in ((32, 'elf_i386'), (64, 'elf_x86_64')):
            subprocess.run(['as', f'--{bits}', '-o', 'probe.o', 'probe.s'], cwd=work, check=True)
            subprocess.run(['ld', '-m', target, '-T', 'layout.ld', '-o', 'probe.elf', 'probe.o'], cwd=work, check=True)
            subprocess.run(['objcopy', '-O', 'binary', '--gap-fill=0xff', 'probe.elf', 'release.bin'], cwd=work, check=True)
            elf = (work / 'probe.elf').read_bytes()
            flash = (work / 'release.bin').read_bytes()
            receipt = compare(elf, flash, base, flash)
            assert len(flash) == 0x104 and receipt['file_backed_bytes_matched'] == 8
            assert receipt['capture_bytes_outside_elf_loads'] == 252
            initializer = receipt['matched_loads'][1]
            assert initializer['flash_start'] == base + 0x100 and initializer['runtime_start'] == 0x20000000
            assert initializer['runtime_memory_bytes'] == 36 and initializer['file_bytes'] == 4
            for position in (0, 0x103):
                altered = bytearray(flash)
                altered[position] ^= 1
                must_reject(elf, altered, base, f'flash mismatch at {base + position:#x}')
            must_reject(elf, flash[:-1], base, 'capture misses')
            must_reject(elf, flash, base + 1, 'capture misses')
            gap = bytearray(flash)
            gap[0x80] ^= 1
            gap_receipt = compare(elf, gap, base)
            assert gap_receipt['matched_loads'] == receipt['matched_loads']
            assert gap_receipt['capture_sha256'] != receipt['capture_sha256']
            must_reject(elf, gap, base, 'flat release image differs', flash)
            results.append({'elf_bits': bits, 'receipt': receipt})
    return {'result': 'PASS', 'evidence': 'synthetic linked fixtures', 'physical_board_measured': False,
            'fixtures': results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--elf', type=Path)
    parser.add_argument('--flash', type=Path)
    parser.add_argument('--base', type=lambda value: int(value, 0))
    parser.add_argument('--expected-bin', type=Path)
    args = parser.parse_args()
    if args.self_test:
        if any(value is not None for value in (args.elf, args.flash, args.base, args.expected_bin)):
            parser.error('run the fixture and board comparisons separately')
        result = self_test()
    else:
        if args.elf is None or args.flash is None or args.base is None:
            parser.error('supply --elf, --flash and --base together')
        flat = args.expected_bin.read_bytes() if args.expected_bin is not None else None
        result = compare(args.elf.read_bytes(), args.flash.read_bytes(), args.base, flat)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
