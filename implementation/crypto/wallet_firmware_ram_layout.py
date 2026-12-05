"""Account for declared firmware RAM banks using a final linked ELF image.

Supply usable bank ranges from the board's memory map. PT_LOAD virtual memory
extents include segment padding and zero-fill. SHF_ALLOC sections also cover
linker reservations omitted from program headers. Optional linker symbols
identify a stack interval even when it has no section. A reported gap is a
candidate for linker placement. Firmware may impose further reservations.
"""
import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path


def elf_intervals(data):
    if len(data) < 16 or data[:4] != b'\x7fELF' or data[6] != 1:
        raise ValueError('expected an ELF image')
    formats = {1: ('HHIIIIIHHHHHH', 'IIIIIIII', 'IIIIIIIIII'),
               2: ('HHIQQQIHHHHHH', 'IIQQQQQQ', 'IIQQQQIIQQ')}
    if data[4] not in formats or data[5] not in (1, 2):
        raise ValueError('unsupported ELF class or encoding')
    endian = '<' if data[5] == 1 else '>'
    header, program, section = [struct.Struct(endian + f) for f in formats[data[4]]]
    fields = header.unpack_from(data, 16)
    if fields[0] != 2:
        raise ValueError('supply a fixed-address ET_EXEC firmware image')
    phoff, shoff = fields[4:6]
    phsize, phnum, shsize, shnum = fields[8:12]
    if not phnum or not shnum or phnum == 65535:
        raise ValueError('ordinary program and section tables required')

    def entries(offset, stride, count, layout):
        if offset <= 0 or stride < layout.size or offset + stride * count > len(data):
            raise ValueError('invalid ELF table extent')
        for i in range(count):
            yield layout.unpack_from(data, offset + i * stride)

    spans = []
    for p in entries(phoff, phsize, phnum, program):
        if p[0] == 1:
            if data[4] == 1:
                start, filesz, memsz = p[2], p[4], p[5]
            else:
                start, filesz, memsz = p[3], p[5], p[6]
            if filesz > memsz:
                raise ValueError('PT_LOAD file size exceeds memory size')
            spans.append((start, start + memsz))
    if not spans:
        raise ValueError('no PT_LOAD segments')
    for s in entries(shoff, shsize, shnum, section):
        if s[2] & 2 and s[5]:
            spans.append((s[3], s[3] + s[5]))
    return spans


def bank_arg(value):
    name, base, size = value.split(':')
    lo, length = int(base, 0), int(size, 0)
    if not name or lo < 0 or length <= 0:
        raise ValueError('bank must have a name, a base and a positive size')
    return name, lo, lo + length


def stack_bounds(path, names, nm):
    if names[0] == names[1]:
        raise ValueError('stack symbols must be distinct')
    result = subprocess.run([nm, '-n', '--defined-only', str(path)], check=True,
                            capture_output=True, text=True)
    found = {}
    for line in result.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] in names:
            if parts[2] in found:
                raise ValueError('ambiguous stack symbol: ' + parts[2])
            found[parts[2]] = int(parts[0], 16)
    if any(n not in found for n in names) or found[names[0]] >= found[names[1]]:
        raise ValueError('missing or reversed stack bounds')
    return found[names[0]], found[names[1]]


def bank_layout(bank, spans, alignment, request):
    name, lo, hi = bank
    clipped = sorted((max(lo, a), min(hi, b)) for a, b in spans if max(lo, a) < min(hi, b))
    cursor = lo
    gaps = []
    for a, b in clipped + [(hi, hi)]:
        if a > cursor:
            gaps.append((cursor, a))
        cursor = max(cursor, b)
    # For a downward-growing stack the top must be aligned. Align both ends
    # so the same interval also supports an aligned upward placement.
    aligned = [((a + alignment - 1) // alignment * alignment, b // alignment * alignment)
               for a, b in gaps]
    start, end = max(((a, b) for a, b in aligned if b > a),
                     key=lambda pair: pair[1] - pair[0], default=(lo, lo))
    uncovered = sum(b - a for a, b in gaps)
    return {'bank': name, 'base': lo, 'end_exclusive': hi,
            'covered_bytes': hi - lo - uncovered, 'uncovered_bytes': uncovered,
            'largest_aligned_gap_bytes': end - start,
            'largest_aligned_gap': [start, end] if end > start else None,
            'new_interval_fits': end - start >= request}


def report(path, banks, request, alignment, symbols=None, nm='nm'):
    if not banks or request <= 0 or alignment <= 0 or alignment & (alignment - 1):
        raise ValueError('declare banks, a positive request and a power-of-two alignment')
    banks = sorted(banks, key=lambda x: x[1])
    if len({x[0] for x in banks}) != len(banks) or any(a[2] > b[1] for a, b in zip(banks, banks[1:])):
        raise ValueError('bank names must be unique and ranges disjoint')
    data = path.read_bytes()
    spans = elf_intervals(data)
    stack = None
    if symbols:
        low, high = stack_bounds(path, symbols, nm)
        owners = [name for name, a, b in banks if a <= low < high <= b]
        if len(owners) != 1:
            raise ValueError('linker-declared stack is outside a single supplied bank')
        spans.append((low, high))
        stack = {'symbols': list(symbols), 'bank': owners[0], 'range': [low, high],
                 'bytes': high - low, 'aligned_top': high % alignment == 0,
                 'holds_requested_stack': high % alignment == 0 and high - low >= request}
    rows = [bank_layout(bank, spans, alignment, request) for bank in banks]
    return {'schema': 'sitoshi/firmware-ram-layout/1', 'elf_sha256': hashlib.sha256(data).hexdigest(),
            'request_bytes': request, 'alignment_bytes': alignment, 'banks': rows,
            'existing_stack': stack, 'new_interval_fits_any_bank': any(r['new_interval_fits'] for r in rows),
            'scope': 'static placement within declared usable banks; runtime heap, interrupt depth, peak stack and leakage require separate evidence'}


def self_test():
    assembly = '''.text
.byte 0
.section .device_data,"aw",@progbits
.space 16384,1
.section .device_bss,"aw",@nobits
.space 32768
.section .device_fast,"aw",@nobits
.space 32768
.section .device_reserved,"aw",@nobits
.space 7168
'''
    script = '''PHDRS { rom PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); fast PT_LOAD FLAGS(6); }
SECTIONS {
 .text 0x08000000 : { *(.text) } :rom
 .data 0x20000000 : AT(0x08010000) { *(.device_data) } :ram
 .bss 0x20008000 (NOLOAD) : { *(.device_bss) } :ram
 .reserved 0x20018400 (NOLOAD) : { *(.device_reserved) } :NONE
 .fast 0x10000000 (NOLOAD) : { *(.device_fast) } :fast
 stack_low = 0x10008000; stack_top = 0x1000c000;
 /DISCARD/ : { *(.comment) *(.note*) }
}
'''
    banks = [bank_arg('main:0x20000000:0x20000'), bank_arg('fast:0x10000000:0x10000')]
    cases = []
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / 'fixture.s').write_text(assembly)
        (d / 'fixture.ld').write_text(script)
        for bits, emulation in [(32, 'elf_i386'), (64, 'elf_x86_64')]:
            subprocess.run(['as', '--' + str(bits), '-o', 'fixture.o', 'fixture.s'], cwd=d, check=True)
            subprocess.run(['ld', '-m', emulation, '-T', 'fixture.ld', '-o', 'wallet.elf', 'fixture.o'], cwd=d, check=True)
            path = d / 'wallet.elf'
            bare = report(path, banks, 65536, 8)
            fast, main = bare['banks']
            assert (main['covered_bytes'], main['uncovered_bytes']) == (71 * 1024, 57 * 1024)
            assert main['largest_aligned_gap_bytes'] == 33 * 1024
            assert fast['uncovered_bytes'] == 32 * 1024
            assert not bare['new_interval_fits_any_bank']
            assert report(path, banks, 33 * 1024, 8)['new_interval_fits_any_bank']
            assert not report(path, banks, 33 * 1024 + 1, 8)['new_interval_fits_any_bank']
            reserved = report(path, banks, 16384, 8, ('stack_low', 'stack_top'))
            assert reserved['existing_stack']['holds_requested_stack']
            assert reserved['banks'][0]['uncovered_bytes'] == 16384
            assert reserved['banks'][1] == report(path, banks, 16384, 8)['banks'][1]
            cases.append({'elf_bits': bits, 'synthetic_fixture': bare, 'stack_symbol_check': reserved['existing_stack']})
    edge = bank_layout(('edge', 1, 34), [(9, 18)], 8, 9)
    assert edge['largest_aligned_gap'] == [24, 32] and not edge['new_interval_fits']
    print(json.dumps({'result': 'PASS', 'physical_device_measured': False, 'cases': cases}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--elf', type=Path)
    parser.add_argument('--bank', action='append', type=bank_arg, metavar='NAME:BASE:SIZE')
    parser.add_argument('--request', type=int, default=65536)
    parser.add_argument('--alignment', type=int, default=8)
    parser.add_argument('--stack-symbols', nargs=2, metavar=('LOW', 'HIGH'))
    parser.add_argument('--nm', default='nm')
    args = parser.parse_args()
    if args.self_test:
        if not __debug__:
            parser.error('self-test requires enabled assertions')
        self_test()
    elif args.elf and args.bank:
        print(json.dumps(report(args.elf, args.bank, args.request, args.alignment,
                                args.stack_symbols, args.nm), sort_keys=True))
    else:
        parser.error('supply --elf and at least one --bank, or use --self-test')


if __name__ == '__main__':
    main()
