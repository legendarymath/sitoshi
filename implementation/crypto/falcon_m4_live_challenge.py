"""Capture one Falcon-padded-512 signing trial on a dedicated STM32F407xG test board.

Commands: self-test | driver | collect ELF BOARD MAX_CORE_HZ | replay ELF RECEIPT.
The driver uses the PQClean detached-signature ABI. Call sitoshi_falcon_trial()
from the board's test main after clock and hardware RNG initialization. Build with
symbols. The collector expects a local OpenOCD server on port 3333 and resets the
board. Only the public challenge, public key, signature and counters are exported.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import secrets
import struct
import subprocess
import sys
import tempfile

SCHEME = 'Falcon-padded-512'
DOMAIN = b'Sitoshi/Falcon/board-sign/v1\x00'
FLASH_START = 0x08000000
FLASH_END = 0x08100000

DRIVER = r'''#include <stddef.h>
#include <stdint.h>
#include "api.h"

/* Override these aliases together for an ABI-compatible board provider. */
#ifndef SIT_KEYPAIR
#define SIT_KEYPAIR PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_keypair
#define SIT_SIGN PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_signature
#define SIT_PK_BYTES PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_PUBLICKEYBYTES
#define SIT_SK_BYTES PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_SECRETKEYBYTES
#define SIT_SIG_BYTES PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_BYTES
#endif
_Static_assert(SIT_PK_BYTES == 897 && SIT_SIG_BYTES == 666, "wrong Falcon profile");
#define REG32(addr) (*(volatile uint32_t *)(uintptr_t)(addr))
#define DEMCR REG32(0xE000EDFCu)
#define DWT_CTRL REG32(0xE0001000u)
#define CYCCNT REG32(0xE0001004u)

uint8_t sit_challenge[32], sit_public[SIT_PK_BYTES], sit_signature[SIT_SIG_BYTES];
volatile uint32_t sit_status, sit_cycles;
static uint8_t secret[SIT_SK_BYTES];

/* Distinct instruction bodies also keep the two hardware breakpoint sites apart. */
__attribute__((noinline, used)) void sit_ready(void) { __asm__ volatile("nop" ::: "memory"); }
__attribute__((noinline, used)) void sit_done(void) { __asm__ volatile("nop\n nop" ::: "memory"); }
static inline void barrier(void) { __asm__ volatile("dsb\n isb" ::: "memory"); }

void sitoshi_falcon_trial(void) {
    size_t written = 0;
    sit_status = 1;
    if (SIT_KEYPAIR(sit_public, secret) == 0) {
        DEMCR |= 1u << 24;
        DWT_CTRL |= 1u;
        barrier();
        sit_ready();
        sit_status = 2;
        if ((DWT_CTRL & (1u << 25)) == 0 && (DWT_CTRL & 1u) != 0) {
            barrier();
            uint32_t start = CYCCNT;
            int rc = SIT_SIGN(sit_signature, &written, sit_challenge, sizeof sit_challenge, secret);
            barrier();
            sit_cycles = CYCCNT - start;
            sit_status = (rc == 0 && written == sizeof sit_signature) ? 0u : 3u;
        }
    }
    volatile uint8_t *wipe = secret;
    for (size_t i = 0; i < sizeof secret; ++i) wipe[i] = 0;
    sit_done();
}
'''

# Runs inside arm-none-eabi-gdb. OpenOCD itself reads the programmed flash.
GDB_CAPTURE = r'''import gdb, hashlib, json, time
from pathlib import Path
plan = json.loads(Path('plan.json').read_text())
gdb.execute('set pagination off')
gdb.execute('set confirm off')
gdb.execute('target extended-remote 127.0.0.1:3333')
gdb.execute('monitor reset halt')
observed = []
for index, item in enumerate(plan['flash']):
    dump = Path.cwd() / ('readback-%d.bin' % index)
    gdb.execute('monitor dump_image {%s} 0x%x %d' % (dump, item['address'], item['bytes']))
    data = dump.read_bytes()
    row = dict(address=item['address'], bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
    if row != item:
        raise RuntimeError('programmed flash differs at 0x%x' % item['address'])
    observed.append(row)

def address(name):
    return int(gdb.parse_and_eval('(unsigned long)&' + name))

def stop_at(name):
    pc = address(name) & ~1
    gdb.Breakpoint('*0x%x' % pc, type=gdb.BP_HARDWARE_BREAKPOINT, temporary=True)
    gdb.execute('continue')
    if int(gdb.parse_and_eval('$pc')) & ~1 != pc:
        raise RuntimeError('unexpected board stop before ' + name)

stop_at('sit_ready')
board = gdb.selected_inferior()
challenge = bytes.fromhex(plan['challenge'])
board.write_memory(address('sit_challenge'), challenge)
if bytes(board.read_memory(address('sit_challenge'), 32)) != challenge:
    raise RuntimeError('challenge RAM readback failed')
begin = time.monotonic_ns()
stop_at('sit_done')
elapsed = time.monotonic_ns() - begin
if int(gdb.parse_and_eval('sit_status')) != 0:
    raise RuntimeError('key generation, cycle counter or padded signing failed')
result = dict(flash=observed, challenge=challenge.hex(), cycles=int(gdb.parse_and_eval('sit_cycles')),
              host_envelope_ns=elapsed, public_key=bytes(board.read_memory(address('sit_public'),897)).hex(),
              signature=bytes(board.read_memory(address('sit_signature'),666)).hex())
Path('capture.json').write_text(json.dumps(result))
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def flash_map(elf):
    if len(elf) < 52 or elf[:7] != b'\x7fELF\x01\x01\x01' or struct.unpack_from('<HH', elf, 16) != (2, 40):
        raise ValueError('expected a little-endian ARM ELF32 executable')
    offset, = struct.unpack_from('<I', elf, 28)
    stride, count = struct.unpack_from('<HH', elf, 42)
    if stride < 32 or offset + count * stride > len(elf):
        raise ValueError('invalid ELF program-header table')
    rows = []
    for index in range(count):
        kind, pos, _, address, size, memsize, _, _ = struct.unpack_from('<8I', elf, offset + index * stride)
        if kind != 1 or size == 0:
            continue
        if size > memsize or pos + size > len(elf) or not FLASH_START <= address < address + size <= FLASH_END:
            raise ValueError('unsupported file-backed load segment')
        rows.append(dict(address=address, bytes=size, sha256=digest(elf[pos:pos + size])))
    rows.sort(key=lambda row: row['address'])
    if not rows or rows[0]['address'] != FLASH_START:
        raise ValueError('expected a standalone image starting at the board flash base')
    for left, right in zip(rows, rows[1:]):
        if left['address'] + left['bytes'] > right['address']:
            raise ValueError('overlapping flash segments')
    return rows


def challenge(elf_hash, nonce):
    return hashlib.sha256(DOMAIN + bytes.fromhex(elf_hash) + nonce).digest()


def fixed_hex(row, key, size):
    value = row[key]
    if not isinstance(value, str) or len(value) != 2 * size:
        raise ValueError('wrong width for ' + key)
    decoded = bytes.fromhex(value)
    if len(decoded) != size:
        raise ValueError('invalid hex for ' + key)
    return decoded


def verify(elf, row):
    import oqs
    elf_hash = digest(elf)
    if row['profile'] != SCHEME or row['elf_sha256'] != elf_hash or row['flash'] != flash_map(elf):
        raise ValueError('profile, ELF or flash readback mismatch')
    nonce = fixed_hex(row, 'nonce', 32)
    message = challenge(elf_hash, nonce)
    if fixed_hex(row, 'challenge', 32) != message:
        raise ValueError('challenge does not bind this nonce and ELF')
    cycles, elapsed, ceiling = (row[k] for k in ('cycles', 'host_envelope_ns', 'max_core_hz'))
    if any(type(value) is not int or value <= 0 for value in (cycles, elapsed, ceiling)):
        raise ValueError('expected positive integer counters')
    # The supplied upper clock bound must hold throughout the trial. The host
    # interval includes both debugger stops. It only bounds possible wraps.
    max_ticks = (elapsed * ceiling + 999_999_999) // 1_000_000_000
    if max_ticks >= 2**32 or cycles > max_ticks:
        raise ValueError('counter wrap possible or clock bound inconsistent')
    pk = fixed_hex(row, 'public_key', 897)
    sig = fixed_hex(row, 'signature', 666)
    with oqs.Signature(SCHEME) as verifier:
        if not verifier.verify(message, sig, pk):
            raise ValueError('host liboqs refused board signature')
        changed = bytes([message[0] ^ 1]) + message[1:]
        if verifier.verify(changed, sig, pk):
            raise ValueError('changed challenge verified')


def collect(args):
    elf = args.elf.read_bytes()
    elf_hash = digest(elf)
    nonce = secrets.token_bytes(32)
    plan = dict(flash=flash_map(elf), challenge=challenge(elf_hash, nonce).hex())
    # OpenOCD and GDB must share /tmp on the Linux probe host.
    with tempfile.TemporaryDirectory(prefix='sit-falcon-', dir='/tmp') as directory:
        work = Path(directory)
        (work / 'trial.elf').write_bytes(elf)
        (work / 'plan.json').write_text(json.dumps(plan))
        (work / 'capture.py').write_text(GDB_CAPTURE)
        subprocess.run([os.environ.get('ARM_GDB', 'arm-none-eabi-gdb'), '-nx', '-batch',
                        '-iex', 'set auto-load off', 'trial.elf', '-x', 'capture.py'],
                       cwd=work, stdout=sys.stderr, check=True, timeout=180)
        row = json.loads((work / 'capture.json').read_text())
    row.update(profile=SCHEME, elf_sha256=elf_hash, nonce=nonce.hex(), board_label=args.board,
               max_core_hz=args.max_core_hz)
    verify(elf, row)
    print(json.dumps(row, sort_keys=True))


def self_test():
    import oqs
    elf = bytearray(88)
    elf[:7] = b'\x7fELF\x01\x01\x01'
    struct.pack_into('<HH', elf, 16, 2, 40)
    struct.pack_into('<I', elf, 28, 52)
    struct.pack_into('<HH', elf, 42, 32, 1)
    struct.pack_into('<8I', elf, 52, 1, 84, FLASH_START, FLASH_START, 4, 4, 5, 4)
    elf[84:] = b'TEST'
    nonce = secrets.token_bytes(32)
    message = challenge(digest(elf), nonce)
    with oqs.Signature(SCHEME) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
    row = dict(profile=SCHEME, elf_sha256=digest(elf), flash=flash_map(elf), nonce=nonce.hex(),
               challenge=message.hex(), public_key=pk.hex(), signature=sig.hex(), cycles=100,
               host_envelope_ns=1000, max_core_hz=100_000_000)
    verify(elf, row)
    changes = {'flash': [], 'nonce': bytes(b ^ 1 for b in nonce).hex(), 'signature': '00' * 666,
               'elf_sha256': '00' * 32, 'cycles': 101, 'host_envelope_ns': 2**32 * 10}
    for name, value in changes.items():
        try:
            verify(elf, dict(row, **{name: value}))
        except ValueError:
            continue
        raise RuntimeError('accepted invalid ' + name)
    compile(GDB_CAPTURE, '<gdb capture>', 'exec')
    print(json.dumps(dict(result='PASS', provider=SCHEME, invalid_receipts_refused=len(changes),
                          scope='native liboqs receipt controls with synthetic ELF and counters; physical capture pending')))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('self-test')
    commands.add_parser('driver')
    capture = commands.add_parser('collect')
    capture.add_argument('elf', type=Path)
    capture.add_argument('board')
    capture.add_argument('max_core_hz', type=int)
    replay = commands.add_parser('replay')
    replay.add_argument('elf', type=Path)
    replay.add_argument('receipt', type=Path)
    args = parser.parse_args()
    if args.command == 'driver':
        print(DRIVER, end='')
    elif args.command == 'collect':
        if args.max_core_hz <= 0:
            parser.error('max_core_hz must be positive')
        collect(args)
    elif args.command == 'replay':
        row = json.loads(args.receipt.read_text())
        verify(args.elf.read_bytes(), row)
        print(json.dumps(dict(result='PASS', elf_sha256=row['elf_sha256'], cycles=row['cycles'],
                              scope='signature and recorded flash and counter consistency; operator supplies physical provenance')))
    else:
        self_test()


if __name__ == '__main__':
    main()
