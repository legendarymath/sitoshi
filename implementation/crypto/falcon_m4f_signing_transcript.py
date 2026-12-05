"""Build a native control, emit the board probe, or verify a captured board run.

Run without arguments for the RunPod control. Use `emit-c` for the C source.
The board build needs the historical PQClean falcon-padded-512 clean api.h,
its randombytes provider, binary stdin, text stdout, and the two BSP hooks below.
The BSP owns its clock, entropy, UART and boot configuration. An independent
64-bit monotonic microsecond clock must keep counting during signing.
"""
import argparse
import json
import os
from pathlib import Path
import secrets
import shlex
import statistics
import subprocess
import tempfile

import oqs


DOMAIN = b'SIT/FalconM4/v1'
SAMPLES = 8
FPU_MASK = 0x00F00000
ALGORITHM = 'Falcon-padded-512'

PROBE = r'''#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef SITOSHI_NATIVE_CONTROL
#include <oqs/oqs.h>
#include <time.h>
static OQS_SIG *provider;
static const char *mode = "native";
static int setup(void) {
    provider = OQS_SIG_new("Falcon-padded-512");
    return provider && provider->length_public_key == 897 &&
           provider->length_secret_key == 1281 && provider->length_signature == 666;
}
static int make_key(uint8_t *pk, uint8_t *sk) { return OQS_SIG_keypair(provider, pk, sk); }
static int sign_one(uint8_t *sig, size_t *len, const uint8_t *m, size_t n, const uint8_t *sk) {
    return OQS_SIG_sign(provider, sig, len, m, n, sk);
}
static uint32_t cpu_id(void) { return 0; }
static uint32_t cpacr(void) { return UINT32_MAX; }
static int register_ok(uint32_t id, uint32_t access) { return id == 0 && access == UINT32_MAX; }
static uint64_t micros(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) return UINT64_MAX;
    return (uint64_t)ts.tv_sec * UINT64_C(1000000) + (uint64_t)ts.tv_nsec / 1000;
}
#else
#if !defined(__ARM_ARCH_7EM__)
#error Build the board probe for ARMv7E-M
#endif
#include "api.h"
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_PUBLICKEYBYTES == 897, "public key ABI");
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_SECRETKEYBYTES == 1281, "secret key ABI");
_Static_assert(PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_BYTES == 666, "signature ABI");
extern void sitoshi_board_init(void);
extern uint64_t sitoshi_board_monotonic_us(void);
static const char *mode = "board";
static int setup(void) { sitoshi_board_init(); return 1; }
#define make_key PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_keypair
#define sign_one PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_signature
#define micros sitoshi_board_monotonic_us
static uint32_t cpu_id(void) { return *(volatile const uint32_t *)UINT32_C(0xe000ed00); }
static uint32_t cpacr(void) { return *(volatile const uint32_t *)UINT32_C(0xe000ed88); }
static int register_ok(uint32_t id, uint32_t access) {
    return (id >> 24) == 0x41 && ((id >> 4) & 0xfff) == 0xc24 && (access & 0x00f00000u) == 0;
}
#endif

static uint8_t pk[897], sk[1281], signature[666];
static void hex_field(const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) printf("%02x", (unsigned)data[i]);
}

int main(void) {
    static const uint8_t domain[] = "SIT/FalconM4/v1";
    uint8_t message[sizeof domain - 1 + 32 + 1];
    uint8_t *challenge = message + sizeof domain - 1;
    if (!setup()) return 1;
    memcpy(message, domain, sizeof domain - 1);
    if (fread(challenge, 1, 32, stdin) != 32) return 2;
    uint32_t id = cpu_id();
    printf("START %s %08" PRIx32 " ", mode, id);
    hex_field(challenge, 32);
    puts(""); fflush(stdout);
    if (!register_ok(id, cpacr()) || make_key(pk, sk) != 0) return 3;
    printf("KEY "); hex_field(pk, sizeof pk); puts("");
    for (unsigned i = 0; i < 8; ++i) {
        message[sizeof message - 1] = (uint8_t)i;
        size_t len = 0;
        printf("BEGIN %u\n", i); fflush(stdout);
        uint32_t before = cpacr();
        if (!register_ok(id, before)) return 4;
        uint64_t t0 = micros();
        int rc = sign_one(signature, &len, message, sizeof message, sk);
        uint64_t t1 = micros();
        uint32_t after = cpacr();
        if (rc || len != sizeof signature || !register_ok(id, after)) return 5;
        if (t0 == UINT64_MAX || t1 == UINT64_MAX || t1 <= t0) return 6;
        printf("SIG %u %08" PRIx32 " %08" PRIx32 " %" PRIu64 " ", i, before, after, t1-t0);
        hex_field(signature, len); puts("");
    }
    puts("END"); fflush(stdout);
#ifdef SITOSHI_NATIVE_CONTROL
    OQS_MEM_cleanse(sk, sizeof sk);
    OQS_SIG_free(provider);
#else
    volatile uint8_t *wipe = sk;
    for (size_t i = 0; i < sizeof sk; ++i) wipe[i] = 0;
#endif
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decode_hex(value, size):
    require(len(value) == size * 2, 'hex field length')
    data = bytes.fromhex(value)
    require(len(data) == size, 'hex field encoding')
    return data


def verify(raw, challenge, mode):
    require(len(challenge) == 32 and len(raw) <= 32768, 'capture bounds')
    lines = [line.split() for line in raw.splitlines()]
    require(len(lines) == 3 + 2 * SAMPLES, 'incomplete or concatenated capture')
    header = lines[0]
    require(len(header) == 4 and header[:2] == ['START', mode], 'capture mode')
    require(decode_hex(header[3], 32) == challenge, 'challenge mismatch')
    cpu = int.from_bytes(decode_hex(header[2], 4), 'big')
    if mode == 'board':
        require(cpu >> 24 == 0x41 and (cpu >> 4) & 0xfff == 0xc24, 'Cortex-M4 part ID')
    else:
        require(mode == 'native' and cpu == 0, 'native control identity')
    require(len(lines[1]) == 2 and lines[1][0] == 'KEY', 'missing public key')
    key = decode_hex(lines[1][1], 897)
    require(lines[-1] == ['END'], 'missing completion')
    elapsed = []
    with oqs.Signature(ALGORITHM) as verifier:
        for i in range(SAMPLES):
            begin, row = lines[2 + 2*i:4 + 2*i]
            require(begin == ['BEGIN', str(i)], 'missing signing start')
            require(len(row) == 6 and row[:2] == ['SIG', str(i)], 'signature order')
            access = [int.from_bytes(decode_hex(x, 4), 'big') for x in row[2:4]]
            if mode == 'board':
                require(all((x & FPU_MASK) == 0 for x in access), 'coprocessor access enabled')
            else:
                require(access == [0xffffffff, 0xffffffff], 'native register sentinel')
            duration = int(row[4])
            require(0 < duration < 2**64, 'invalid timer interval')
            message = DOMAIN + challenge + bytes([i])
            require(verifier.verify(message, decode_hex(row[5], 666), key), 'Falcon signature')
            elapsed.append(duration)
    return {'mode': mode, 'verified_signatures': len(elapsed), 'sign_us': elapsed,
            'median_sign_us': statistics.median(elapsed), 'challenge_hex': challenge.hex()}


def native_control():
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'probe.c'
        binary = Path(tmp) / 'probe'
        source.write_text(PROBE, encoding='ascii')
        try:
            flags = shlex.split(subprocess.check_output(
                ['pkg-config', '--cflags', '--libs', 'liboqs'], text=True, stderr=subprocess.DEVNULL))
        except (FileNotFoundError, subprocess.CalledProcessError):
            flags = ['-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs']
        # Some liboqs.pc files omit the thread dependency used by liboqs.so.
        flags.append('-pthread')
        cmd = shlex.split(os.environ.get('CC', 'cc'))
        subprocess.run(cmd + ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                       '-DSITOSHI_NATIVE_CONTROL', str(source), '-o', str(binary)] + flags, check=True)
        challenge = secrets.token_bytes(32)
        raw = subprocess.run([str(binary)], input=challenge, stdout=subprocess.PIPE,
                             check=True, timeout=60).stdout.decode('ascii')
    result = verify(raw, challenge, 'native')
    lines = raw.splitlines()
    changed_sig = lines.copy()
    changed_sig[3] = changed_sig[3][:-2] + f'{int(changed_sig[3][-2:], 16) ^ 1:02x}'
    # Exercise board decoding with synthetic telemetry. Never count it as hardware evidence.
    synthetic = raw.replace('START native 00000000', 'START board 410fc241').replace(
        'ffffffff ffffffff', '00000000 00000000')
    verify(synthetic, challenge, 'board')
    cases = [(raw, challenge, 'board', 'capture mode'),
             (raw, bytes([challenge[0] ^ 1]) + challenge[1:], 'native', 'challenge mismatch'),
             ('\n'.join(lines[:-1]), challenge, 'native', 'incomplete or concatenated capture'),
             ('\n'.join(changed_sig), challenge, 'native', 'Falcon signature'),
             (synthetic.replace('00000000 00000000', '00000000 00f00000', 1), challenge,
              'board', 'coprocessor access enabled')]
    for capture, nonce, mode, expected in cases:
        try:
            verify(capture, nonce, mode)
        except ValueError as exc:
            require(str(exc) == expected, 'unexpected refusal: ' + str(exc))
        else:
            raise AssertionError('accepted control: ' + expected)
    result.update(negative_controls=len(cases), physical_captures=0)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action')
    sub.add_parser('emit-c')
    board = sub.add_parser('verify-board')
    board.add_argument('challenge_hex', help='original 32-byte challenge kept by the operator')
    board.add_argument('capture', type=Path)
    args = parser.parse_args()
    if args.action == 'emit-c':
        print(PROBE, end='')
        return
    if args.action == 'verify-board':
        with args.capture.open('rb') as stream:
            raw = stream.read(32769).decode('ascii')
        result = verify(raw, decode_hex(args.challenge_hex, 32), 'board')
    else:
        result = native_control()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
