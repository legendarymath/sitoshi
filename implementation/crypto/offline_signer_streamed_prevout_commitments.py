"""Measure an offline signer's BIP341 input hashing over a nonseekable transport.

The fixture producer owns the UTXO data. Authentication of that data, Bitcoin
script execution and physical device RAM are outside this measurement.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t)) exit(3);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

/* Each record carries wire-order outpoint, amount, scriptPubKey and sequence.
   The two script templates in this experiment have one-byte CompactSizes. */
static size_t read_field(unsigned field, unsigned char item[36]) {
    static const size_t widths[] = {36, 8, 0, 4};
    if (field == 2) {
        int length = fgetc(stdin);
        if (length != 22 && length != 34) exit(4);
        item[0] = (unsigned char)length;
        if (fread(item + 1, 1, (size_t)length, stdin) != (size_t)length) exit(4);
        return 1 + (size_t)length;
    }
    size_t length = widths[field];
    if (fread(item, 1, length, stdin) != length) exit(4);
    return length;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int rows = strcmp(argv[1], "rows") == 0;
    int columns = strcmp(argv[1], "columns") == 0;
    if (!rows && !columns && strcmp(argv[1], "replay")) return 2;
    char *end = NULL;
    unsigned long count = strtoul(argv[2], &end, 10);
    if (*end || count < 1 || count > 1024) return 2;
    static char io_buffer[256];
    if (setvbuf(stdin, io_buffer, _IOFBF, sizeof(io_buffer))) return 3;
    unsigned slots = rows ? 4 : 1;
    SHA256_CTX *ctx = calloc(slots, sizeof(*ctx));
    if (!ctx) return 3;
    unsigned char item[36], digest[4][SHA256_DIGEST_LENGTH];
    size_t consumed = 0;
    uint64_t start = cpu_ns();
    if (rows) {
        for (unsigned j = 0; j < 4; ++j) if (!SHA256_Init(ctx + j)) return 3;
    }
    for (unsigned pass = 0; pass < (rows ? 1u : 4u); ++pass) {
        if (!rows && !SHA256_Init(ctx)) return 3;
        for (unsigned long i = 0; i < count; ++i) {
            unsigned first = columns ? pass : 0;
            unsigned limit = columns ? pass + 1 : 4;
            for (unsigned j = first; j < limit; ++j) {
                size_t bytes = read_field(j, item);
                consumed += bytes;
                if (rows || j == pass) {
                    if (!SHA256_Update(ctx + (rows ? j : 0), item, bytes)) return 3;
                }
            }
        }
        if (!rows && !SHA256_Final(digest[pass], ctx)) return 3;
    }
    if (rows) {
        for (unsigned j = 0; j < 4; ++j) if (!SHA256_Final(digest[j], ctx + j)) return 3;
    }
    if (fgetc(stdin) != EOF || ferror(stdin)) return 4;
    uint64_t elapsed = cpu_ns() - start;
    printf("%zu %zu %zu %" PRIu64 "\n", consumed, slots * sizeof(*ctx),
           sizeof(io_buffer) + sizeof(item) + sizeof(digest), elapsed);
    for (unsigned j = 0; j < 4; ++j) {
        for (unsigned k = 0; k < SHA256_DIGEST_LENGTH; ++k) printf("%02x", digest[j][k]);
        putchar('\n');
    }
    free(ctx);
    return 0;
}
'''

MODES = ('rows', 'columns', 'replay')
SIZES = (1, 16, 256, 1024)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def prevout(index):
    label = struct.pack('<I', index)
    txid_wire = sha(b'prevout-stream/txid/' + label)
    script_hash = sha(b'prevout-stream/script/' + label)
    script = b'\x00\x14' + script_hash[:20] if index % 2 else b'\x00\x20' + script_hash
    return (txid_wire + struct.pack('<I', index % 3),
            struct.pack('<Q', 100000 + index), bytes([len(script)]) + script,
            struct.pack('<I', 0xfffffffd - index % 2))


def oracle(records):
    return tuple(sha(b''.join(column)) for column in zip(*records))


def payment_digest(commitments, amount, index):
    # Script-path SIGHASH_DEFAULT, no annex, no executed OP_CODESEPARATOR.
    # OP_TRUE is a digest fixture. PQ verification is separate from Script.
    output_script = b'\x00\x14' + sha(b'prevout-stream/recipient')[:20]
    output = struct.pack('<Q', amount) + bytes([len(output_script)]) + output_script
    leaf = tagged('TapLeaf', b'\xc0\x01\x51')
    tx_fields = struct.pack('<iI', 2, 0) + b''.join(commitments) + sha(output)
    extension = leaf + b'\x00' + struct.pack('<I', 0xffffffff)
    return tagged('TapSighash', b'\x00\x00' + tx_fields + b'\x02' + struct.pack('<I', index) + extension)


def wire_layouts(records):
    rows = b''.join(b''.join(record) for record in records)
    columns = b''.join(b''.join(column) for column in zip(*records))
    return {'rows': rows, 'columns': columns, 'replay': rows * 4}


def receive(binary, mode, count, data, expected):
    proc = subprocess.run([str(binary), mode, str(count)], input=data,
                          capture_output=True, check=True, timeout=15)
    lines = proc.stdout.decode('ascii').splitlines()
    require(len(lines) == 5, 'incomplete native receipt')
    consumed, contexts, buffers, elapsed = map(int, lines[0].split())
    actual = tuple(bytes.fromhex(line) for line in lines[1:])
    require(actual == expected, 'native commitment differs from independent field concatenation')
    require(consumed == len(data) and elapsed > 0, 'invalid byte or clock receipt')
    return actual, (consumed, contexts, buffers), elapsed


def algorithms():
    enabled = oqs.get_enabled_sig_mechanisms()
    names = {''.join(c for c in name.lower() if c.isalnum()): name for name in enabled}
    slh = next((names[k] for k in ('slhdsasha2128s', 'slhdsapuresha2128s') if k in names), None)
    require(slh is not None, 'stock pure SLH-DSA-SHA2-128s required')
    return ['Falcon-padded-512', 'ML-DSA-44', slh]


def run_layout(binary, count, schemes):
    records = [prevout(i) for i in range(count)]
    expected = oracle(records)
    wires = wire_layouts(records)
    pay = sum(int.from_bytes(r[1], 'little') for r in records) - 500
    index = count - 1
    digest = payment_digest(expected, pay, index)
    timings = {mode: [] for mode in MODES}
    storage = {}
    # All six orders give every mode two visits in each timing position.
    for order in itertools.permutations(MODES):
        for mode in order:
            parts, sizes, elapsed = receive(binary, mode, count, wires[mode], expected)
            require(payment_digest(parts, pay, index) == digest, 'payment digest mismatch')
            require(storage.setdefault(mode, sizes) == sizes, 'variable storage or byte count')
            timings[mode].append(elapsed)
    require(storage['rows'][0] == storage['columns'][0], 'one-pass byte totals differ')
    require(storage['replay'][0] == 4 * storage['rows'][0], 'missing row replay')
    require(storage['rows'][1] == 4 * storage['columns'][1], 'SHA context accounting')

    # Change one funding amount while retaining every output, including its value.
    # At multi-input sizes the changed amount belongs to a different input.
    first = records[0]
    altered = [(first[0], struct.pack('<Q', 100001), *first[2:]), *records[1:]]
    changed_parts = oracle(altered)
    require([i for i in range(4) if expected[i] != changed_parts[i]] == [1], 'amount isolation')
    for mode, wire in wire_layouts(altered).items():
        receive(binary, mode, count, wire, changed_parts)
    wrong = payment_digest(changed_parts, pay, index)
    require(wrong != digest, 'funding amount omitted from digest')
    signatures = {}
    for scheme in schemes:
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(digest)
            require(signer.verify(digest, sig, pk), scheme + ' rejected intended digest')
            require(not signer.verify(wrong, sig, pk), scheme + ' accepted changed funding amount')
            signatures[scheme] = {'pk_B': len(pk), 'sig_B': len(sig), 'changed_amount_rejected': True}
    return {'inputs': count, 'row_stream_sha256': sha(wires['rows']).hex(), 'digest': digest.hex(),
            'signatures': signatures, 'methods': {
                mode: {'pipe_B': storage[mode][0], 'hash_context_B': storage[mode][1],
                       'io_item_and_digest_buffers_B': storage[mode][2],
                       'native_cpu_ns': timings[mode], 'median_cpu_ns': statistics.median(timings[mode])}
                for mode in MODES}}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    schemes = algorithms()
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / 'prevout_reader.c'
        binary = Path(folder) / 'prevout_reader'
        source.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-O2', '-std=c11', '-Wno-deprecated-declarations',
                        str(source), '-o', str(binary), '-lcrypto'], check=True)
        results = [run_layout(binary, count, schemes) for count in SIZES]
    for mode in MODES:
        sizes = {(r['methods'][mode]['hash_context_B'], r['methods'][mode]['io_item_and_digest_buffers_B'])
                 for r in results}
        require(len(sizes) == 1, 'input-count-dependent signer buffers')
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'arch': platform.machine(),
                      'liboqs': oqs.oqs_version(), 'results': results,
                      'scope': 'Authenticated-prevout assumption. Columns require a field-ordered source. '
                               'Replay transmits four identical copies of the row stream. Byte counts cover '
                               'prevout data only. CPU timings cover native pipe reads and hashing. Explicit '
                               'buffer sizes exclude call stacks, library internals, allocator overhead and '
                               'signing. No physical device or consensus price measured.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
