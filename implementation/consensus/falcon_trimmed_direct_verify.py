"""Compare two receive paths for the same trimmed Falcon records on one CPU.

The stock padded representation remains the reference. This tests liboqs API
interoperability and signature-item transport on public synthetic messages.
Timing covers CompactSize parsing and signature verification. Transaction
hashing, networking, script execution and consensus pricing are outside it.
"""
import argparse
import base64
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


N = 256
ROUNDS = 12
PK = 897
SIG = 666
STRIDE = 32 + PK + SIG
SCHEMA = 'sitoshi/falcon-trimmed-direct/1'
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks' / 'falcon_trimmed_direct_verify.json'
MODES = ('stock_padded', 'trimmed_restore', 'trimmed_direct')

# The timed loop calls the public OQS_SIG_verify symbol from the same mapped
# library as the fixture generator. The two trimmed modes share a wire buffer.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int run_panel(int mode, verify_fn verify, const void *ctx, size_t count,
              const uint8_t *messages, const uint8_t *keys,
              const uint8_t *wire, size_t wire_len) {
    size_t pos = 0;
    int accepted = 0;
    uint8_t restored[666];
    for (size_t i = 0; i < count; ++i) {
        if (pos >= wire_len) return -1;
        size_t n = wire[pos++];
        if (n == 253) {
            if (wire_len - pos < 2) return -1;
            n = (size_t)wire[pos] | ((size_t)wire[pos + 1] << 8);
            pos += 2;
            if (n < 253) return -1;
        } else if (n > 253) return -1;
        if (n <= 41 || n > 666 || n > wire_len - pos) return -1;
        const uint8_t *sig = wire + pos;
        pos += n;
        if (sig[0] != 0x39) return -1;
        if (mode == 0 && n != 666) return -1;
        if (mode != 0 && sig[n - 1] == 0) return -1;
        if (mode == 1) {
            memcpy(restored, sig, n);
            memset(restored + n, 0, sizeof(restored) - n);
            sig = restored;
            n = sizeof(restored);
        }
        accepted += verify(ctx, messages + 32*i, 32, sig, n, keys + 897*i) == 0;
    }
    return pos == wire_len ? accepted : -1;
}
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def item(payload):
    n = len(payload)
    prefix = bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')
    return prefix + payload


def compressed_end(sig):
    """Locate the end by decoding 512 coefficients independently of rstrip."""
    assert len(sig) == SIG and sig[0] == 0x39
    bit = 41 * 8

    def take():
        nonlocal bit
        if bit >= 8 * len(sig):
            raise ValueError('unterminated coefficient')
        value = (sig[bit // 8] >> (7 - bit % 8)) & 1
        bit += 1
        return value

    for _ in range(512):
        sign = take()
        magnitude = 0
        for _ in range(7):
            magnitude = (magnitude << 1) | take()
        while take() == 0:
            magnitude += 128
            if magnitude > 2047:
                raise ValueError('coefficient out of range')
        if sign and magnitude == 0:
            raise ValueError('negative zero')
    end = (bit + 7) // 8
    while bit % 8:
        assert take() == 0
    assert sig[end:] == bytes(SIG - end)
    return end


def make_fixtures():
    records = bytearray()
    for i in range(N):
        msg = hashlib.sha256(b'Sitoshi/FalconTrimDirect/v1/' + i.to_bytes(4, 'little')).digest()
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        assert len(pk) == PK and len(sig) == SIG
        records.extend(msg + pk + sig)
    return bytes(records)


def inputs(blob):
    assert len(blob) == N * STRIDE
    rows = [blob[i:i + STRIDE] for i in range(0, len(blob), STRIDE)]
    messages = [r[:32] for r in rows]
    keys = [r[32:32 + PK] for r in rows]
    padded = [r[32 + PK:] for r in rows]
    assert all(len(set(column)) == N for column in (messages, keys, padded))
    short = [s[:compressed_end(s)] for s in padded]
    assert all(t == s.rstrip(b'\x00') and t.ljust(SIG, b'\x00') == s for s, t in zip(padded, short))
    with oqs.Signature('Falcon-512') as variable, oqs.Signature('Falcon-padded-512') as stock:
        # A healthy variable-length verifier must accept its own signer on this build.
        control_key = variable.generate_keypair()
        control_sig = variable.sign(messages[0])
        assert variable.verify(messages[0], control_sig, control_key)
        assert not variable.verify(messages[1], control_sig, control_key)
        direct = []
        for i, (m, k, s, t) in enumerate(zip(messages, keys, padded, short)):
            assert stock.verify(m, s, k)
            direct.append(bool(variable.verify(m, t, k)))
            other = (i + 1) % N
            assert not stock.verify(messages[other], s, k)
            assert not variable.verify(messages[other], t, k)
            assert not variable.verify(m, t, keys[other])
    wire = (b''.join(map(item, padded)), b''.join(map(item, short)))
    return b''.join(messages), b''.join(keys), wire, direct


def mapped_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs, found {paths}')
    return paths.pop()


def paired_summary(samples, modes):
    assert len(samples) == ROUNDS
    orders = [tuple(r['order']) for r in samples]
    permutations = list(itertools.permutations(modes))
    assert all(orders.count(p) == ROUNDS // len(permutations) for p in permutations)
    for r in samples:
        assert set(r['ns']) == set(modes) and all(type(v) is int and v > 0 for v in r['ns'].values())
    out = {'median_ns_per_signature': {m: statistics.median(r['ns'][m] / N for r in samples) for m in modes}}
    if 'trimmed_direct' in modes:
        pairs = [(r['ns']['trimmed_direct'], r['ns']['trimmed_restore']) for r in samples]
        out['median_paired_direct_minus_restore_ns_per_signature'] = statistics.median((d - s) / N for d, s in pairs)
        out['median_paired_direct_over_restore'] = statistics.median(d / s for d, s in pairs)
        out['direct_faster_rounds'] = sum(d < s for d, s in pairs)
    return out


def native_panel(tmp, path, messages, keys, wire, direct, measure):
    src = tmp / 'panel.c'
    so = tmp / 'panel.so'
    src.write_text(C_SOURCE)
    subprocess.run(['cc', '-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    backend = ct.CDLL(str(path))
    backend.OQS_SIG_new.argtypes = [ct.c_char_p]
    backend.OQS_SIG_new.restype = ct.c_void_p
    backend.OQS_SIG_free.argtypes = [ct.c_void_p]
    backend.OQS_SIG_free.restype = None
    verify = ct.cast(backend.OQS_SIG_verify, ct.c_void_p)
    helper = ct.CDLL(str(so))
    run = helper.run_panel
    run.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_size_t]
    run.restype = ct.c_int
    padded = backend.OQS_SIG_new(b'Falcon-padded-512')
    variable = backend.OQS_SIG_new(b'Falcon-512')
    try:
        assert padded and variable
        args = {}
        for i, m in enumerate(MODES):
            buf = wire[int(i != 0)]
            args[m] = (i, verify, variable if i == 2 else padded, N, messages, keys, buf, len(buf))
            expected = sum(direct) if i == 2 else N
            assert run(*args[m]) == expected
            for bad in (buf[:-1], buf + b'\x00', b'\xfd\x01\x00' + buf, b'\xfe' + buf):
                assert run(*args[m][:-2], bad, len(bad)) == -1
        # Match direct admissions row by row across the Python and native paths.
        pos = 0
        compact = wire[1]
        for i, expected in enumerate(direct):
            lead = compact[pos]
            width = 3 if lead == 253 else 1
            n = int.from_bytes(compact[pos + 1:pos + 3], 'little') if width == 3 else lead
            record = compact[pos:pos + width + n]
            assert run(2, verify, variable, 1, messages[32*i:32*(i+1)], keys[PK*i:PK*(i+1)], record, len(record)) == int(expected)
            pos += len(record)
        assert pos == len(compact)
        modes = MODES if all(direct) else MODES[:2]
        samples = []
        if measure:
            orders = list(itertools.permutations(modes))
            schedule = (orders + list(reversed(orders))) * (ROUNDS // (2 * len(orders)))
            for order in schedule:
                times = {}
                for m in order:
                    start = time.perf_counter_ns()
                    accepted = run(*args[m])
                    elapsed = time.perf_counter_ns() - start
                    assert accepted == N
                    times[m] = elapsed
                samples.append({'order': list(order), 'ns': times})
        return list(modes), samples
    finally:
        if variable:
            backend.OQS_SIG_free(variable)
        if padded:
            backend.OQS_SIG_free(padded)


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    replay = parser.parse_args().replay
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    old = json.loads(OUT.read_text()) if replay else None
    blob = base64.b64decode(old['public_records_base64'], validate=True) if replay else make_fixtures()
    messages, keys, wire, direct = inputs(blob)
    path = mapped_oqs()
    with tempfile.TemporaryDirectory() as folder:
        modes, raw = native_panel(Path(folder), path, messages, keys, wire, direct, not replay)
    facts = {'schema': SCHEMA, 'fixture_sha256': digest(blob), 'count': N,
             'direct_accepted': sum(direct), 'direct_rejected_indices': [i for i, v in enumerate(direct) if not v],
             'exact_padded_reconstructions': N, 'modes_timed': modes,
             'padded_item_bytes': len(wire[0]), 'trimmed_item_bytes': len(wire[1]),
             'signature_item_bytes_saved': len(wire[0]) - len(wire[1]),
             'liboqs_sha256': digest(path.read_bytes())}
    if replay:
        assert all(old[k] == v for k, v in facts.items())
        assert paired_summary(old['samples'], modes) == old['timing']
        print(json.dumps({'status': 'REPLAY_PASSED', **facts, 'timing': old['timing']}))
        return
    model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine())
    receipt = {**facts, 'architecture': platform.machine(), 'cpu_model': model, 'logical_cpu': cpu,
               'public_record_layout': '32-byte message || 897-byte public key || 666-byte stock signature',
               'public_records_base64': base64.b64encode(blob).decode('ascii'), 'samples': raw,
               'timing': paired_summary(raw, modes),
               'scope': 'Hot one-core signature-item receive loop. Direct uses the variable-length liboqs entry point. Any timing difference includes backend differences. No block weight or consensus charge is inferred.'}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False) as f:
        temporary = Path(f.name)
        try:
            json.dump(receipt, f, separators=(',', ':'), allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        written = json.loads(temporary.read_text())
        assert written == receipt
        assert paired_summary(written['samples'], modes) == written['timing']
        temporary.replace(OUT)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'MEASURED', 'receipt': str(OUT.relative_to(ROOT)), **facts, 'timing': receipt['timing']}))


if __name__ == '__main__':
    main()
