"""Measure lossless ML-DSA-44 relay framing on independently keyed payments.

Run with python3 on the Linux Core pod. --replay FILE verifies a public receipt.
The frame carries one mode byte, a CompactSize count, then CompactSize-prefixed
public keys and signature bodies. Modes 2 and 3 encode gaps across the four
256-position hint rows with Rice parameters 3 and 4. Consensus signatures and
the 32-byte payment digests supplied to the receiver are identical across modes.
"""
import argparse
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import oqs


WIDTHS = (1, 4, 16, 64)
MODES = ('stock', 'trimmed', 'rice3', 'rice4')
PREFIX = 2336
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'mldsa44_native_gap_relay.json'

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX = 2336, SIG = 2420, KEY = 1312, LIMIT = 80 };
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
typedef struct { const uint8_t *p; size_t left; } reader;

static const uint8_t *take(reader *r, size_t n) {
    if (n > r->left) return NULL;
    const uint8_t *p = r->p;
    r->p += n;
    r->left -= n;
    return p;
}

/* The largest field in this format is below 65536 bytes. */
static int compact(reader *r, size_t *value) {
    const uint8_t *p = take(r, 1);
    if (!p) return 0;
    if (*p < 253) { *value = *p; return 1; }
    if (*p != 253 || !(p = take(r, 2))) return 0;
    *value = (size_t)p[0] + 256u * p[1];
    return *value >= 253;
}

static int bit(const uint8_t *data, size_t total, size_t *cursor) {
    if (*cursor >= total) return -1;
    size_t i = (*cursor)++;
    return (data[i / 8] >> (7 - i % 8)) & 1;
}

static int expand_gaps(const uint8_t *p, size_t len, int k, uint8_t *tail) {
    if (!len || p[0] > LIMIT) return 0;
    unsigned hints = *p++;
    size_t bits = (len - 1) * 8, cursor = 0;
    int previous = -1;
    for (unsigned i = 0; i < hints; ++i) {
        int q = 0, b, remainder = 0;
        while ((b = bit(p, bits, &cursor)) == 0) {
            if (++q > (1023 >> k)) return 0;
        }
        if (b < 0) return 0;
        for (int j = 0; j < k; ++j) {
            b = bit(p, bits, &cursor);
            if (b < 0) return 0;
            remainder = 2 * remainder + b;
        }
        int pos = previous + 1 + (q << k) + remainder;
        if (pos >= 1024) return 0;
        tail[i] = (uint8_t)(pos % 256);
        ++tail[LIMIT + pos / 256];
        previous = pos;
    }
    if (bits - cursor >= 8) return 0;
    while (cursor < bits) if (bit(p, bits, &cursor) != 0) return 0;
    for (int row = 1; row < 4; ++row) tail[LIMIT + row] += tail[LIMIT + row - 1];
    return 1;
}

static int expand_trimmed(const uint8_t *p, size_t len, uint8_t *tail) {
    if (len < 4 || p[3] > LIMIT || len != 4u + p[3]) return 0;
    for (int row = 0; row < 3; ++row) if (p[row] > p[row + 1]) return 0;
    memcpy(tail + LIMIT, p, 4);
    memcpy(tail, p + 4, p[3]);
    return 1;
}

/* In measured calls the stock mode passes the incoming signature directly to
   liboqs. Compact modes reconstruct one signature at a time on the stack. */
int receive(const uint8_t *frame, size_t len, const uint8_t *messages, size_t n,
            const OQS_SIG *ctx, verify_fn verify, uint8_t *replay) {
    reader r = {frame, len};
    const uint8_t *mode = take(&r, 1);
    size_t count;
    if (!mode || *mode > 3 || !compact(&r, &count) || count != n || !n || n > 64) return 0;
    if (!verify && !replay) return 0;
    uint8_t scratch[SIG];
    for (size_t i = 0; i < n; ++i) {
        size_t key_len, body_len;
        if (!compact(&r, &key_len) || key_len != KEY) return 0;
        const uint8_t *key = take(&r, key_len);
        if (!key || !compact(&r, &body_len)) return 0;
        const uint8_t *body = take(&r, body_len);
        if (!body) return 0;
        const uint8_t *sig = body;
        if (*mode == 0) {
            if (body_len != SIG) return 0;
        } else {
            if (body_len < PREFIX) return 0;
            memcpy(scratch, body, PREFIX);
            uint8_t *tail = scratch + PREFIX;
            memset(tail, 0, SIG - PREFIX);
            int ok = *mode == 1 ? expand_trimmed(body + PREFIX, body_len - PREFIX, tail)
                                : expand_gaps(body + PREFIX, body_len - PREFIX, *mode + 1, tail);
            if (!ok) return 0;
            sig = scratch;
        }
        if (verify && verify(ctx, messages + 32 * i, 32, sig, SIG, key) != 0) return 0;
        if (replay) memcpy(replay + SIG * i, sig, SIG);
    }
    return r.left == 0;
}
'''


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    return b'\xfd' + n.to_bytes(2, 'little')


def item(data):
    return compact(len(data)) + data


def positions(signature):
    require(len(signature) == 2420, 'unexpected ML-DSA-44 signature size')
    tail = signature[PREFIX:]
    result = []
    start = 0
    for row, end in enumerate(tail[80:]):
        require(start <= end <= 80, 'invalid row boundary')
        local = list(tail[start:end])
        require(all(a < b for a, b in zip(local, local[1:])), 'unordered hints')
        result.extend(256 * row + x for x in local)
        start = end
    require(not any(tail[start:80]), 'nonzero unused hint')
    return result


def gap_tail(points, k):
    # MSB first. Each gap uses q zero bits, a one, then k remainder bits.
    acc = used = 0
    previous = -1
    out = bytearray([len(points)])
    for pos in points:
        gap = pos - previous - 1
        quotient, remainder = divmod(gap, 1 << k)
        width = quotient + 1 + k
        acc = (acc << width) | (1 << k) | remainder
        used += width
        while used >= 8:
            used -= 8
            out.append(acc >> used)
            acc &= (1 << used) - 1
        previous = pos
    if used:
        out.append(acc << (8 - used))
    return bytes(out)


def make_frame(rows, mode):
    out = bytearray(bytes([mode]) + compact(len(rows)))
    for key, sig, _ in rows:
        require(len(key) == 1312, 'unexpected ML-DSA-44 public key size')
        points = positions(sig)
        if mode == 0:
            body = sig
        elif mode == 1:
            body = sig[:PREFIX] + sig[-4:] + sig[PREFIX:PREFIX + len(points)]
        else:
            body = sig[:PREFIX] + gap_tail(points, mode + 1)
        out.extend(item(key))
        out.extend(item(body))
    return bytes(out)


class Receiver:
    def __init__(self, tmp):
        src = Path(tmp) / 'receiver.c'
        obj = Path(tmp) / 'receiver.so'
        src.write_text(NATIVE)
        subprocess.run(['cc', '-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(obj)], check=True)
        self.module = ct.CDLL(str(obj))
        self.call = self.module.receive
        self.call.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_void_p, ct.c_void_p]
        self.call.restype = ct.c_int
        with oqs.Signature('ML-DSA-44'):
            pass
        libraries = set()
        for line in Path('/proc/self/maps').read_text().splitlines():
            fields = line.split(maxsplit=5)
            if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
                libraries.add(Path(fields[5]).resolve())
        require(len(libraries) == 1, f'expected one loaded liboqs, found {libraries}')
        self.library_path = libraries.pop()
        self.lib = ct.CDLL(str(self.library_path))
        self.lib.OQS_SIG_new.argtypes = [ct.c_char_p]
        self.lib.OQS_SIG_new.restype = ct.c_void_p
        self.lib.OQS_SIG_free.argtypes = [ct.c_void_p]
        self.lib.OQS_SIG_free.restype = None
        self.verify = ct.cast(self.lib.OQS_SIG_verify, ct.c_void_p)
        self.ctx = self.lib.OQS_SIG_new(b'ML-DSA-44')
        require(self.ctx, 'native ML-DSA-44 context unavailable')

    def close(self):
        self.lib.OQS_SIG_free(self.ctx)

    def args(self, frame, messages, output=None, verify=True):
        return (frame, len(frame), messages, len(messages) // 32, self.ctx, self.verify if verify else None, output)


def boundary_tests(rx):
    for points in ([], [0], [1023], [255, 256, 511, 512, 767, 768], list(range(80)), list(range(944, 1024))):
        ends = bytes(sum(x < 256 * (r + 1) for x in points) for r in range(4))
        sig = bytes(PREFIX) + bytes(x % 256 for x in points) + bytes(80 - len(points)) + ends
        rows = [(bytes(1312), sig, bytes(32))]
        for mode in range(4):
            output = ct.create_string_buffer(2420)
            frame = make_frame(rows, mode)
            require(rx.call(*rx.args(frame, bytes(32), output, False)) == 1 and output.raw == sig, 'boundary round trip')
            require(rx.call(*rx.args(frame[:-1], bytes(32), output, False)) == 0, 'truncation accepted')
            require(rx.call(*rx.args(frame + b'\0', bytes(32), output, False)) == 0, 'trailing byte accepted')
            if points == [0] and mode >= 2:
                bad = frame[:-1] + bytes([frame[-1] | 1])
                require(rx.call(*rx.args(bad, bytes(32), output, False)) == 0, 'nonzero bit padding accepted')


def generate():
    rows = []
    for i in range(max(WIDTHS)):
        msg = hashlib.sha256(b'Sitoshi/MLDSA44/gap-relay/payment/v1\0' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'fixture signature failed')
        rows.append((pk, sig, msg))
    return rows


def panel(rx, rows, timed):
    n = len(rows)
    msgs = b''.join(msg for _, _, msg in rows)
    expected = b''.join(sig for _, sig, _ in rows)
    frames = [make_frame(rows, mode) for mode in range(4)]
    args = [rx.args(frame, msgs) for frame in frames]
    for frame in frames:
        output = ct.create_string_buffer(2420 * n)
        require(rx.call(*rx.args(frame, msgs, output)) == 1 and output.raw == expected, 'public replay mismatch')
        changed = bytes([msgs[0] ^ 1]) + msgs[1:]
        require(rx.call(*rx.args(frame, changed)) == 0, 'accepted changed payment')
    result = {'wallets': n, 'frame_B': dict(zip(MODES, map(len, frames))), 'frame_sha256': dict(zip(MODES, map(digest, frames)))}
    if not timed:
        return result
    times = {name: [] for name in MODES}
    # Each format occupies each order position equally in each eight-trial cycle.
    for trial in range(16):
        order = [(trial + i) % 4 for i in range(4)]
        if (trial // 4) % 2:
            order.reverse()
        for mode in order:
            start = time.thread_time_ns()
            ok = rx.call(*args[mode])
            elapsed = time.thread_time_ns() - start
            require(ok == 1, 'timed verification failed')
            times[MODES[mode]].append(elapsed)
    result['receiver_thread_ns'] = times
    result['median_receiver_ns'] = {name: statistics.median(v) for name, v in times.items()}
    result['median_paired_extra_ns'] = {name: statistics.median(x - y for x, y in zip(v, times['stock'])) for name, v in times.items()}
    return result


def read_rows(data):
    rows = [tuple(bytes.fromhex(record[k]) for k in ('key', 'signature', 'message')) for record in data['fixtures']]
    require(len(rows) == 64 and len({pk for pk, _, _ in rows}) == 64, 'independent fixture keys required')
    require(all(len(msg) == 32 for _, _, msg in rows) and len({msg for _, _, msg in rows}) == 64, 'distinct payment digests required')
    return rows


def run(rx, replay):
    boundary_tests(rx)
    if replay:
        data = json.loads(replay.read_text())
        rows = read_rows(data)
        require([p['wallets'] for p in data['panels']] == list(WIDTHS), 'receipt widths differ')
        for n, saved in zip(WIDTHS, data['panels']):
            fresh = panel(rx, rows[:n], False)
            require(all(saved[k] == v for k, v in fresh.items()), 'receipt frame mismatch')
        print(json.dumps({'public_replay': 'passed', 'wallets': len(rows)}), flush=True)
        return
    rows = generate()
    panels = [panel(rx, rows[:n], True) for n in WIDTHS]
    data = {'format': 'mldsa44-native-gap-relay-v1', 'machine': platform.machine(), 'kernel': platform.release(), 'pinned_cpu': list(os.sched_getaffinity(0)), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'liboqs_sha256': digest(rx.library_path.read_bytes()), 'native_source_sha256': digest(NATIVE.encode()), 'panels': panels, 'fixtures': [dict(key=k.hex(), signature=s.hex(), message=m.hex()) for k, s, m in rows], 'scope': 'One fresh key and synthetic payment digest per wallet. Frame includes the mode, count, public keys and signature bodies. Receiver CPU includes one Python-to-C call, parsing, reconstruction where needed and all stock liboqs checks. Sender CPU, network transport, transaction weight and block connection are outside the measurement. The stock frame includes one mode byte beyond T2792 framing.'}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DEST.parent, delete=False) as out:
        pending = Path(out.name)
    try:
        pending.write_text(json.dumps(data, separators=(',', ':'), allow_nan=False) + '\n')
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--replay', str(pending)], check=True)
        sha = digest(pending.read_bytes())
        os.replace(pending, DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'dataset': 'benchmarks/' + DEST.name, 'sha256': sha, 'panels': [{k: p[k] for k in ('wallets', 'frame_B', 'median_receiver_ns', 'median_paired_extra_ns')} for p in panels]}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path)
    args = parser.parse_args()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        rx = Receiver(tmp)
        try:
            run(rx, args.replay)
        finally:
            rx.close()


if __name__ == '__main__':
    main()
