#!/usr/bin/env python3
"""Measure lossless transport of the top two XMSS layers of stock SLH-DSA signatures."""
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'slh128s_upper_tree_relay_batch.json'
SIZES = (16, 64, 256, 1024)
SIG_BYTES = 7856
HEADER = struct.Struct('<4sBH')
MAGIC = b'SUR1'
# Two XMSS signatures, each comprising one WOTS+ signature and nine path nodes.
FIELD_BYTES = ([35 * 16] + [16] * 9) * 2
PREFIX = SIG_BYTES - sum(FIELD_BYTES)

# The native encoder treats fields as opaque byte strings. A reference names an
# earlier row in the same column. No key or hash assumption is needed to expand it.
RUST = r'''
use std::collections::HashMap;
use std::io::{self, Read, Write};

const WIDTH: usize = 7856;
const LAYER: usize = 704;
const PREFIX: usize = WIDTH - 2 * LAYER;

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let count = input.len() / WIDTH;
    if input.len() % WIDTH != 0 || !(1..=1024).contains(&count) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "signature batch length"));
    }
    let mut seen: Vec<HashMap<&[u8], u16>> = (0..20).map(|_| HashMap::new()).collect();
    let mut packed = Vec::with_capacity(input.len());
    for (row, sig) in input.chunks_exact(WIDTH).enumerate() {
        let flag_pos = packed.len();
        packed.extend_from_slice(&[0; 3]);
        packed.extend_from_slice(&sig[..PREFIX]);
        let mut flags = 0u32;
        let mut pos = PREFIX;
        for (column, table) in seen.iter_mut().enumerate() {
            let width = if column % 10 == 0 { 560 } else { 16 };
            let field = &sig[pos..pos + width];
            pos += width;
            if let Some(previous) = table.get(field) {
                flags |= 1 << column;
                packed.extend_from_slice(&previous.to_le_bytes());
            } else {
                table.insert(field, row as u16);
                packed.extend_from_slice(field);
            }
        }
        assert_eq!(pos, WIDTH);
        packed[flag_pos..flag_pos + 3].copy_from_slice(&flags.to_le_bytes()[..3]);
    }
    let use_packed = packed.len() < input.len();
    let mut out = io::BufWriter::new(io::stdout().lock());
    out.write_all(b"SUR1")?;
    out.write_all(&[u8::from(use_packed)])?;
    out.write_all(&(count as u16).to_le_bytes())?;
    out.write_all(if use_packed { &packed } else { &input })?;
    out.flush()
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.upper() if c.isalnum())
        if normalized in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'):
            return name
    raise RuntimeError('FIPS 205 pure SLH-DSA-SHA2-128s is required')


def digest(index):
    return hashlib.sha256(b'Sitoshi/SLH/relay-batch/v1\x00' + index.to_bytes(4, 'big')).digest()


def sign_chunk(job):
    name, shared_pk, ephemeral_sk, start, stop = job
    rows = []
    if ephemeral_sk is not None:
        with oqs.Signature(name, secret_key=ephemeral_sk) as signer:
            for i in range(start, stop):
                rows.append((shared_pk, signer.sign(digest(i))))
    else:
        for i in range(start, stop):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                rows.append((pk, signer.sign(digest(i))))
    return rows


def raw_frame(signatures):
    return HEADER.pack(MAGIC, 0, len(signatures)) + b''.join(signatures)


def encode(binary, signatures):
    return subprocess.run([str(binary)], input=b''.join(signatures), stdout=subprocess.PIPE, check=True).stdout


def decode(frame):
    require(len(frame) >= HEADER.size, 'short header')
    magic, mode, count = HEADER.unpack_from(frame)
    require(magic == MAGIC and mode in (0, 1) and 1 <= count <= max(SIZES), 'bad header')
    pos = HEADER.size
    if mode == 0:
        require(len(frame) == pos + count * SIG_BYTES, 'raw length')
        return [frame[i:i + SIG_BYTES] for i in range(pos, len(frame), SIG_BYTES)], (0, 0)
    rows = []
    wots_refs = path_refs = 0
    for row_number in range(count):
        require(pos + 3 + PREFIX <= len(frame), 'short row')
        flags = int.from_bytes(frame[pos:pos + 3], 'little')
        require(flags < 1 << len(FIELD_BYTES), 'reserved flag bits')
        pos += 3
        row = bytearray(frame[pos:pos + PREFIX])
        pos += PREFIX
        for column, width in enumerate(FIELD_BYTES):
            if flags & (1 << column):
                require(pos + 2 <= len(frame), 'short reference')
                previous = int.from_bytes(frame[pos:pos + 2], 'little')
                require(previous < row_number, 'reference outside prior rows')
                pos += 2
                offset = len(row)
                row.extend(rows[previous][offset:offset + width])
                if column in (0, 10):
                    wots_refs += 1
                else:
                    path_refs += 1
            else:
                require(pos + width <= len(frame), 'short literal')
                row.extend(frame[pos:pos + width])
                pos += width
        require(len(row) == SIG_BYTES, 'expanded signature length')
        rows.append(bytes(row))
    require(pos == len(frame), 'unconsumed bytes')
    return rows, (wots_refs, path_refs)


def codec_selftest(binary):
    a = hashlib.shake_256(b'codec fixture A').digest(SIG_BYTES)
    b = hashlib.shake_256(b'codec fixture B').digest(SIG_BYTES)
    require(encode(binary, [a, b]) == raw_frame([a, b]), 'raw fallback')
    frame = encode(binary, [a, b, a])
    restored, refs = decode(frame)
    require(frame[4] == 1 and restored == [a, b, a] and refs == (2, 18), 'reference round trip')
    # Exercise a mixed bitmap with a nonzero source row and just one shared field.
    c = bytearray(hashlib.shake_256(b'codec fixture C').digest(SIG_BYTES))
    c[-16:] = b[-16:]
    mixed = [a, b, bytes(c)]
    require(decode(encode(binary, mixed)) == (mixed, (0, 1)), 'single final-field reference')
    for incomplete in (frame[:-1], frame + b'\x00'):
        try:
            decode(incomplete)
        except ValueError:
            continue
        raise RuntimeError('frame boundary check')


def receive(verifier, frame, keys, messages):
    begin = time.process_time_ns()
    signatures, _ = decode(frame)
    for key, message, sig in zip(keys, messages, signatures, strict=True):
        if not verifier.verify(message, sig, key):
            raise ValueError('stock verifier rejected recovered signature')
    return time.process_time_ns() - begin


def measure(binary, verifier, rows):
    keys, signatures = map(list, zip(*rows))
    messages = [digest(i) for i in range(len(rows))]
    raw = raw_frame(signatures)
    packed = encode(binary, signatures)
    restored, (wots, auth) = decode(packed)
    require(restored == signatures, 'signature bytes changed')
    require(len(packed) <= len(raw), 'raw fallback exceeded')
    expected_savings = wots * (560 - 2) + auth * (16 - 2) - 3 * len(rows) if packed[4] else 0
    require(len(raw) - len(packed) == expected_savings, 'wire accounting')
    frames = {'raw': raw, 'selected': packed}
    for frame in frames.values():
        receive(verifier, frame, keys, messages)
    runs = []
    for turn in range(4):
        order = ('raw', 'selected') if turn % 2 == 0 else ('selected', 'raw')
        runs.append({label: receive(verifier, frames[label], keys, messages) for label in order})
    corpus = hashlib.sha256()
    for key, msg, sig in zip(keys, messages, signatures, strict=True):
        corpus.update(key + msg + sig)
    return {'count': len(rows), 'distinct_keys': len(set(keys)), 'mode': 'references' if packed[4] else 'raw',
            'raw_frame_bytes': len(raw), 'selected_frame_bytes': len(packed), 'bytes_saved': expected_savings,
            'wots_references': wots, 'auth_node_references': auth, 'corpus_sha256': corpus.hexdigest(),
            'frame_sha256': hashlib.sha256(packed).hexdigest(), 'receiver_process_ns': runs,
            'median_paired_receiver_ratio': statistics.median(r['selected'] / r['raw'] for r in runs)}


def main():
    name = algorithm()
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(12, len(allowed))
    with oqs.Signature(name) as generator:
        shared_pk = generator.generate_keypair()
        ephemeral_sk = generator.export_secret_key()
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp) / 'encode.rs'
        binary = Path(temp) / 'encode'
        src.write_text(RUST, encoding='utf-8')
        subprocess.run(['rustc', '-O', str(src), '-o', str(binary)], check=True)
        codec_selftest(binary)
        corpora = {}
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for label, pk, sk in [('shared', shared_pk, ephemeral_sk), ('fresh', None, None)]:
                jobs = [(name, pk, sk, i, i + 16) for i in range(0, max(SIZES), 16)]
                rows = [row for chunk in pool.map(sign_chunk, jobs) for row in chunk]
                require(len(rows) == max(SIZES) and all(len(k) == 32 and len(s) == SIG_BYTES for k, s in rows), 'stock dimensions')
                require(len({k for k, _ in rows}) == (1 if label == 'shared' else len(rows)), 'key control')
                corpora[label] = rows
        cpu = allowed[os.getpid() % len(allowed)]
        os.sched_setaffinity(0, {cpu})
        try:
            with oqs.Signature(name) as verifier:
                results = {label: [measure(binary, verifier, rows[:n]) for n in SIZES] for label, rows in corpora.items()}
        finally:
            os.sched_setaffinity(0, set(allowed))
    record = {'schema': 1, 'algorithm': name, 'liboqs': oqs.oqs_version(), 'platform': platform.platform(),
              'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(), 'receiver_cpu': cpu,
              'signing_workers': workers, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Both frames carry only signatures. Keys, messages and transaction framing are external. Receiver CPU includes Python decoding and every stock verification. Corpora use fresh test randomness on each execution. Each smaller batch is a prefix of its 1024-row corpus.',
              'panels': results, 'status': 'PASS'}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        temporary = Path(out.name)
        json.dump(record, out, indent=2, sort_keys=True)
        out.write('\n')
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(),
                      'panels': {label: [[r['count'], r['selected_frame_bytes'], r['bytes_saved'], r['median_paired_receiver_ratio']] for r in panel] for label, panel in results.items()},
                      'columns': ['payments', 'frame_bytes', 'bytes_saved', 'paired_receiver_cpu_ratio']}))


if __name__ == '__main__':
    main()
