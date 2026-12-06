"""Measure reversible SLH-DSA-SHA2-128s relay compression on real signatures.

The ordered input count, keys and messages are supplied by the caller. The wire
frame carries every byte needed to restore the ordered stock signatures. A raw
frame starts with 0. A dictionary frame starts with 1 and a nine-byte bitmap,
then the per-signature prefixes, then 70 columns in layer order. Each layer has
one 560-byte WOTS+ signature and nine 16-byte authentication nodes. A set bit
selects a u16 little-endian dictionary count, first-occurrence dictionary values
and LSB-first packed indices. A singleton dictionary has no index bytes.
"""
import concurrent.futures
import hashlib
import json
import multiprocessing
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


SIG = 7856
SIZES = (16, 64, 256, 1024)
RUST = r'''
use std::{collections::BTreeMap, env, fs, hint::black_box, time::Instant};

const SIG: usize = 7856;
const PREFIX: usize = 2928;
const MASK: usize = 9;
type ResultT<T> = Result<T, &'static str>;

fn width(col: usize) -> usize { if col % 10 == 0 { 560 } else { 16 } }
fn bits(count: usize) -> usize { (usize::BITS - (count - 1).leading_zeros()) as usize }
fn raw_frame(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + raw.len());
    out.push(0);
    out.extend_from_slice(raw);
    out
}
fn pack(raw: &[u8], n: usize) -> ResultT<Vec<u8>> {
    if raw.len() != n * SIG { return Err("wrong raw length"); }
    let mut out = vec![0; 1 + MASK];
    out[0] = 1;
    for row in raw.chunks_exact(SIG) { out.extend_from_slice(&row[..PREFIX]); }
    let mut off = PREFIX;
    for col in 0..70 {
        let w = width(col);
        let mut ids = BTreeMap::new();
        let mut dictionary = Vec::new();
        let mut indices = Vec::with_capacity(n);
        for row in raw.chunks_exact(SIG) {
            let value = &row[off..off+w];
            let id = *ids.entry(value).or_insert_with(|| {
                dictionary.push(value);
                dictionary.len() - 1
            });
            indices.push(id);
        }
        let count = dictionary.len();
        let b = bits(count);
        let index_bytes = (n * b + 7) / 8;
        if 2 + count * w + index_bytes < n * w {
            out[1 + col / 8] |= 1 << (col % 8);
            out.extend_from_slice(&(count as u16).to_le_bytes());
            for value in dictionary { out.extend_from_slice(value); }
            let start = out.len();
            out.resize(start + index_bytes, 0);
            for (i, id) in indices.into_iter().enumerate() {
                for j in 0..b {
                    let pos = i*b + j;
                    out[start + pos/8] |= (((id >> j) & 1) as u8) << (pos%8);
                }
            }
        } else {
            for row in raw.chunks_exact(SIG) { out.extend_from_slice(&row[off..off+w]); }
        }
        off += w;
    }
    if off != SIG { return Err("layout mismatch"); }
    if out.len() >= 1 + raw.len() { return Ok(raw_frame(raw)); }
    Ok(out)
}
fn take<'a>(input: &mut &'a [u8], n: usize) -> ResultT<&'a [u8]> {
    if n > input.len() { return Err("truncated frame"); }
    let (head, tail) = (*input).split_at(n);
    *input = tail;
    Ok(head)
}
fn unpack(mut input: &[u8], n: usize) -> ResultT<Vec<u8>> {
    if input.len() > 1 + n*SIG { return Err("oversized frame"); }
    match take(&mut input, 1)?[0] {
        0 if input.len() == n*SIG => return Ok(input.to_vec()),
        1 => (),
        _ => return Err("invalid mode or raw length"),
    }
    let mask = take(&mut input, MASK)?;
    if mask[MASK-1] & 0xc0 != 0 { return Err("reserved bitmap bits"); }
    let mut out = vec![0; n*SIG];
    for row in out.chunks_exact_mut(SIG) {
        row[..PREFIX].copy_from_slice(take(&mut input, PREFIX)?);
    }
    let mut off = PREFIX;
    for col in 0..70 {
        let w = width(col);
        if mask[col/8] & (1 << (col%8)) == 0 {
            for row in out.chunks_exact_mut(SIG) {
                row[off..off+w].copy_from_slice(take(&mut input, w)?);
            }
        } else {
            let field = take(&mut input, 2)?;
            let count = u16::from_le_bytes([field[0], field[1]]) as usize;
            if count == 0 || count > n { return Err("invalid dictionary count"); }
            let dict = take(&mut input, count*w)?;
            let b = bits(count);
            let used = n*b;
            let stream = take(&mut input, (used + 7)/8)?;
            if used%8 != 0 && stream[stream.len()-1] >> (used%8) != 0 {
                return Err("nonzero index padding");
            }
            for (i, row) in out.chunks_exact_mut(SIG).enumerate() {
                let mut id = 0;
                for j in 0..b {
                    let pos = i*b + j;
                    id |= (((stream[pos/8] >> (pos%8)) & 1) as usize) << j;
                }
                if id >= count { return Err("index exceeds dictionary"); }
                row[off..off+w].copy_from_slice(&dict[id*w..(id+1)*w]);
            }
        }
        off += w;
    }
    if off != SIG || !input.is_empty() { return Err("trailing data or layout mismatch"); }
    Ok(out)
}
fn main() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    if args.len() != 5 { return Err("expected mode, count, input, output".into()); }
    let n: usize = args[2].parse().map_err(|_| "invalid count")?;
    if !(1..=1024).contains(&n) { return Err("count outside panel".into()); }
    let limit = (1 + n*SIG) as u64;
    if fs::metadata(&args[3]).map_err(|e| e.to_string())?.len() > limit {
        return Err("input exceeds frame bound".into());
    }
    let input = fs::read(&args[3]).map_err(|e| e.to_string())?;
    let operation = match args[1].as_str() {
        "pack" => pack, "unpack" => unpack, _ => return Err("unknown mode".into()),
    };
    let mut times = Vec::new();
    let mut result = operation(&input, n)?;
    for _ in 0..5 {
        let start = Instant::now();
        let next = operation(black_box(&input), n)?;
        times.push(start.elapsed().as_nanos());
        if next != result { return Err("nondeterministic codec".into()); }
        result = next;
    }
    fs::write(&args[4], result).map_err(|e| e.to_string())?;
    times.sort_unstable();
    println!("{}", times[2]);
    Ok(())
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def message(i):
    return hashlib.sha256(b'Sitoshi/SLH-relay/fixture/v1' + i.to_bytes(4, 'big')).digest()


def make_pair(args):
    mechanism, shared_secret, i = args
    msg = message(i)
    with oqs.Signature(mechanism, secret_key=shared_secret) as shared:
        shared_sig = shared.sign(msg)
    with oqs.Signature(mechanism) as independent:
        public = independent.generate_keypair()
        independent_sig = independent.sign(msg)
    require(len(public) == 32 and len(shared_sig) == SIG and len(independent_sig) == SIG,
            'unexpected stock key or signature length')
    return shared_sig, public, independent_sig


def invoke(binary, mode, n, source, destination):
    result = subprocess.run([str(binary), mode, str(n), str(source), str(destination)],
                            capture_output=True, check=True, text=True)
    return int(result.stdout.strip())


def panel(folder, binary, verifier, ownership, keys, signatures, n):
    source, frame, restored = (folder / name for name in ('source', 'frame', 'restored'))
    raw = b''.join(signatures[:n])
    source.write_bytes(raw)
    pack_ns = invoke(binary, 'pack', n, source, frame)
    unpack_ns = invoke(binary, 'unpack', n, frame, restored)
    decoded = restored.read_bytes()
    wire = frame.read_bytes()
    require(decoded == raw and len(wire) <= len(raw) + 1, 'round trip or fallback bound')
    checks = [(message(i), decoded[i*SIG:(i+1)*SIG], keys[i]) for i in range(n)]
    samples = []
    for _ in range(3):
        start = time.thread_time_ns()
        accepted = sum(verifier.verify(msg, sig, key) for msg, sig, key in checks)
        samples.append(time.thread_time_ns() - start)
        require(accepted == n, 'stock verifier rejected a restored signature')
    require(not verifier.verify(checks[1][0], checks[0][1], checks[0][2]), 'message binding')
    if ownership == 'independent':
        require(not verifier.verify(checks[0][0], checks[0][1], checks[1][2]), 'key binding')
    for bad in (wire[:-1], wire + bytes(1), bytes([2]) + wire[1:]):
        frame.write_bytes(bad)
        trial = subprocess.run([str(binary), 'unpack', str(n), str(frame), str(restored)],
                               capture_output=True)
        require(trial.returncode != 0, 'malformed frame accepted')
    return dict(ownership=ownership, signatures=n, stock_signature_bytes=len(raw),
                frame_bytes=len(wire), saved_vs_stock_bytes=len(raw)-len(wire),
                mode=('raw', 'dictionary')[wire[0]], pack_median_ns=pack_ns,
                unpack_median_ns=unpack_ns, stock_verify_median_thread_ns=statistics.median(samples),
                frame_sha256=hashlib.sha256(wire).hexdigest())


def codec_controls(folder, binary):
    source, frame, output = (folder / name for name in ('source', 'frame', 'restored'))
    # Force every packed index width, including non-byte-aligned row boundaries.
    n = 1023
    counts = (1, 2, 3, 5, 9, 17, 33, 65, 129, 257, 513)
    data = bytearray(n * SIG)
    for col, count in enumerate(counts):
        offset = 2928 + (col // 10)*704 + (0 if col % 10 == 0 else 560 + 16*(col % 10-1))
        for i in range(n):
            start = i*SIG + offset
            data[start:start+2] = (i % count).to_bytes(2, 'little')
    source.write_bytes(data)
    invoke(binary, 'pack', n, source, frame)
    blob = frame.read_bytes()
    require(blob[0] == 1 and blob[1] == 255 and blob[2] & 7 == 7, 'index controls skipped')
    invoke(binary, 'unpack', n, frame, output)
    require(output.read_bytes() == data, 'packed index width control')
    source.write_bytes(bytes(SIG))
    invoke(binary, 'pack', 1, source, frame)
    require(frame.read_bytes() == bytes(1+SIG), 'single-row raw fixture')


def main():
    enabled = {name.upper().replace('-', '_'): name for name in oqs.get_enabled_sig_mechanisms()}
    mechanism = next((enabled[k] for k in ('SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S')
                      if k in enabled), None)
    require(mechanism is not None, 'pure stock SHA2-128s mechanism unavailable')
    affinity = sorted(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        rust, binary = folder / 'codec.rs', folder / 'codec'
        rust.write_text(RUST, encoding='utf-8')
        subprocess.run(['rustc', '--edition=2021', '-O', str(rust), '-o', str(binary)], check=True)
        codec_controls(folder, binary)
        with oqs.Signature(mechanism) as shared:
            shared_public = shared.generate_keypair()
            shared_secret = shared.export_secret_key()
        tasks = ((mechanism, shared_secret, i) for i in range(max(SIZES)))
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(12, len(affinity)),
                mp_context=multiprocessing.get_context('spawn')) as pool:
            fixtures = list(pool.map(make_pair, tasks, chunksize=8))
        shared_sigs, distinct_keys, distinct_sigs = zip(*fixtures)
        require(len(set(distinct_keys) | {shared_public}) == len(fixtures)+1, 'key fixture collision')
        os.sched_setaffinity(0, {affinity[0]})
        try:
            rows = []
            with oqs.Signature(mechanism) as verifier:
                for n in SIZES:
                    rows.append(panel(folder, binary, verifier, 'shared', [shared_public]*n, shared_sigs, n))
                    rows.append(panel(folder, binary, verifier, 'independent', distinct_keys, distinct_sigs, n))
        finally:
            os.sched_setaffinity(0, set(affinity))
    print(json.dumps(dict(status='PASS', mechanism=mechanism, arch=platform.machine(),
        rustc=subprocess.check_output(['rustc', '--version'], text=True).strip(), pinned_cpu=affinity[0],
        rows=rows, scope='Synthetic 32-byte messages. Exact ordered signature frames only. Keys, messages and input count are external. Codec timings are warm native wall times excluding file IO. Verification times include Python binding calls. Each batch is a prefix of the same fresh corpus. Consensus receives full stock signatures.')))


if __name__ == '__main__':
    main()
