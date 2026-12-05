"""Check exact eight-lane WOTS+ packing and time its SHA2-128s chain kernel.

Run from any directory. Pass --archive to compile-check and install the draft note.
The digests and chain starting values are synthetic. Each scheduled step computes
SHA-256(PK.seed || zero padding || ADRSc || chain value), truncated to 16 bytes.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
LANES = 8
IDLE = 35
U8 = ctypes.c_ubyte
PTR = ctypes.POINTER(U8)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def solver_check(name, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*constraints)
    actual = solver.check()
    if actual != expected:
        detail = solver.reason_unknown() if actual == z3.unknown else str(actual)
        raise RuntimeError(f'{name}: expected {expected}, got {detail}')
    return str(actual)


def formal_checks():
    # Concatenate chain lengths on a strip of width t ticks, one row per lane.
    # A chain starting at tick p that crosses a row boundary occupies [p,t)
    # and [0,p+l-t). Execute its early ticks first, assigning hash addresses
    # in chronological order. It cannot occupy two lanes at the same tick.
    t, p, length, tick, total, longest = z3.Ints('ticks start length tick total longest')
    s, high, middle, low, work = z3.Ints('checksum high middle low work')
    digits = [s >= 0, s <= 480, high >= 0, high <= 1, middle >= 0, middle < 16,
              low >= 0, low < 16, s == 256 * high + 16 * middle + low,
              work == s + 45 - high - middle - low]
    return {
        'split_chain_occupies_same_tick_twice': solver_check('overlap', z3.unsat,
            t > 0, p >= 0, p < t, length >= 0, length <= t, p + length > t,
            tick >= p, tick < t, tick >= 0, tick < p + length - t),
        'occupied_ninth_lane': solver_check('lane count', z3.unsat,
            t > 0, total <= 8 * t, p >= 0, p < total, p >= 8 * t),
        'one_fewer_tick_satisfies_both_resource_bounds': solver_check('optimality', z3.unsat,
            t > 0, total >= 0, longest >= 0, t >= longest, 8 * t >= total,
            z3.Or(t == longest, total > 8 * (t - 1)),
            t - 1 >= longest, 8 * (t - 1) >= total),
        'checksum_work_outside_bounds': solver_check('WOTS+ checksum bounds', z3.unsat,
            *digits, z3.Or(work < 45, work > 510)),
        'all_zero_digest_reaches_510_steps': solver_check('maximum reachable', z3.sat,
            *digits, s == 480, work == 510),
        'all_ff_digest_reaches_45_steps': solver_check('minimum reachable', z3.sat,
            *digits, s == 0, work == 45),
    }


def starts_for(digest):
    check(len(digest) == 16, 'digest length')
    digits = [int(ch, 16) for ch in digest.hex()]
    checksum = sum(15 - digit for digit in digits)
    return bytes(digits + [checksum >> 8, (checksum >> 4) & 15, checksum & 15])


def sorted_plan(lengths):
    order = sorted(range(IDLE), key=lengths.__getitem__, reverse=True)
    plan = bytearray()
    for i in range(0, IDLE, LANES):
        group = order[i:i + LANES]
        for step in range(lengths[group[0]]):
            row = [j if step < lengths[j] else IDLE for j in group]
            plan.extend(row + [IDLE] * (LANES - len(row)))
    return bytes(plan)


def packed_plan(lengths):
    ticks = max(max(lengths), (sum(lengths) + LANES - 1) // LANES)
    plan = bytearray([IDLE]) * (ticks * LANES)
    position = 0
    for chain, length in enumerate(lengths):
        for _ in range(length):
            lane, tick = divmod(position, ticks)
            plan[tick * LANES + lane] = chain
            position += 1
    return bytes(plan)


def validate(plan, lengths):
    check(len(plan) % LANES == 0, 'partial SIMD call')
    seen = [0] * IDLE
    for offset in range(0, len(plan), LANES):
        active = [i for i in plan[offset:offset + LANES] if i != IDLE]
        check(len(set(active)) == len(active), 'chain scheduled concurrently')
        for chain in active:
            seen[chain] += 1
    check(seen == lengths, 'lost or repeated chain step')


def oracle(seed, values, starts):
    prefix = seed + bytes(48)
    ends = bytearray()
    for chain, start in enumerate(starts):
        value = values[16 * chain:16 * (chain + 1)]
        for step in range(start, 15):
            address = bytes(14) + chain.to_bytes(4, 'big') + step.to_bytes(4, 'big')
            value = hashlib.sha256(prefix + address + value).digest()[:16]
        ends.extend(value)
    return bytes(ends)


NATIVE = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>

typedef uint32_t vec __attribute__((vector_size(32)));
static const uint32_t k[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
#define ROT(x,n) (((x) >> (n)) | ((x) << (32-(n))))
static uint32_t read32(const uint8_t *p) {
    return ((uint32_t)p[0]<<24) | ((uint32_t)p[1]<<16) | ((uint32_t)p[2]<<8) | p[3];
}
static void store32(uint8_t *p, uint32_t v) {
    p[0]=v>>24; p[1]=v>>16; p[2]=v>>8; p[3]=v;
}
static void tick8(const uint32_t mid[8], const uint8_t *ids, uint8_t next[36], uint8_t value[36][16]) {
    vec w[64] = {0};
    for (int lane=0; lane<8; ++lane) {
        unsigned id=ids[lane];
        uint8_t block[64]={0};
        block[17]=id;
        block[21]=id==35 ? 0 : next[id];
        memcpy(block+22,value[id],16);
        block[38]=0x80;
        store32(block+60,816);
        for (int i=0; i<16; ++i) w[i][lane]=read32(block+4*i);
    }
    for (int i=16; i<64; ++i) {
        vec x=w[i-15], y=w[i-2];
        w[i]=w[i-16]+(ROT(x,7)^ROT(x,18)^(x>>3))+w[i-7]+(ROT(y,17)^ROT(y,19)^(y>>10));
    }
    vec zero={0};
    vec a=zero+mid[0], b=zero+mid[1], c=zero+mid[2], d=zero+mid[3];
    vec e=zero+mid[4], f=zero+mid[5], g=zero+mid[6], h=zero+mid[7];
    for (int i=0; i<64; ++i) {
        vec t1=h+(ROT(e,6)^ROT(e,11)^ROT(e,25))+((e&f)^((~e)&g))+k[i]+w[i];
        vec t2=(ROT(a,2)^ROT(a,13)^ROT(a,22))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    vec out[4]={a+mid[0],b+mid[1],c+mid[2],d+mid[3]};
    for (int lane=0; lane<8; ++lane) {
        unsigned id=ids[lane];
        if (id==35) continue;
        for (int j=0; j<4; ++j) store32(value[id]+4*j,out[j][lane]);
        ++next[id];
    }
}
void run_plan(const uint8_t *seed,const uint8_t *input,const uint8_t *starts,
              const uint8_t *schedule,int ticks,uint8_t *output) {
    uint8_t prefix[64]={0}, value[36][16]={{0}}, next[36]={0};
    SHA256_CTX ctx;
    memcpy(prefix,seed,16);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx,prefix,sizeof(prefix));
    uint32_t mid[8];
    for (int i=0; i<8; ++i) mid[i]=ctx.h[i];
    memcpy(value,input,35*16);
    memcpy(next,starts,35);
    for (int i=0; i<ticks; ++i) tick8(mid,schedule+8*i,next,value);
    memcpy(output,value,35*16);
}
'''


def buffer(data):
    return (U8 * len(data)).from_buffer_copy(data)


def fixture(index, digest):
    label = b'Sitoshi/SLH-chain-packing/v1/' + index.to_bytes(4, 'big')
    seed = hashlib.sha256(label).digest()[:16]
    values = hashlib.shake_256(label + b'/starts').digest(IDLE * 16)
    starts = starts_for(digest)
    lengths = [15 - i for i in starts]
    return (buffer(seed), buffer(values), buffer(starts), lengths, oracle(seed, values, starts))


def run_case(kernel, item, plan):
    seed, values, starts, _, _ = item
    out = (U8 * (IDLE * 16))()
    kernel(seed, values, starts, buffer(plan), len(plan) // LANES, out)
    return bytes(out)


def measure(tmp):
    check('avx2' in Path('/proc/cpuinfo').read_text().split(), 'AVX2 required')
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    cc = shutil.which('gcc') or shutil.which('cc')
    check(cc, 'C compiler required')
    src, libpath = tmp / 'chains.c', tmp / 'chains.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c99', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([cc, *flags, str(src), '-o', str(libpath), '-lcrypto'], check=True)
    lib = ctypes.CDLL(str(libpath))
    kernel = lib.run_plan
    kernel.argtypes = [PTR, PTR, PTR, PTR, ctypes.c_int, PTR]
    kernel.restype = None
    cases = [fixture(0, bytes(16)), fixture(1, bytes([255]) * 16)]
    for j in range(64):
        digest = hashlib.sha256(b'Sitoshi/SLH-digest/v1/' + bytes([j])).digest()[:16]
        cases.append(fixture(j + 2, digest))
    calls = []
    output_hash = hashlib.sha256()
    for case in cases:
        lengths = case[3]
        plans = [sorted_plan(lengths), packed_plan(lengths)]
        for plan in plans:
            validate(plan, lengths)
            check(run_case(kernel, case, plan) == case[4], 'SHA-256 endpoint mismatch')
        fixed, packed = [len(plan) // LANES for plan in plans]
        check(packed == max(max(lengths), (sum(lengths) + 7) // 8) and packed <= fixed, 'packing bound')
        calls.append([fixed, packed])
        output_hash.update(case[4])
    check(calls[:2] == [[75, 64], [15, 15]], 'boundary fixture mismatch')
    # Keep the two deliberately extreme digests outside the timing population.
    timed = cases[2:]
    builders = [sorted_plan, packed_plan]
    samples = []
    for repeat in range(12):
        pair = [0, 0]
        for mode in (repeat % 2, 1 - repeat % 2):
            start = time.thread_time_ns()
            for case in timed:
                run_case(kernel, case, builders[mode](case[3]))
            pair[mode] = time.thread_time_ns() - start
        samples.append(pair)
    return {'boundary_calls_sorted_packed': calls[:2],
            'fixture_calls_sorted_packed': calls[2:],
            'total_calls_sorted_packed': [sum(row[i] for row in calls[2:]) for i in range(2)],
            'cpu_ns_sorted_packed': samples,
            'median_paired_sorted_over_packed': statistics.median(a / b for a, b in samples),
            'endpoint_sha256': output_hash.hexdigest(), 'fixtures': len(cases),
            'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
            'flags': flags, 'affinity': sorted(os.sched_getaffinity(0))}


def archive(result):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v0.7 digest')
    old = path.read_bytes()
    begin = '// BEGIN release_slh_chain_packing_z3 v1'
    end = '// END release_slh_chain_packing_z3 v1'
    check(old.count(begin.encode()) == old.count(end.encode()) <= 1, 'archive marker mismatch')
    if begin.encode() in old:
        return 'previously recorded'
    sorted_calls, packed_calls = result['total_calls_sorted_packed']
    ratio = result['median_paired_sorted_over_packed']
    section = f'''\n\n{begin}
== Eight-lane scheduling for SLH-DSA verification

Turn 1045 reconstructed 16 public roots and measured 7,790 eight-lane SHA-256 calls in chain order and 4,475 after sorting. Its median paired timing ratio for the chain kernel was 1.695.

A verifier can move an unfinished WOTS+ chain to another lane between calls. With eight lanes, the minimum number of calls for one layer is the larger of the longest remaining chain and the total remaining steps divided by eight, rounded up. To attain the bound, lay the steps across lane rows of that width and process columns in time order. A chain split across two rows occupies disjoint ticks. Assign its successive hash addresses in tick order. The bound assumes that moving state is permitted and counts each eight-lane compression as one call.

On 64 synthetic layer digests, sorting used {sorted_calls} calls and the schedule that moves chains used {packed_calls}. The median paired ratio of sorted CPU time to packed CPU time was {ratio:.4f} on one RunPod core. Timing includes Python scheduling, the native call boundary, state movement and hashing. Both schedules reproduced all 35 independent SHA-256 endpoints on each of 66 fixtures. The all-zero digest required 75 sorted calls and 64 packed calls. The all-ones digest required 15 with either schedule. These measurements cover one chain layer. Full-signature latency and block validation cost remain open. The adopted signature framing stays at 7,856 bytes.
{end}
'''
    candidate = old + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
        temp_path = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_path), str(pdf)], check=True)
            check(pdf.read_bytes().startswith(b'%PDF-'), 'draft PDF missing')
        check(path.read_bytes() == old, 'archival draft changed during compile')
        shutil.copymode(path, temp_path)
        os.replace(temp_path, path)
    finally:
        temp_path.unlink(missing_ok=True)
    return 'recorded and compile-checked'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    checks = formal_checks()
    with tempfile.TemporaryDirectory() as directory:
        result = measure(Path(directory))
    result['z3'] = checks
    result['z3_version'] = z3.get_version_string()
    if args.archive:
        result['archival_draft'] = archive(result)
        result['public_v07_sha256'] = PUBLIC_SHA
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
