"""Check and time eight-lane WOTS+ scheduling on stock SLH-DSA-SHA2-128s payments.

Run with Python 3, python-oqs, Z3, an AVX2 CPU, GCC and OpenSSL headers.
Default runs are read-only. --record adds the first passing panel to the draft.
"""
import argparse
import ctypes
import hashlib
import json
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = pathlib.Path(__file__).resolve().parents[2]
PUBLIC = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replays():
    records = {}
    for name, (source, stdout) in REPLAYS.items():
        path = ROOT / 'implementation/formal' / name
        require(digest(path.read_bytes()) == source, 'source pin changed: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=120)
        require(digest(run.stdout) == stdout, 'stdout pin changed: ' + name)
        records[name] = {'source_sha256': source, 'stdout_sha256': stdout}
    return records


def schedule_proof():
    # Give each chain a consecutive interval of positions. Position p goes in
    # round p % rounds and lane p // rounds. Visit rounds in increasing order
    # and apply the next hash step to each chain when it appears.
    total, longest, earlier, later, pos = z3.Ints('total longest earlier later pos')
    rounds = z3.If(longest >= (total + 7) / 8, longest, (total + 7) / 8)
    base = [total >= 0, total <= 525, longest >= 0, longest <= 15, longest <= total, total <= 35 * longest]
    failures = {
        'one_fewer_round_has_capacity_and_depth': [rounds > 0, total <= 8 * (rounds - 1), longest <= rounds - 1],
        'ninth_lane_needed': [pos >= 0, pos < total, pos >= 8 * rounds],
        'same_chain_offsets_a_full_round_apart': [earlier >= 0, earlier < later, later < longest, later - earlier >= rounds],
    }
    for name, query in failures.items():
        solver = z3.Solver()
        solver.add(*(base + query))
        require(solver.check() == z3.unsat, name)
    return {name: 'unsat' for name in failures}


C_SOURCE = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>

typedef uint32_t Vec __attribute__((vector_size(32)));
static Vec splat(uint32_t x) { return (Vec){x,x,x,x,x,x,x,x}; }
#define ROT(x,n) (((x) >> (n)) | ((x) << (32-(n))))
static const uint32_t K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static uint32_t load32(const unsigned char *p) {
    return (uint32_t)p[0]<<24 | (uint32_t)p[1]<<16 | (uint32_t)p[2]<<8 | p[3];
}
static void compress8(const SHA256_CTX *mid, unsigned char block[8][64], unsigned char result[8][16]) {
    Vec w[64], h[8];
    for (int i=0;i<16;i++) for (int lane=0;lane<8;lane++) w[i][lane]=load32(block[lane]+4*i);
    for (int i=16;i<64;i++) {
        Vec x=w[i-15], y=w[i-2];
        w[i]=w[i-16]+(ROT(x,7)^ROT(x,18)^(x>>3))+w[i-7]+(ROT(y,17)^ROT(y,19)^(y>>10));
    }
    for (int i=0;i<8;i++) h[i]=splat(mid->h[i]);
    Vec a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], last=h[7];
    for (int i=0;i<64;i++) {
        Vec t1=last+(ROT(e,6)^ROT(e,11)^ROT(e,25))+((e&f)^(~e&g))+splat(K[i])+w[i];
        Vec t2=(ROT(a,2)^ROT(a,13)^ROT(a,22))+((a&b)^(a&c)^(b&c));
        last=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    Vec top[4]={a+h[0],b+h[1],c+h[2],d+h[3]};
    for (int lane=0;lane<8;lane++) for (int i=0;i<4;i++) {
        uint32_t v=top[i][lane]; unsigned char *p=result[lane]+4*i;
        p[0]=v>>24; p[1]=v>>16; p[2]=v>>8; p[3]=v;
    }
}
int wots(const unsigned char *seed, const unsigned char *address, const unsigned char *start,
         const unsigned char *sig, unsigned char *out, int packed) {
    int slots[75][8], next[35], rounds=0, total=0, longest=0;
    for (int r=0;r<75;r++) for (int lane=0;lane<8;lane++) slots[r][lane]=-1;
    for (int i=0;i<35;i++) {
        next[i]=start[i]; if (next[i]>15) return -1;
        int len=15-next[i]; total+=len; if (len>longest) longest=len;
    }
    if (packed) {
        rounds=(total+7)/8; if (longest>rounds) rounds=longest;
        int p=0;
        for (int i=0;i<35;i++) for (int step=next[i];step<15;step++,p++) slots[p%rounds][p/rounds]=i;
    } else {
        for (int base=0;base<35;base+=8) {
            int depth=0;
            for (int lane=0;lane<8 && base+lane<35;lane++) {
                int len=15-next[base+lane]; if (len>depth) depth=len;
                for (int j=0;j<len;j++) slots[rounds+j][lane]=base+lane;
            }
            rounds+=depth;
        }
    }
    memcpy(out,sig,560);
    unsigned char prefix[64]={0}, block[8][64]={{0}}, result[8][16];
    SHA256_CTX mid; memcpy(prefix,seed,16); if (!SHA256_Init(&mid)) return -2;
    SHA256_Transform(&mid,prefix);
    for (int lane=0;lane<8;lane++) {
        memcpy(block[lane],address,22); block[lane][38]=0x80;
        block[lane][62]=3; block[lane][63]=0x30; /* 102 bytes, including prefix */
    }
    for (int r=0;r<rounds;r++) {
        for (int lane=0;lane<8;lane++) {
            int i=slots[r][lane]; if (i<0) continue;
            block[lane][17]=(unsigned char)i; block[lane][21]=(unsigned char)next[i]++;
            memcpy(block[lane]+22,out+16*i,16);
        }
        compress8(&mid,block,result);
        for (int lane=0;lane<8;lane++) {
            int i=slots[r][lane]; if (i>=0) memcpy(out+16*i,result[lane],16);
        }
    }
    for (int i=0;i<35;i++) if (next[i]!=15) return -3;
    return rounds;
}
'''


def addr(layer, tree, kind, keypair=0, height=0, index=0):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + b''.join(v.to_bytes(4, 'big') for v in (keypair, height, index))


def inspect_payment(pk, msg, sig, kernel):
    require(len(pk) == 32 and len(sig) == 7856, 'stock object size')
    seed, root = pk[:16], pk[16:]
    prefix = seed + bytes(48)
    def hashed(address, body):
        return hashlib.sha256(prefix + address + body).digest()[:16]
    inner = hashlib.sha256(sig[:16] + pk + b'\0\0' + msg).digest()
    expanded = hashlib.sha256(sig[:16] + seed + inner + bytes(4)).digest()[:30]
    md = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') % (1 << 54)
    leaf = int.from_bytes(expanded[28:], 'big') % 512
    offset = 16
    def take(n):
        nonlocal offset
        data = sig[offset:offset+n]
        require(len(data) == n, 'signature exhausted')
        offset += n
        return data
    def climb(node, index, depth, address_for):
        for height in range(1, depth + 1):
            sibling = take(16)
            pair = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = hashed(address_for(height, index), pair)
        return node
    forest = []
    for i in range(14):
        index = (i << 12) | ((md >> (12 * (13-i))) & 4095)
        node = hashed(addr(0, tree, 3, leaf, 0, index), take(16))
        forest.append(climb(node, index, 12, lambda h, j: addr(0, tree, 3, leaf, h, j)))
    node = hashed(addr(0, tree, 4, leaf), b''.join(forest))
    jobs, measurements = [], []
    for layer in range(7):
        digits = [digit for byte in node for digit in (byte >> 4, byte & 15)]
        checksum = sum(15 - digit for digit in digits)
        digits.extend((checksum >> 8, (checksum >> 4) & 15, checksum & 15))
        starts, chains = bytes(digits), take(560)
        base = addr(layer, tree, 0, leaf)
        endpoints = bytearray()
        for i, first in enumerate(digits):
            value = chains[16*i:16*i+16]
            for step in range(first, 15):
                value = hashed(addr(layer, tree, 0, leaf, i, step), value)
            endpoints.extend(value)
        out = ctypes.create_string_buffer(560)
        args = (seed, base, starts, chains, out)
        lengths = [15 - d for d in digits]
        fixed = sum(max(lengths[i:i+8]) for i in range(0, 35, 8))
        packed = max(max(lengths), (sum(lengths) + 7) // 8)
        for mode, expected in enumerate((fixed, packed)):
            require(kernel(*args, mode) == expected, 'native schedule length')
            require(out.raw == endpoints, 'native endpoint differs from hashlib')
        jobs.append(args)
        measurements.append({'links': sum(lengths), 'fixed_rounds': fixed, 'packed_rounds': packed})
        node = hashed(addr(layer, tree, 1, leaf), bytes(endpoints))
        node = climb(node, leaf, 9, lambda h, j: addr(layer, tree, 2, 0, h, j))
        leaf, tree = tree % 512, tree >> 9
    require(offset == len(sig) and node == root, 'full stock public root or framing')
    return jobs, measurements


def benchmark(kernel, jobs, totals):
    repeats = 6
    def timed(mode):
        seen = 0
        begin = time.thread_time_ns()
        for _ in range(repeats):
            for args in jobs:
                seen += kernel(*args, mode)
        elapsed = time.thread_time_ns() - begin
        require(seen == totals[mode] * repeats, 'timed native return code')
        return elapsed
    timed(0)
    timed(1)
    rows = []
    for trial in range(10):
        row = {}
        for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
            row[('fixed_ns', 'packed_ns')[mode]] = timed(mode)
        rows.append(row)
    return rows, repeats


def record(panel):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-slh128s-eight-lane-schedule-v1'
    original = draft.read_bytes()
    if marker.encode() in original:
        return 'first passing panel already recorded'
    fixed, packed = panel['total_rounds']
    ratio = panel['median_paired_time_ratio']
    section = f'\n\n{marker}\n== Eight-lane WOTS+ verification on stock SLH-DSA payments\n\nFour independently keyed payments supplied 28 WOTS+ layers. In each layer an eight-lane verifier can finish in the greater of the longest remaining chain and the total remaining links divided by eight, rounded up. A chain advances at most once per round. The scheduler fills this bound by assigning each chain consecutive slots and visiting slots in round order. Both schedules matched every scalar chain endpoint and all four public roots.\n\nThe fixed groups used {fixed} vector rounds in total. The packed schedule used {packed}. Across ten paired trials the median packed-to-fixed CPU time ratio was {ratio:.4f} on one AVX2 server core. The timed region includes scheduling, lane movement and endpoint writes for the WOTS+ chains. FORS, Merkle paths and the rest of payment validation were outside the timer. This panel measures two implementations of stock signature verification. Block calibration and consumer-device qualification require their own measurements.\n'
    candidate = original + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
        staged = pathlib.Path(tmp.name)
        tmp.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pathlib.Path(directory) / 'check.pdf')], cwd=ROOT, check=True, timeout=180)
        require(draft.read_bytes() == original, 'draft changed during compilation')
        shutil.copymode(draft, staged)
        os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return {'action': 'recorded first passing panel', 'draft_sha256': digest(candidate)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf').read_bytes()) == PUBLIC, 'public PDF hash')
    proofs, pinned = schedule_proof(), replays()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    info = pathlib.Path('/proc/cpuinfo').read_text()
    require('avx2' in info.split(), 'AVX2 required for this host panel')
    scheme = 'SLH_DSA_PURE_SHA2_128S'
    with tempfile.TemporaryDirectory() as directory:
        src, lib = (pathlib.Path(directory) / name for name in ('schedule.c', 'schedule.so'))
        src.write_text(C_SOURCE)
        subprocess.run(['gcc', '-std=c11', '-O3', '-mavx2', '-fPIC', '-shared', str(src), '-o', str(lib), '-lcrypto'], check=True)
        kernel = ctypes.CDLL(str(lib)).wots
        kernel.argtypes = [ctypes.c_void_p] * 5 + [ctypes.c_int]
        kernel.restype = ctypes.c_int
        jobs, payments = [], []
        for i in range(4):
            msg = hashlib.sha256(b'Sitoshi SLH scheduling payment digest v1' + bytes([i])).digest()
            with oqs.Signature(scheme) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, pk), 'stock verification')
            layers, counts = inspect_payment(pk, msg, sig, kernel)
            jobs.extend(layers)
            payments.append({'fixture_sha256': digest(pk + msg + sig), 'layers': counts})
        totals = [sum(layer[key] for payment in payments for layer in payment['layers']) for key in ('fixed_rounds', 'packed_rounds')]
        rows, repeats = benchmark(kernel, jobs, totals)
    panel = {'status': 'PASS', 'vote': 'WORKING', 'public_v09_sha256': PUBLIC, 'proofs': proofs, 'repository_replays': pinned, 'scheme': scheme, 'payments': payments, 'total_rounds': totals, 'pinned_cpu': core, 'cpu_model': next((line.split(':', 1)[1].strip() for line in info.splitlines() if line.startswith('model name')), None), 'gcc': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(), 'z3_version': z3.get_version_string(), 'native_source_sha256': digest(C_SOURCE.encode()), 'payments_per_timed_batch': repeats * len(payments), 'paired_thread_cpu_ns': rows, 'median_paired_time_ratio': statistics.median(row['packed_ns'] / row['fixed_ns'] for row in rows), 'scope': 'WOTS+ chain scheduling and hashing, including ctypes calls and endpoint writes. Same AVX2 kernel for both schedules. Fresh keys per run. No full-receiver or device timing claim.'}
    if args.record:
        panel['archival_edit'] = record(panel)
    print(json.dumps(panel, sort_keys=True))


if __name__ == '__main__':
    main()
