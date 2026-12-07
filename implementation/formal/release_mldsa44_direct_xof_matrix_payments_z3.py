"""Verify direct SHAKE128 matrix consumption on public ML-DSA-44 fixtures.

Run from any directory. --save-fixtures FILE saves public inputs for an exact
corpus replay with --fixtures FILE. Only --update-draft edits the working spec.
Timing covers SHAKE expansion and the matrix product, including output clearing.
"""
import argparse
import ctypes as C
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
Q = 8380417
N = 256
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BEGIN = '// BEGIN release_mldsa44_direct_xof_matrix_payments'
END = '// END release_mldsa44_direct_xof_matrix_payments'


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


NATIVE = r'''
#include <stdint.h>
#include <string.h>
#define Q 8380417u
#define N 256u

typedef struct { uint64_t lane[25]; unsigned pos; } Xof;
static const unsigned rotations[25] = {
    0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14
};
static const uint64_t rc[24] = {
    0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
    0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
    0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
    0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
    0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
    0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
};
static uint64_t rol(uint64_t x, unsigned n) {
    return n ? (x << n) | (x >> (64-n)) : x;
}
static void permute(uint64_t a[25]) {
    uint64_t parity[5], b[25];
    for (unsigned r=0; r<24; ++r) {
        for (unsigned x=0; x<5; ++x)
            parity[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned y=0; y<5; ++y) for (unsigned x=0; x<5; ++x) {
            unsigned i=x+5*y;
            uint64_t d=parity[(x+4)%5]^rol(parity[(x+1)%5],1);
            b[y+5*((2*x+3*y)%5)]=rol(a[i]^d,rotations[i]);
        }
        for (unsigned y=0; y<5; ++y) for (unsigned x=0; x<5; ++x)
            a[x+5*y]=b[x+5*y]^((~b[(x+1)%5+5*y]) & b[(x+2)%5+5*y]);
        a[0]^=rc[r];
    }
}
static void start(Xof *s, const uint8_t *rho, unsigned row, unsigned col) {
    memset(s,0,sizeof(*s));
    for (unsigned i=0; i<32; ++i) s->lane[i/8]|=(uint64_t)rho[i]<<(8*(i%8));
    s->lane[4]=col | (row<<8) | (0x1fu<<16);
    s->lane[20]=UINT64_C(1)<<63;
    s->pos=168;
}
static unsigned octet(const Xof *s, unsigned i) {
    return (unsigned)((s->lane[i/8]>>(8*(i%8))) & 255);
}
static uint32_t coefficient(Xof *s) {
    for (;;) {
        if (s->pos==168) { permute(s->lane); s->pos=0; }
        unsigned p=s->pos;
        s->pos+=3;
        uint32_t v=octet(s,p) | (octet(s,p+1)<<8) | ((octet(s,p+2)&127)<<16);
        if (v<Q) return v;
    }
}
static inline void consume(uint32_t a, unsigned i, unsigned row, unsigned col,
                           unsigned count, const uint32_t *z, uint32_t *out) {
    for (unsigned k=0; k<count; ++k) {
        unsigned dst=(k*4+row)*N+i;
        unsigned src=(k*4+col)*N+i;
        out[dst]=(out[dst]+(uint64_t)a*z[src])%Q;
    }
}
static void buffered_poly(Xof *s, unsigned row, unsigned col, unsigned count,
                          const uint32_t *z, uint32_t *out) {
    uint32_t matrix[N];
    for (unsigned i=0; i<N; ++i) matrix[i]=coefficient(s);
    for (unsigned i=0; i<N; ++i) consume(matrix[i],i,row,col,count,z,out);
}
void product(const uint8_t *rho, unsigned count, const uint32_t *z,
             uint32_t *out, unsigned direct) {
    memset(out,0,count*4*N*sizeof(*out));
    for (unsigned row=0; row<4; ++row) for (unsigned col=0; col<4; ++col) {
        Xof s;
        start(&s,rho,row,col);
        if (direct) {
            for (unsigned i=0; i<N; ++i) consume(coefficient(&s),i,row,col,count,z,out);
        } else {
            buffered_poly(&s,row,col,count,z,out);
        }
    }
}
'''


def formal():
    results = []

    def exclude(name, *constraints):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*constraints)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results.append(name)

    p, k, r, i, h, s, j = z3.Ints('p k r i h s j')
    exclude('three-byte draw stays inside the SHAKE128 rate', p >= 0, p < 168,
            p % 3 == 0, p + 2 >= 168)
    exclude('rate cursor lands on refill or another triple', p >= 0, p < 168,
            p % 3 == 0, z3.Or(p + 3 > 168, (p + 3) % 3 != 0))
    def slot(k, r, i):
        return (4*k+r)*256+i
    bounds = [k >= 0, k < 32, h >= 0, h < 32, r >= 0, r < 4, s >= 0,
              s < 4, i >= 0, i < 256, j >= 0, j < 256]
    exclude('distinct output coordinates never alias', *bounds,
            z3.Or(k != h, r != s, i != j), slot(k,r,i) == slot(h,s,j))
    exclude('matrix row and column have distinct SHAKE domains',
            r >= 0, r < 4, s >= 0, s < 4, i >= 0, i < 4, j >= 0, j < 4,
            z3.Or(r != s, i != j), 256*r+i == 256*s+j)
    a, z, acc = z3.Ints('a z acc')
    exclude('unsigned multiply-add fits uint64', a >= 0, a < Q, z >= 0,
            z < Q, acc >= 0, acc < Q, acc + a*z >= 2**64)
    # Swapping writes for different payments leaves the accumulator identical.
    state = z3.Array('state', z3.IntSort(), z3.IntSort())
    u, v = slot(k,r,i), slot(h,r,i)
    def add(arr, index, delta):
        return z3.Store(arr, index, (z3.Select(arr,index)+delta) % Q)
    exclude('independent payment updates commute', *bounds, k != h,
            add(add(state,u,a),v,z) != add(add(state,v,z),u,a))
    return results


SHA = hashlib.shake_256
ROOTS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INVROOTS = [pow(x, -1, Q) for x in ROOTS]


def transform(values, inverse=False):
    w = list(values)
    for width in ([1,2,4,8,16,32,64,128] if inverse else [128,64,32,16,8,4,2,1]):
        for group, start in enumerate(range(0, N, 2*width)):
            index = 128//width + group
            root = (INVROOTS if inverse else ROOTS)[index]
            for i in range(start, start+width):
                a, b = w[i], w[i+width]
                if inverse:
                    w[i], w[i+width] = (a+b) % Q, ((a-b)*root) % Q
                else:
                    w[i], w[i+width] = (a+root*b) % Q, (a-root*b) % Q
    if inverse:
        scale = pow(256, -1, Q)
        w = [x*scale % Q for x in w]
    return w


def unpack(buf, width):
    word = int.from_bytes(buf, 'little')
    return [(word >> (width*i)) & ((1 << width)-1) for i in range(N)]


def matrix_poly(rho, row, col):
    xof = hashlib.shake_128(rho + bytes([col, row]))
    size = 840
    while True:
        raw = xof.digest(size)
        values = [int.from_bytes(raw[i:i+3], 'little') & 0x7fffff for i in range(0,size,3)]
        accepted = [v for v in values if v < Q]
        if len(accepted) >= N:
            return accepted[:N]
        size += 168


def challenge_poly(seed):
    size = 136
    while True:
        buf = SHA(seed).digest(size)
        signs = int.from_bytes(buf[:8], 'little')
        pos, c = 8, [0]*N
        for i in range(N-39, N):
            while pos < size and buf[pos] > i:
                pos += 1
            if pos == size:
                break
            j = buf[pos]
            pos += 1
            c[i] = c[j]
            c[j] = 1-2*(signs & 1)
            signs >>= 1
        else:
            return transform(c)
        size *= 2


def recovered_challenge(pk, msg, sig, az, t1):
    c = challenge_poly(sig[:32])
    hints = sig[-84:]
    previous, packed = 0, bytearray()
    gamma = (Q-1)//88
    for row in range(4):
        end = hints[80+row]
        require(previous <= end <= 80, 'invalid hint count')
        positions = hints[previous:end]
        require(list(positions) == sorted(set(positions)), 'unordered hints')
        mask = set(positions)
        previous = end
        w = transform([(az[row*N+i]-c[i]*t1[row][i]) % Q for i in range(N)], True)
        word = 0
        for i, value in enumerate(w):
            high = ((value+gamma-1)//(2*gamma)) % 44
            low = value-high*2*gamma
            if low > Q//2:
                low -= Q
            if i in mask:
                high = (high + (1 if low > 0 else -1)) % 44
            word |= high << (6*i)
        packed.extend(word.to_bytes(192, 'little'))
    require(not any(hints[previous:80]), 'nonzero hint padding')
    mu = SHA(SHA(pk).digest(64) + b'\x00\x00' + msg).digest(64)
    return SHA(mu+packed).digest(32)


def fresh():
    corpus = []
    for key in range(4):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            payments = []
            for number in range(32):
                msg = hashlib.sha256(f'Sitoshi public matrix test/{key}/{number}'.encode()).digest()
                payments.append([msg.hex(), signer.sign(msg).hex()])
            corpus.append({'pk': pk.hex(), 'payments': payments})
    return corpus


def run_native(fn, corpus):
    raw = {n: {'buffered': [], 'direct': []} for n in (1,4,16,32)}
    checked = 0
    require(len(corpus) == 4 and len({x['pk'] for x in corpus}) == 4, 'key coverage')
    for group in corpus:
        pk = bytes.fromhex(group['pk'])
        require(len(pk) == 1312 and len(group['payments']) == 32, 'fixture dimensions')
        rho = (C.c_uint8*32).from_buffer_copy(pk[:32])
        matrix = [[matrix_poly(pk[:32],r,c) for c in range(4)] for r in range(4)]
        t1 = [transform([x << 13 for x in unpack(pk[32+320*r:352+320*r],10)]) for r in range(4)]
        inputs, expected, payments = [], [], []
        with oqs.Signature('ML-DSA-44') as verifier:
            for msg_hex, sig_hex in group['payments']:
                msg, sig = bytes.fromhex(msg_hex), bytes.fromhex(sig_hex)
                require(len(sig) == 2420 and verifier.verify(msg,sig,pk), 'stock verification')
                require(not verifier.verify(msg+b'!',sig,pk), 'stock changed message')
                zhat = [transform([(1 << 17)-x for x in unpack(sig[32+576*c:608+576*c],18)]) for c in range(4)]
                inputs.extend(x for poly in zhat for x in poly)
                expected.extend(sum(matrix[r][c][i]*zhat[c][i] for c in range(4)) % Q
                                for r in range(4) for i in range(N))
                payments.append((msg,sig))
        input_words = (C.c_uint32*len(inputs))(*inputs)
        output = (C.c_uint32*len(expected))()
        for count, samples in raw.items():
            for mode in (0,1):
                fn(rho,count,input_words,output,mode)
                actual = output[:count*4*N]
                require(actual == expected[:len(actual)], f'matrix product mode {mode}, count {count}')
                if mode == 1 and count == 32:
                    for k,(msg,sig) in enumerate(payments):
                        product = actual[1024*k:1024*(k+1)]
                        require(recovered_challenge(pk,msg,sig,product,t1) == sig[:32], 'challenge mismatch')
                        checked += 1
            for turn in range(12):
                for mode in ((0,1) if turn % 2 == 0 else (1,0)):
                    start = time.thread_time_ns()
                    fn(rho,count,input_words,output,mode)
                    elapsed = time.thread_time_ns()-start
                    samples['direct' if mode else 'buffered'].append(elapsed)
        require(len(set(m for m,_ in payments)) == 32, 'distinct messages')
    require(checked == 128, 'challenge coverage')
    table = {}
    for n, samples in raw.items():
        b, d = samples['buffered'], samples['direct']
        require(len(b) == len(d) == 48 and min(b+d) > 0, 'paired samples')
        deltas = [y-x for x,y in zip(b,d)]
        table[n] = dict(buffered_ns=statistics.median(b), direct_ns=statistics.median(d),
                        paired_direct_minus_buffered_ns=statistics.median(deltas),
                        direct_faster_pairs=sum(v < 0 for v in deltas), pairs=len(deltas))
    return table, raw


def public_archive():
    folder = ROOT/'specs/releases'
    sums = {}
    for line in (folder/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        require(name and digest, 'unrecognized manifest line')
        filename = name.group()
        require(filename not in sums, 'duplicate manifest entry')
        value = hashlib.sha256((folder/filename).read_bytes()).hexdigest()
        require(value == digest.group().lower(), filename)
        sums[filename] = value
    require(set(sums) == {p.name for p in folder.glob('Sitoshi-PQ-BTC-v*.pdf')}, 'manifest coverage')
    require(sums.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'v1.3 digest')
    return sums


def original_replay():
    script = ROOT/'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
    run = subprocess.run([sys.executable,str(script)],cwd=ROOT,text=True,capture_output=True,timeout=300)
    require(run.returncode == 0, (run.stdout+run.stderr)[-3000:])
    line = next((v for v in reversed(run.stdout.splitlines()) if v.startswith('PASS: SIT-BIP-0002 R7.2')), '')
    require(all(x in line for x in ('R72_SELF_DELIMITING_EF_RECORD','worst=2393','saved=288 B/96','20/20')), 'R7.2 receipt: '+line)
    return line


def update_draft(table, fingerprint, cpu, archive_count):
    rows = ['#table(columns: 4, [Payments], [Buffered, µs], [Direct, µs], [Paired difference, µs],']
    for n, rec in table.items():
        rows.append(f"[{n}], [{rec['buffered_ns']/1000:.2f}], [{rec['direct_ns']/1000:.2f}], [{rec['paired_direct_minus_buffered_ns']/1000:+.2f}],")
    rows.append(')')
    section = '\n'.join([BEGIN,'== Consuming ML-DSA-44 matrix coefficients directly','',
        'Each of the 16 matrix polynomials has its own SHAKE128 stream. The buffered verifier writes 256 coefficients to a 1,024-byte array. The direct verifier applies each accepted coefficient to every payment before drawing the next one. Both retain the permutation state, transformed payment inputs and output accumulators. The measured storage saving covers the explicit coefficient array. Peak process or device memory was outside this experiment.','',
        'Four public keys supplied 32 signed messages each. Both native products matched an independent SHAKE128 and integer oracle. The direct products reproduced all 128 signed challenges. Stock liboqs accepted every payment and rejected every changed message. Z3 checked rate boundaries, coordinate separation, accumulator width and update ordering.','',
        f'The table reports thread CPU time on RunPod core {cpu} for SHAKE expansion and multiplication. Each row contains 48 pairs across four keys. A positive difference means the direct schedule took longer. Corpus SHA-256: `{fingerprint}`.','',*rows,'',
        'The R7.2 replay passed 20 of 20 checks. Its maximum relay record was 2,393 bytes and self-framing saved 288 bytes across 96 records. Turn 2463 measured a 2,387-byte alternative at 15,925.91 ns for its slowest tested median decode, or 97.00% of stock verification time. R7.2 retains its place under the 5% decode budget on the tested x86 build.','',
        'RT-Z5.2 passed 18 of 18 checks at Turn 2465. The SIT-BIP-0002 veto remains open. Closure requires physical arm64, Apple M and riscv64 receipts with measured within-class spread, adoption of P3 or an equivalent rule, and peer records containing exact ratios and the matching draw.','',
        f'The release check matched all {archive_count} public PDFs against the SHA-256 manifest.',END])
    lockfd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(lockfd, fcntl.LOCK_EX)
        old = DRAFT.read_bytes()
        source = old.decode('utf-8')
        require(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1, 'draft markers')
        if BEGIN in source:
            start, stop = source.index(BEGIN), source.index(END)+len(END)
            require(start < stop-len(END), 'draft marker order')
            new = source[:start]+section+source[stop:]
        else:
            new = source+'\n\n'+section+'\n'
        with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
            # Keep the staged input beside the original for Typst's relative imports.
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent,suffix='.typ',delete=False) as handle:
                staged = Path(handle.name)
            try:
                staged.write_bytes(new.encode('utf-8'))
                staged.chmod(DRAFT.stat().st_mode & 0o777)
                run = subprocess.run(['typst','compile','--root',str(ROOT),str(staged),str(Path(tmp)/'draft.pdf')],capture_output=True,text=True,timeout=300)
                require(run.returncode == 0, run.stderr[-2500:])
                require((Path(tmp)/'draft.pdf').read_bytes().startswith(b'%PDF-'), 'draft compile')
                require(DRAFT.read_bytes() == old, 'concurrent draft edit; retry')
                os.replace(staged,DRAFT)
            finally:
                staged.unlink(missing_ok=True)
    finally:
        os.close(lockfd)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fixtures',type=Path)
    ap.add_argument('--save-fixtures',type=Path)
    ap.add_argument('--update-draft',action='store_true')
    args = ap.parse_args()
    lemmas = formal()
    original = original_replay()
    archive = public_archive()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    corpus = json.loads(args.fixtures.read_text()) if args.fixtures else fresh()
    encoded = json.dumps(corpus,sort_keys=True,separators=(',',':')).encode()
    fingerprint = hashlib.sha256(encoded).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        source, library = Path(tmp)/'product.c', Path(tmp)/'product.so'
        source.write_text(NATIVE)
        subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(source),'-o',str(library)],check=True)
        so = C.CDLL(str(library))
        words = C.POINTER(C.c_uint32)
        so.product.argtypes = [C.POINTER(C.c_uint8),C.c_uint,words,words,C.c_uint]
        so.product.restype = None
        table, raw = run_native(so.product,corpus)
    if args.save_fixtures:
        with args.save_fixtures.open('xb') as file:
            file.write(encoded)
    if args.update_draft:
        update_draft(table,fingerprint,cpu,len(archive))
    print(json.dumps(dict(status='PASS',lemmas=lemmas,challenge_matches=128,stock_valid=128,
        stock_changed_message_rejections=128,explicit_coefficient_buffer_bytes=[1024,0],
        public_input_bytes_per_payment=4096,product_bytes_per_payment=4096,
        pinned_cpu=cpu,machine=os.uname().machine,compiler=subprocess.check_output(['cc','--version'],text=True).splitlines()[0],
        z3=z3.get_version_string(),corpus_sha256=fingerprint,raw_thread_ns=raw,summary=table,
        original_replay=original,public_pdfs_verified=len(archive),v13_sha256=V13,
        draft='updated' if args.update_draft else 'read only',
        scope='Portable native SHAKE128 expansion and matrix multiplication. End-to-end verification time, peak physical RAM and cross-CPU qualification remain unmeasured.')))


if __name__ == '__main__':
    main()
