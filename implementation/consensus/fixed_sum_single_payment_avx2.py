"""One-core verification of an experimental fixed-sum OTS payment fixture.

Run from the repository root. Requires g++, OpenSSL headers, AVX2 and liboqs-python.
The 32-byte key commits to a public salt and 23 ordered endpoints. Each link is
SHA256(b'FSC1' || salt16 || chain_u16be || step_u16be || value28)[:28].
The signature discloses the salt followed by the 23 intermediate values.
The fixture is versioned independently of the Turn 1403 wire format.
"""
import ctypes as ct
import hashlib
import hmac
import itertools
import json
import math
import os
import platform
import secrets
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

N, WIDTH, KEYS, REPEATS = 23, 28, 7, 9
DEST = Path('benchmarks/fixed_sum_single_payment_avx2.json')
CLOCK = time.thread_time_ns

NATIVE = r'''
#include <openssl/sha.h>
#include <algorithm>
#include <cstdint>
#include <cstring>
using U = uint32_t;
using V = U __attribute__((vector_size(32)));
static V rep(U x) { return V{x,x,x,x,x,x,x,x}; }
static U read32(const unsigned char *p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static void write32(unsigned char *p, U x) {
    p[0]=x>>24; p[1]=x>>16; p[2]=x>>8; p[3]=x;
}
static const U iv[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
static const U k[64]={
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
template<int n> static inline V rot(V x) { return (x>>n)|(x<<(32-n)); }
static inline void eight_links(const V prefix[5], V position, V state[7]) {
    V w[16];
    for(int j=0;j<5;++j) w[j]=prefix[j];
    w[5]=position;
    for(int j=0;j<7;++j) w[6+j]=state[j];
    w[13]=rep(0x80000000); w[14]=rep(0); w[15]=rep(52*8);
    V a=rep(iv[0]), b=rep(iv[1]), c=rep(iv[2]), d=rep(iv[3]);
    V e=rep(iv[4]), f=rep(iv[5]), g=rep(iv[6]), h=rep(iv[7]);
    for(int j=0;j<64;++j) {
        if(j>=16) {
            V x=w[(j-15)&15], y=w[(j-2)&15];
            w[j&15]+=(rot<7>(x)^rot<18>(x)^(x>>3)) + w[(j-7)&15] + (rot<17>(y)^rot<19>(y)^(y>>10));
        }
        V t=h+(rot<6>(e)^rot<11>(e)^rot<25>(e))+(g^(e&(f^g)))+rep(k[j])+w[j&15];
        V u=(rot<2>(a)^rot<13>(a)^rot<22>(a))+((a&b)^(c&(a^b)));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    V out[7]={a,b,c,d,e,f,g};
    for(int j=0;j<7;++j) state[j]=out[j]+rep(iv[j]);
}
extern "C" uint64_t scalar(const unsigned char *salt, unsigned char *values, const U *lo, const U *hi) {
    unsigned char block[64]={};
    std::memcpy(block,"FSC1",4); std::memcpy(block+4,salt,16);
    block[52]=0x80; write32(block+60,416);
    uint64_t links=0;
    for(U i=0;i<23;++i) {
        std::memcpy(block+24,values+28*i,28);
        for(U j=lo[i];j<hi[i];++j) {
            write32(block+20,(i<<16)|j);
            SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Transform(&ctx,block);
            for(int n=0;n<7;++n) write32(block+24+4*n,ctx.h[n]);
            ++links;
        }
        std::memcpy(values+28*i,block+24,28);
    }
    return links;
}
extern "C" uint64_t vector8(const unsigned char *salt, unsigned char *values, const U *lo, const U *hi) {
    V prefix[5]; prefix[0]=rep(0x46534331);
    for(int j=0;j<4;++j) prefix[1+j]=rep(read32(salt+4*j));
    int job[8]; std::fill(job,job+8,-1);
    U remaining[8]={}; V position=rep(0), state[7]={};
    int next=0; uint64_t rounds=0;
    for(;;) {
        U run=UINT32_MAX;
        for(int lane=0;lane<8;++lane) {
            if(job[lane]<0) {
                while(next<23 && lo[next]==hi[next]) ++next;
                if(next==23) continue;
                int i=next++; job[lane]=i; remaining[lane]=hi[i]-lo[i];
                position[lane]=(U(i)<<16)|lo[i];
                for(int n=0;n<7;++n) state[n][lane]=read32(values+28*i+4*n);
            }
            run=std::min(run,remaining[lane]);
        }
        if(run==UINT32_MAX) return rounds;
        for(U j=0;j<run;++j) { eight_links(prefix,position,state); position+=rep(1); }
        rounds+=run;
        for(int lane=0;lane<8;++lane) {
            if(job[lane]<0) continue;
            remaining[lane]-=run;
            if(remaining[lane]==0) {
                for(int n=0;n<7;++n) write32(values+28*job[lane]+4*n,state[n][lane]);
                job[lane]=-1;
            }
        }
    }
}
'''


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def layer_size(cap):
    total = N * cap // 2
    return sum((-1)**j * math.comb(N, j) * math.comb(total-j*(cap+1)+N-1, N-1)
               for j in range(total//(cap+1)+1))


def make_codec():
    lo, hi = 0, 1
    while layer_size(hi) < 2**256:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if layer_size(mid) >= 2**256:
            hi = mid
        else:
            lo = mid
    cap = hi
    require(cap < 65536, 'step index width')
    # prefix[m][s] counts suffixes of length m and sum <= s.
    import bisect
    prefix = [[1]]
    def cumulative(row, s):
        return 0 if s < 0 else row[min(s, len(row)-1)]
    for m in range(1, N):
        prev = prefix[-1]
        row, count = [], 0
        for s in range(m*cap+1):
            count += cumulative(prev, s)-cumulative(prev, s-cap-1)
            row.append(count)
        prefix.append(row)
    total = N*cap//2
    def unrank(rank):
        left, digits = total, []
        for m in reversed(range(N)):
            row = prefix[m]
            upper = cumulative(row, left)
            # For digit d, ranks below it occupy upper - F(left-d).
            idx = bisect.bisect_left(row, upper-rank)
            digit = left-idx
            require(0 <= digit <= cap, 'digit outside layer')
            rank -= upper-row[idx]
            digits.append(digit)
            left -= digit
        require(left == rank == 0, 'rank remainder')
        return digits
    def rank_of(digits):
        left, rank = total, 0
        for d, row in zip(digits, reversed(prefix)):
            rank += cumulative(row, left)-cumulative(row, left-d)
            left -= d
        return rank
    require(cumulative(prefix[-1], total)-cumulative(prefix[-1], total-cap-1) == layer_size(cap), 'layer count')
    for r in [0, 1, 2**256-1, layer_size(cap)-1] + [int.from_bytes(hashlib.sha256(bytes([i])).digest(), 'big') for i in range(64)]:
        require(rank_of(unrank(r)) == r, 'rank round trip')
    return cap, unrank


def load_engine(directory):
    src, lib = directory/'walk.cpp', directory/'walk.so'
    src.write_text(NATIVE)
    flags = ['-std=c++11', '-O3', '-mavx2', '-shared', '-fPIC']
    subprocess.run(['g++', *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
    module = ct.CDLL(str(lib))
    word_array = ct.c_uint32*N
    for name in ('scalar', 'vector8'):
        fn = getattr(module, name)
        fn.argtypes = [ct.c_char_p, ct.POINTER(ct.c_ubyte), ct.POINTER(ct.c_uint32), ct.POINTER(ct.c_uint32)]
        fn.restype = ct.c_uint64
    def walk(name, salt, values, lo, hi):
        require(len(salt)==16 and len(values)==N*WIDTH and len(lo)==len(hi)==N, 'native argument size')
        require(all(0 <= a <= b < 65536 for a,b in zip(lo,hi)), 'native step range')
        data = (ct.c_ubyte*len(values)).from_buffer_copy(values)
        count = getattr(module, name)(salt, data, word_array(*lo), word_array(*hi))
        return bytes(data), count
    return walk, flags


def reference(salt, values, lo, hi):
    ends = []
    for i, (start, stop) in enumerate(zip(lo, hi)):
        x = values[i*WIDTH:(i+1)*WIDTH]
        prefix = b'FSC1'+salt+i.to_bytes(2,'big')
        for j in range(start,stop):
            x = hashlib.sha256(prefix+j.to_bytes(2,'big')+x).digest()[:WIDTH]
        ends.append(x)
    return b''.join(ends)


def root(salt, ends):
    return hashlib.sha256(b'FSC1/root'+salt+ends).digest()


def run(walk, cap, unrank, oqs, slh_name):
    zeros, caps = [0]*N, [cap]*N
    def positions(pk, salt, msg):
        return unrank(int.from_bytes(hashlib.sha256(b'FSC1/payment'+pk+salt+msg).digest(),'big'))
    def verify(name, pk, msg, sig):
        if len(sig)!=16+N*WIDTH or len(pk)!=32 or len(msg)!=32:
            return False
        salt = sig[:16]
        pos = positions(pk,salt,msg)
        ends, _ = walk(name,salt,sig[16:],pos,caps)
        return hmac.compare_digest(root(salt,ends),pk)
    salt, values = bytes(range(16)), bytes((i % 251 for i in range(N*WIDTH)))
    starts = [317*i for i in range(N)]
    for lengths in ([0]*N, [0]*22+[9], [i%5 for i in range(N)], [8]*N):
        stops = [a+b for a,b in zip(starts,lengths)]
        expected = reference(salt,values,starts,stops)
        for method in ('scalar','vector8'):
            ends, count = walk(method,salt,values,starts,stops)
            require(ends==expected, 'scheduler control '+method)
            if method=='scalar':
                require(count==sum(lengths), 'scalar control count')
            else:
                require(sum(lengths)<=8*count and count<=sum(lengths), 'lane accounting')
                if len(set(lengths))==1:
                    require(count==3*lengths[0], 'uniform wave count')
    rows = []
    methods = ('scalar','vector8','stock_slh')
    orders = list(itertools.permutations(methods))
    for key in range(KEYS):
        salt, seeds, msg = secrets.token_bytes(16), secrets.token_bytes(WIDTH*N), secrets.token_bytes(32)
        ends, _ = walk('scalar',salt,seeds,zeros,caps)
        pk = root(salt,ends)
        pos = positions(pk,salt,msg)
        body, _ = walk('scalar',salt,seeds,zeros,pos)
        sig = salt+body
        require(reference(salt,body,pos,caps)==ends,'hashlib payment endpoints')
        recovered, rounds = walk('vector8',salt,body,pos,caps)
        links = sum(b-a for a,b in zip(pos,caps))
        require(recovered==ends and links<=8*rounds<=8*links,'AVX2 payment endpoints')
        changed_msg = bytes([msg[0]^1])+msg[1:]
        for name in methods[:2]:
            for bad in (sig[:-1],sig+b'\0',bytes([sig[0]^1])+sig[1:],sig[:-1]+bytes([sig[-1]^1])):
                require(not verify(name,pk,msg,bad),'bad signature accepted')
            require(not verify(name,pk,changed_msg,sig),'wrong payment accepted')
            require(not verify(name,bytes([pk[0]^1])+pk[1:],msg,sig),'wrong key accepted')
        with oqs.Signature(slh_name) as stock:
            spk = stock.generate_keypair()
            ssig = stock.sign(msg)
            require(not stock.verify(changed_msg,ssig,spk),'SLH payment control')
            def check(name):
                if name=='stock_slh':
                    return stock.verify(msg,ssig,spk)
                return verify(name,pk,msg,sig)
            for name in methods:
                require(check(name),'warm-up verification')
            full = {name:[] for name in methods}
            chain = {name:[] for name in methods[:2]}
            for trial in range(REPEATS):
                order = orders[(key*REPEATS+trial)%len(orders)]
                for name in order:
                    start = CLOCK()
                    ok = check(name)
                    elapsed = CLOCK()-start
                    require(ok,'timed payment rejected')
                    full[name].append(elapsed)
                for name in (methods[:2] if (key+trial)%2==0 else methods[1::-1]):
                    start = CLOCK()
                    got, count = walk(name,salt,body,pos,caps)
                    elapsed = CLOCK()-start
                    require(got==ends and count==(links if name=='scalar' else rounds),'timed chain replay')
                    chain[name].append(elapsed)
        rows.append(dict(key=key,signature_bytes=len(sig),stock_signature_bytes=len(ssig),steps=links,
                         lengths=[cap-x for x in pos],vector_rounds=rounds,idle_lane_slots=8*rounds-links,
                         full_verify_ns=full,chain_walk_ns=chain))
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    info = Path('/proc/cpuinfo').read_text().strip().split('\n\n')
    core = next(d for block in info for d in [dict((a.strip(),b.strip()) for a,b in (line.split(':',1) for line in block.splitlines() if ':' in line))] if d.get('processor')==str(cpu))
    require('avx2' in core.get('flags','').split(), 'pinned CPU lacks AVX2')
    import oqs
    names = oqs.get_enabled_sig_mechanisms()
    algo = next((n for n in ('SLH_DSA_PURE_SHA2_128S','SLH-DSA-SHA2-128s','SLH-DSA-pure-SHA2-128s') if n in names), None)
    require(algo is not None, 'stock pure SLH-DSA-SHA2-128s unavailable')
    start = CLOCK()
    cap, unrank = make_codec()
    setup = CLOCK()-start
    with tempfile.TemporaryDirectory() as directory:
        walk, flags = load_engine(Path(directory))
        rows = run(walk,cap,unrank,oqs,algo)
    med = statistics.median
    methods = ('scalar','vector8','stock_slh')
    times = {m:med(med(r['full_verify_ns'][m]) for r in rows)/1000 for m in methods}
    walks = {m:med(med(r['chain_walk_ns'][m]) for r in rows)/1000 for m in methods[:2]}
    ratios = {m:med(med(r['full_verify_ns']['vector8'])/med(r['full_verify_ns'][m]) for r in rows) for m in ('scalar','stock_slh')}
    payload = rows[0]['signature_bytes']
    require(all(r['signature_bytes']==660 and r['stock_signature_bytes']==7856 for r in rows), 'fixture or stock signature size')
    result = dict(status='PASS',fixture='FSC1',cpu=cpu,cpu_model=core.get('model name'),kernel=platform.release(),
                  python=sys.version,compiler=subprocess.check_output(['g++','--version'],text=True).splitlines()[0],flags=flags,
                  openssl_cli=subprocess.check_output(['openssl','version'],text=True).strip(),stock_scheme=algo,
                  liboqs=oqs.oqs_version() if hasattr(oqs,'oqs_version') else None,clock='thread_time_ns',
                  cap=cap,layer_cardinality=str(layer_size(cap)),codec_setup_and_selftest_ns=setup,
                  signature_bytes=payload,one_item_witness_bytes=len(b'\x01\xfd'+payload.to_bytes(2,'little')+bytes(payload)),
                  keys=KEYS,repeats=REPEATS,median_of_key_medians_full_us=times,median_of_key_medians_chain_us=walks,
                  paired_full_verify_vector8_over=ratios,rows=rows,
                  scope='Warm one-core independent payments. Full verify includes payment decoding or the stock Python binding. Chain walk includes ctypes and data copies. One-time signer restore, multi-target security, block pricing and funded-output framing are outside this measurement.')
    DEST.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w',dir=DEST.parent,delete=False,encoding='utf-8') as out:
        pending = Path(out.name)
        json.dump(result,out,indent=2,allow_nan=False)
        out.write('\n')
    try:
        require(json.loads(pending.read_text())==result,'dataset round trip')
        os.replace(pending,DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps(dict(status='PASS',dataset=str(DEST),full_verify_us=times,chain_walk_us=walks,
                          paired_vector8_over=ratios,cap=cap,idle_lane_slots=[r['idle_lane_slots'] for r in rows])))


if __name__=='__main__':
    main()
