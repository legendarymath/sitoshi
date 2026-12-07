"""Compare complete fixed-width Falcon-padded-512 checks on one Linux core.

Run from the repository with python3 implementation/consensus/falcon_independent_first_spend_ntt_lanes.py.
Only public keys, signatures and digest bytes enter the native checkers.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon_independent_first_spend_ntt_lanes.json'
SUITE = 'Falcon-padded-512'
PK, SIG, MSG = 897, 666, 32
STRIDE = PK + SIG + MSG
COUNTS = (16, 64, 256, 1024)
MODES = ('liboqs', 'scalar', 'eight_lanes')
FLAGS = ['-std=c++14', '-O3', '-march=native', '-fPIC', '-shared']

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <utility>
#include <vector>
#include <openssl/evp.h>

extern "C" {
struct OQS_SIG;
OQS_SIG *OQS_SIG_new(const char *);
void OQS_SIG_free(OQS_SIG *);
int OQS_SIG_verify(const OQS_SIG *, const unsigned char *, size_t,
                   const unsigned char *, size_t, const unsigned char *);
OQS_SIG *begin_falcon() { return OQS_SIG_new("Falcon-padded-512"); }
void end_falcon(OQS_SIG *s) { OQS_SIG_free(s); }
}

using Byte = unsigned char;
constexpr int N=512, Q=12289, PK=897, SIG=666, MSG=32, STRIDE=PK+SIG+MSG;
constexpr uint64_t NORM_LIMIT=34034726;
using Word=uint32_t;
inline Word mul(Word a, Word b) { return (a*b)%Q; }
Word power(Word a, int exponent) {
    Word r=1;
    while (exponent) {
        if (exponent&1) r=mul(r,a);
        a=mul(a,a); exponent>>=1;
    }
    return r;
}
struct Tables {
    Word twist[N], finish[N], forward[N], inverse[N];
    Tables() {
        Word z=2;
        while (z<Q && power(z,N)!=Q-1) ++z;
        if (z==Q) throw std::runtime_error("missing root");
        const Word iz=power(z,Q-2), scale=power(N,Q-2);
        for (int i=0;i<N;++i) { twist[i]=power(z,i); finish[i]=mul(scale,power(iz,i)); }
        for (int h=1;h<N;h*=2) {
            for (int j=0;j<h;++j) {
                forward[h+j]=power(z,(N/h)*j);
                inverse[h+j]=power(iz,(N/h)*j);
            }
        }
    }
};
const Tables& tables() { static const Tables t; return t; }
template<int W> using Poly=std::array<std::array<Word,W>,N>;

template<int W> void transform(Poly<W>& a, const Word *roots) {
    for (int i=1,j=0;i<N;++i) {
        int bit=N/2;
        while (j&bit) { j^=bit; bit>>=1; }
        j^=bit;
        if (i<j) std::swap(a[i],a[j]);
    }
    for (int h=1;h<N;h*=2) for (int start=0;start<N;start+=2*h) {
        for (int j=0;j<h;++j) {
            auto &lo=a[start+j], &hi=a[start+j+h];
            const Word w=roots[h+j];
            for (int k=0;k<W;++k) {
                Word x=lo[k], y=mul(hi[k],w);
                lo[k]=x+y>=Q ? x+y-Q : x+y;
                hi[k]=x>=y ? x-y : x+Q-y;
            }
        }
    }
}
template<int W> void product(Poly<W>& a, Poly<W>& b) {
    const Tables& t=tables();
    for (int i=0;i<N;++i) for (int k=0;k<W;++k) {
        a[i][k]=mul(a[i][k],t.twist[i]); b[i][k]=mul(b[i][k],t.twist[i]);
    }
    transform<W>(a,t.forward); transform<W>(b,t.forward);
    for (int i=0;i<N;++i) for (int k=0;k<W;++k) a[i][k]=mul(a[i][k],b[i][k]);
    transform<W>(a,t.inverse);
    for (int i=0;i<N;++i) for (int k=0;k<W;++k) a[i][k]=mul(a[i][k],t.finish[i]);
}
extern "C" int arithmetic_test() {
    Poly<8> a{}, b{};
    for (int i=0;i<N;++i) for (int k=0;k<8;++k) {
        a[i][k]=(i*i+31*i+73*k+1)%Q; b[i][k]=(i*i+47*i*(k+1)+3)%Q;
    }
    auto x=a, y=b;
    product<8>(x,y);
    for (int t=0;t<N;++t) for (int k=0;k<8;++k) {
        int64_t v=0;
        for (int i=0;i<N;++i) {
            int j=t-i;
            int64_t term=int64_t(a[i][k])*b[(j+N)%N][k];
            v+=j<0 ? -term : term;
        }
        if (x[t][k]!=Word((v%Q+Q)%Q)) return 0;
    }
    return 1;
}
struct Bits {
    const Byte *pos,*end;
    Word acc=0; unsigned left=0;
    Bits(const Byte *p,const Byte *e):pos(p),end(e) {}
    int take(unsigned n) {
        while (left<n) {
            if (pos==end) return -1;
            acc=(acc<<8)|*pos++; left+=8;
        }
        left-=n; return (acc>>left)&((1u<<n)-1);
    }
    bool zero_tail() const {
        return !(acc&((1u<<left)-1)) && std::all_of(pos,end,[](Byte b){return b==0;});
    }
};
// Re-squeeze from the beginning with a longer prefix if rejection sampling needs it.
void hash_point(const Byte *salt,const Byte *msg,Word *out) {
    std::vector<Byte> buf(1536);
    for (;;) {
        EVP_MD_CTX *ctx=EVP_MD_CTX_new();
        bool ok=ctx && EVP_DigestInit_ex(ctx,EVP_shake256(),nullptr)==1
            && EVP_DigestUpdate(ctx,salt,40)==1 && EVP_DigestUpdate(ctx,msg,MSG)==1
            && EVP_DigestFinalXOF(ctx,buf.data(),buf.size())==1;
        EVP_MD_CTX_free(ctx);
        if (!ok) throw std::runtime_error("OpenSSL SHAKE256 failed");
        int n=0;
        for (size_t i=0;i+1<buf.size();i+=2) {
            Word w=(Word(buf[i])<<8)|buf[i+1];
            if (w<5*Q) { out[n++]=w%Q; if (n==N) return; }
        }
        buf.resize(buf.size()*2);
    }
}
template<int W> bool decode(const Byte *r,int k,Poly<W>& h,Poly<W>& s,
                            Poly<W>& point,uint64_t& norm) {
    const Byte *sig=r+PK;
    if (r[0]!=9 || sig[0]!=0x39) return false;
    Bits key(r+1,r+PK), body(sig+41,sig+SIG);
    for (int i=0;i<N;++i) {
        int v=key.take(14), head=body.take(8);
        if (v<0 || v>=Q || head<0) return false;
        int mag=head&127;
        for (;;) {
            int bit=body.take(1);
            if (bit<0) return false;
            if (bit) break;
            mag+=128;
            if (mag>2047) return false;
        }
        if (!mag && (head&128)) return false;
        h[i][k]=v; s[i][k]=(head&128) ? Q-mag : mag; norm+=mag*mag;
    }
    if (!body.zero_tail()) return false;
    Word c[N]; hash_point(sig+1,r+PK+SIG,c);
    for (int i=0;i<N;++i) point[i][k]=c[i];
    return true;
}
template<int W> void verify_group(const Byte *r,int count,Byte *out) {
    Poly<W> h{}, s{}, point{};
    std::array<uint64_t,W> norm{};
    for (int k=0;k<count;++k) out[k]=decode<W>(r+k*STRIDE,k,h,s,point,norm[k]);
    product<W>(h,s);
    for (int i=0;i<N;++i) for (int k=0;k<count;++k) {
        int d=int(point[i][k])-int(h[i][k]);
        if (d>Q/2) d-=Q;
        if (d<-(Q/2)) d+=Q;
        norm[k]+=d*d;
    }
    for (int k=0;k<count;++k) out[k]=out[k] && norm[k]<=NORM_LIMIT;
}
extern "C" int check_records(OQS_SIG *suite,int mode,const Byte *r,int n,Byte *out) {
    try {
        if (!suite || n<0 || mode<0 || mode>2) return -1;
        if (mode==0) {
            for (int i=0;i<n;++i,r+=STRIDE)
                out[i]=OQS_SIG_verify(suite,r+PK+SIG,MSG,r+PK,SIG,r)==0;
        } else if (mode==1) {
            for (int i=0;i<n;++i) verify_group<1>(r+i*STRIDE,1,out+i);
        } else {
            for (int i=0;i<n;i+=8) verify_group<8>(r+i*STRIDE,std::min(8,n-i),out+i);
        }
        return 0;
    } catch (...) { return -1; }
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def corpus():
    records = []
    keys = set()
    for i in range(max(COUNTS)):
        msg = hashlib.sha256(b'Sitoshi/Falcon/independent-NTT/v1\0' + i.to_bytes(4, 'little')).digest()
        with oqs.Signature(SUITE) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        require(len(pk) == PK and len(sig) == SIG and pk not in keys, 'unexpected width or duplicate key')
        keys.add(pk)
        records.append(pk + sig + msg)
    return records


def controls(records):
    # Every fault rotates through all eight lanes. Other lanes must keep passing.
    panels = []
    for lane in range(8):
        good = records[:8]
        for fault in ('digest', 'key_swap', 'nonce', 'key_header', 'unreduced_key', 'signature_header', 'negative_zero'):
            bad = bytearray(good[lane])
            if fault == 'digest':
                bad[-1] ^= 1
            elif fault == 'key_swap':
                bad[:PK] = good[(lane + 1) % 8][:PK]
            elif fault == 'nonce':
                bad[PK + 1] ^= 1
            elif fault == 'key_header':
                bad[0] = 255
            elif fault == 'unreduced_key':
                bad[1:3] = b'\xff\xff'
            elif fault == 'signature_header':
                bad[PK] = 255
            else:
                bad[PK + 41:PK + 43] = b'\x80\x80'
            sample = good.copy()
            sample[lane] = bytes(bad)
            expected = bytearray([1] * 8)
            expected[lane] = 0
            panels.append((fault, b''.join(sample), bytes(expected)))
    return panels


def mapped_oqs():
    candidates = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                candidates.add(path.resolve(strict=True))
    require(len(candidates) == 1, f'expected one loaded liboqs shared object, found {candidates}')
    return candidates.pop()


def run():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity failed')
    records = corpus()
    combined = b''.join(records)
    libpath = mapped_oqs()
    rows = []
    seed = 238703
    rng = random.Random(seed)
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / 'verifier.cpp'
        shared = source.with_suffix('.so')
        source.write_text(NATIVE, encoding='utf-8')
        cmd = ['g++', *FLAGS, str(source), str(libpath), '-lcrypto', '-o', str(shared)]
        subprocess.run(cmd, check=True)
        lib = ct.CDLL(str(shared))
        lib.begin_falcon.restype = ct.c_void_p
        lib.end_falcon.argtypes = [ct.c_void_p]
        lib.end_falcon.restype = None
        lib.check_records.argtypes = [ct.c_void_p, ct.c_int, ct.c_char_p, ct.c_int, ct.POINTER(ct.c_ubyte)]
        require(lib.arithmetic_test() == 1, 'negacyclic multiplication disagrees with schoolbook')
        suite = lib.begin_falcon()
        require(suite, 'liboqs could not initialize Falcon-padded-512')
        try:
            def check(mode, data, expected):
                n = len(expected)
                require(len(data) >= n * STRIDE, 'short test buffer')
                decisions = (ct.c_ubyte * n)()
                ptr = ct.c_char_p(data)
                start = time.thread_time_ns()
                rc = lib.check_records(suite, mode, ptr, n, decisions)
                elapsed = time.thread_time_ns() - start
                require(rc == 0 and bytes(decisions) == expected, f'{MODES[mode]} disagreed at n={n}')
                return elapsed

            negatives = controls(records)
            for mode in range(len(MODES)):
                for fault, sample, expected in negatives:
                    try:
                        check(mode, sample, expected)
                    except RuntimeError as exc:
                        raise RuntimeError(f'{fault}, failed lane {expected.index(0)}') from exc
                for n in range(1, 17):
                    check(mode, combined[:n * STRIDE], bytes([1]) * n)
                check(mode, combined, bytes([1]) * len(records))
            for n in COUNTS:
                data = combined[:n * STRIDE]
                expected = bytes([1]) * n
                orders = list(itertools.permutations(range(3))) * 2
                rng.shuffle(orders)
                for round_no, order in enumerate(orders):
                    times = {MODES[m]: check(m, data, expected) for m in order}
                    rows.append({'signatures': n, 'round': round_no, 'order': [MODES[m] for m in order], 'thread_cpu_ns': times})
        finally:
            lib.end_falcon(suite)
    summary = []
    for n in COUNTS:
        paired = [r['thread_cpu_ns'] for r in rows if r['signatures'] == n]
        summary.append({'signatures': n, 'median_ns_per_verify': {m: statistics.median(t[m] for t in paired) / n for m in MODES}, 'median_paired_speedup_vs_scalar': statistics.median(t['scalar'] / t['eight_lanes'] for t in paired), 'median_paired_speedup_vs_liboqs': statistics.median(t['liboqs'] / t['eight_lanes'] for t in paired), 'eight_lane_wins_vs_liboqs': sum(t['eight_lanes'] < t['liboqs'] for t in paired)})
    receipt = {'status': 'PASS', 'suite': SUITE, 'cpu': cpu, 'machine': platform.machine(), 'cpu_description': next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.processor()), 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'flags': FLAGS, 'liboqs_file': libpath.name, 'liboqs_sha256': hashlib.sha256(libpath.read_bytes()).hexdigest(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'corpus_sha256': hashlib.sha256(combined).hexdigest(), 'independent_keys': len(records), 'key_B': PK, 'signature_B': SIG, 'negative_panels': len(negatives), 'order_seed': seed, 'summary': summary, 'rounds': rows, 'scope': 'Hot repeated batches on one pinned Linux core. The timer includes the native call, fixed-width decoding, SHAKE256, ring multiplication and per-signature norm checks. Key generation and signing are outside it. Inputs are synthetic 32-byte digests. Bitcoin transaction parsing, sighash construction, key commitment hashing, cross-CPU timing and worst-case pricing require separate evidence. The eight-lane layout leaves instruction selection to the compiler.'}
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
        tmp = Path(out.name)
        try:
            json.dump(receipt, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'corpus_sha256': receipt['corpus_sha256'], 'negative_panels': len(negatives), 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    run()
