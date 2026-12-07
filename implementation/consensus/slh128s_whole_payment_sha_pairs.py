"""Run from the repo root. Use --replay to check the saved public corpus again.

Measures the SLH-DSA verifier stage of a first spend. The 32-byte payment
messages are synthetic. Transaction parsing, key commitments, sighash creation
and script execution are outside the measurement.
"""
import argparse
import base64
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import subprocess
import tempfile
import time
from pathlib import Path
from statistics import median

import oqs


DATA = Path('benchmarks/slh128s_whole_payment_sha_pairs.json')
PAYMENTS = 16
PK, MSG, SIG = 32, 32, 7856
STRIDE = PK + MSG + SIG
MODES = ('stock_liboqs', 'sha_one', 'sha_pairs')
FLAGS = ['-std=c++17', '-O3', '-fPIC', '-shared', '-msha', '-mssse3', '-msse4.1', '-Wno-deprecated-declarations']

NATIVE = r'''
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <immintrin.h>
#include <array>
#include <cstdint>
#include <cstring>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Address = std::array<Byte,22>;
using U32 = uint32_t;
using U64 = uint64_t;

static void put32(Byte* out, U32 v) {
    for (int i=3; i>=0; --i) { out[i]=Byte(v); v >>= 8; }
}
static U64 integer(const Byte* p, int n) {
    U64 v=0;
    for (int i=0; i<n; ++i) v=(v<<8)|p[i];
    return v;
}
static Address address(int layer, U64 tree, int type, U32 key, U32 a=0, U32 b=0) {
    Address out{};
    out[0]=Byte(layer);
    for (int i=8; i>=1; --i) { out[i]=Byte(tree); tree >>= 8; }
    out[9]=Byte(type);
    put32(out.data()+10,key); put32(out.data()+14,a); put32(out.data()+18,b);
    return out;
}
static constexpr U32 K[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

struct Job { Byte block[64]; Node* output; };
struct Hashes {
    SHA256_CTX seeded;
    __m128i initial_abef, initial_cdgh;
    bool pairs;
    Hashes(const Byte* seed, bool use_pairs): pairs(use_pairs) {
        Byte prefix[64]{};
        std::memcpy(prefix,seed,16);
        SHA256_Init(&seeded); SHA256_Update(&seeded,prefix,sizeof(prefix));
        auto lo=_mm_loadu_si128(reinterpret_cast<const __m128i*>(seeded.h));
        auto hi=_mm_loadu_si128(reinterpret_cast<const __m128i*>(seeded.h+4));
        lo=_mm_shuffle_epi32(lo,0xb1); hi=_mm_shuffle_epi32(hi,0x1b);
        initial_abef=_mm_alignr_epi8(lo,hi,8);
        initial_cdgh=_mm_blend_epi16(hi,lo,0xf0);
    }
    // The public-seed prefix occupies one full block. Both F and H have
    // exactly one padded block left. Snapshot operands before updating nodes.
    static void prepare(Job& j, const Address& a, const Byte* left,
                        const Byte* right, Node& out) {
        std::memset(j.block,0,64);
        std::memcpy(j.block,a.data(),22); std::memcpy(j.block+22,left,16);
        const int used=right ? 54 : 38;
        if (right) std::memcpy(j.block+38,right,16);
        j.block[used]=0x80;
        put32(j.block+60,(64+used)*8);
        j.output=&out;
    }
    template<int L> void compress(Job* jobs) const {
        const auto swap=_mm_setr_epi8(3,2,1,0,7,6,5,4,11,10,9,8,15,14,13,12);
        __m128i abef[L], cdgh[L], words[L][4];
        for (int lane=0; lane<L; ++lane) {
            abef[lane]=initial_abef; cdgh[lane]=initial_cdgh;
            for (int j=0; j<4; ++j) {
                auto p=reinterpret_cast<const __m128i*>(jobs[lane].block+16*j);
                words[lane][j]=_mm_shuffle_epi8(_mm_loadu_si128(p),swap);
            }
        }
        for (int group=0; group<16; ++group) {
            const int i=group&3;
            const auto k=_mm_loadu_si128(reinterpret_cast<const __m128i*>(K+4*group));
            for (int lane=0; lane<L; ++lane) {
                auto& w=words[lane];
                if (group>=4) {
                    auto first=_mm_sha256msg1_epu32(w[i],w[(i+1)&3]);
                    auto mid=_mm_alignr_epi8(w[(i+3)&3],w[(i+2)&3],4);
                    w[i]=_mm_sha256msg2_epu32(_mm_add_epi32(first,mid),w[(i+3)&3]);
                }
                auto wk=_mm_add_epi32(k,w[i]);
                cdgh[lane]=_mm_sha256rnds2_epu32(cdgh[lane],abef[lane],wk);
                wk=_mm_shuffle_epi32(wk,0x0e);
                abef[lane]=_mm_sha256rnds2_epu32(abef[lane],cdgh[lane],wk);
            }
        }
        for (int lane=0; lane<L; ++lane) {
            auto a=_mm_shuffle_epi32(_mm_add_epi32(abef[lane],initial_abef),0x1b);
            auto b=_mm_shuffle_epi32(_mm_add_epi32(cdgh[lane],initial_cdgh),0xb1);
            auto digest=_mm_shuffle_epi8(_mm_blend_epi16(a,b,0xf0),swap);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(jobs[lane].output->data()),digest);
        }
    }
    void run(Job* jobs,int n) const {
        int i=0;
        if (pairs) for (; i+1<n; i+=2) compress<2>(jobs+i);
        for (; i<n; ++i) compress<1>(jobs+i);
    }
    Node combine(const Address& a,const Node* nodes,int n) const {
        static_assert(sizeof(Node)==16);
        SHA256_CTX ctx=seeded;
        Byte digest[32];
        SHA256_Update(&ctx,a.data(),a.size()); SHA256_Update(&ctx,nodes,n*16);
        SHA256_Final(digest,&ctx);
        Node out; std::memcpy(out.data(),digest,16); return out;
    }
};

static void parent_job(Job& j,const Address& a,Node& node,const Byte* sibling,U32 index) {
    if (index&1) Hashes::prepare(j,a,sibling,node.data(),node);
    else Hashes::prepare(j,a,node.data(),sibling,node);
}
static Node fors(const Hashes& h,const Byte* md,U64 tree,U32 leaf,const Byte*& sig) {
    Node nodes[14]; U32 index[14]; Job jobs[14];
    for (int i=0; i<14; ++i) {
        unsigned digit=0;
        for (int k=0; k<12; ++k) {
            const int bit=12*i+k;
            digit=(digit<<1)|((md[bit/8]>>(7-bit%8))&1);
        }
        index[i]=4096*i+digit;
        Hashes::prepare(jobs[i],address(0,tree,3,leaf,0,index[i]),sig+208*i,nullptr,nodes[i]);
    }
    h.run(jobs,14);
    for (int level=1; level<=12; ++level) {
        for (int i=0; i<14; ++i) {
            const auto a=address(0,tree,3,leaf,level,index[i]>>1);
            parent_job(jobs[i],a,nodes[i],sig+208*i+16*level,index[i]);
            index[i] >>= 1;
        }
        h.run(jobs,14);
    }
    sig+=14*208;
    return h.combine(address(0,tree,4,leaf),nodes,14);
}
static Node xmss(const Hashes& h,int layer,U64 tree,U32 leaf,const Node& input,const Byte*& sig) {
    Node nodes[35]; int digits[35]; Job jobs[35]; int checksum=0;
    for (int i=0; i<32; ++i) {
        digits[i]=(input[i/2]>>(i%2 ? 0 : 4))&15;
        checksum+=15-digits[i];
    }
    for (int i=0; i<3; ++i) digits[32+i]=(checksum>>(8-4*i))&15;
    std::memcpy(nodes,sig,sizeof(nodes)); sig+=sizeof(nodes);
    for (int step=0; step<15; ++step) {
        int count=0;
        for (int chain=0; chain<35; ++chain) {
            if (digits[chain]>step) continue;
            auto a=address(layer,tree,0,leaf,chain,step);
            Hashes::prepare(jobs[count++],a,nodes[chain].data(),nullptr,nodes[chain]);
        }
        h.run(jobs,count);
    }
    Node result=h.combine(address(layer,tree,1,leaf),nodes,35);
    for (int level=1; level<=9; ++level) {
        parent_job(jobs[0],address(layer,tree,2,0,level,leaf>>1),result,sig,leaf);
        h.run(jobs,1); sig+=16; leaf>>=1;
    }
    return result;
}
static bool verify(const Byte* pk,const Byte* msg,const Byte* signature,bool pairs) {
    // Pure FIPS 205, empty context. H_msg needs one MGF1-SHA256 block.
    Byte first[16+32+2+32]{}; Byte mgf[16+16+32+4]{}; Byte md[32];
    std::memcpy(first,signature,16); std::memcpy(first+16,pk,32); std::memcpy(first+50,msg,32);
    std::memcpy(mgf,signature,16); std::memcpy(mgf+16,pk,16);
    SHA256(first,sizeof(first),mgf+32); SHA256(mgf,sizeof(mgf),md);
    U64 tree=integer(md+21,7)&((U64(1)<<54)-1);
    U32 leaf=integer(md+28,2)&511;
    Hashes h(pk,pairs);
    const Byte* cursor=signature+16;
    Node root=fors(h,md,tree,leaf,cursor);
    for (int layer=0; layer<7; ++layer) {
        root=xmss(h,layer,tree,leaf,root,cursor);
        leaf=tree&511; tree>>=9;
    }
    return cursor==signature+7856 && std::memcmp(root.data(),pk+16,16)==0;
}
using StockVerify=int (*)(const void*,const Byte*,size_t,const Byte*,size_t,const Byte*);
extern "C" int panel(const Byte* records,int count,int mode,void* algorithm,StockVerify stock) {
    int accepted=0;
    for (int i=0; i<count; ++i) {
        const Byte* key=records+7920*i;
        const Byte* msg=key+32; const Byte* sig=msg+32;
        if (mode==0) accepted+=(stock(algorithm,msg,32,sig,7856,key)==0);
        else accepted+=verify(key,msg,sig,mode==2);
    }
    return accepted;
}
extern "C" const char* linked_openssl() { return OpenSSL_version(OPENSSL_VERSION); }
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def mechanism():
    for name in oqs.get_enabled_sig_mechanisms():
        token = ''.join(ch for ch in name.lower() if ch.isalnum())
        if token in ('slhdsapuresha2128s', 'slhdsasha2128s'):
            return name
    raise RuntimeError('Pure FIPS 205 SHA2-128s is unavailable')


def make_records(name):
    rows = []
    for index in range(PAYMENTS):
        msg = hashlib.sha256(b'Sitoshi whole payment SHA pairs v1' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
            require((len(key), len(sig)) == (PK, SIG), 'unexpected SLH-DSA widths')
            require(signer.verify(msg, sig, key), 'generated record failed stock verification')
            rows.append(bytes(key) + msg + bytes(sig))
    return b''.join(rows)


def mapped_oqs():
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            return Path(fields[5]).resolve(strict=True)
    raise RuntimeError('loaded liboqs mapping unavailable')


def score(panel, records, mode, handle, fn):
    return panel(records, PAYMENTS, mode, handle, fn)


def controls(panel, corpus, handle, fn):
    # Offsets after the public key and message select R, FORS, WOTS+ and XMSS.
    offset = PK + MSG
    changes = {'public_seed': 0, 'public_root': 16, 'payment_digest': PK,
               'randomizer': offset, 'fors_secret': offset+16, 'fors_path': offset+32,
               'wots_chain': offset+16+14*208, 'xmss_path': offset+16+14*208+35*16,
               'last_top_sibling': STRIDE-1}
    output = {}
    for label, pos in changes.items():
        altered = bytearray(corpus)
        for i in range(PAYMENTS):
            altered[i*STRIDE+pos] ^= 1
        bad = bytes(altered)
        counts = [score(panel, bad, mode, handle, fn) for mode in range(3)]
        require(counts == [0, 0, 0], f'{label} accepted {counts}')
        output[label] = dict(zip(MODES, counts))
    return output


def timed(panel, records, handle, fn):
    orders = list(itertools.permutations(range(3))) * 2
    random.Random(242503).shuffle(orders)
    raw = []
    for order in orders:
        sample = {'order': [MODES[i] for i in order], 'panel_thread_ns': {}}
        for mode in order:
            start = time.thread_time_ns()
            count = score(panel, records, mode, handle, fn)
            elapsed = time.thread_time_ns() - start
            require(count == PAYMENTS and elapsed > 0, 'timed verification failed')
            sample['panel_thread_ns'][MODES[mode]] = elapsed
        raw.append(sample)
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    info = next(section for section in Path('/proc/cpuinfo').read_text().split('\n\n')
                if any(line.split(':', 1)[0].strip() == 'processor' and line.split(':', 1)[1].strip() == str(cpu)
                       for line in section.splitlines() if ':' in line))
    cpu_fields = dict(tuple(part.strip() for part in line.split(':', 1)) for line in info.splitlines() if ':' in line)
    require({'sha_ni', 'ssse3', 'sse4_1'} <= set(cpu_fields['flags'].split()), 'requires x86 SHA, SSSE3 and SSE4.1')
    name = mechanism()
    if args.replay:
        saved = json.loads(DATA.read_text())
        records = base64.b64decode(saved['public_records_base64'], validate=True)
        require(saved['algorithm'] == name and sha(records) == saved['public_records_sha256'], 'corpus identity')
    else:
        records = make_records(name)
    require(len(records) == PAYMENTS*STRIDE, 'corpus length')
    require(len({records[i:i+PK] for i in range(0,len(records),STRIDE)}) == PAYMENTS, 'duplicate key')
    libpath = mapped_oqs()
    lib = ct.CDLL(str(libpath))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    handle = lib.OQS_SIG_new(name.encode())
    require(handle, 'OQS_SIG_new failed')
    fn = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    try:
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp)/'verify.cpp'
            binary = Path(temp)/'verify.so'
            source.write_text(NATIVE)
            subprocess.run(['g++', *FLAGS, str(source), '-o', str(binary), '-lcrypto'], check=True)
            native = ct.CDLL(str(binary))
            native.linked_openssl.restype = ct.c_char_p
            panel = native.panel
            panel.restype = ct.c_int
            panel.argtypes = [ct.c_char_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p]
            positives = [score(panel, records, mode, handle, fn) for mode in range(3)]
            require(positives == [PAYMENTS]*3, f'independent root reconstruction failed {positives}')
            negatives = controls(panel, records, handle, fn)
            if args.replay:
                require(saved['negative_acceptances'] == negatives, 'negative control mismatch')
                print(json.dumps({'status':'PASS', 'replayed_sha256':sha(records), 'valid_per_mode':positives}))
                return
            raw = timed(panel, records, handle, fn)
            openssl = native.linked_openssl().decode()
    finally:
        lib.OQS_SIG_free(handle)
    medians = {mode: median(row['panel_thread_ns'][mode] for row in raw)/PAYMENTS for mode in MODES}
    ratios = {}
    for base in MODES[:2]:
        paired = [row['panel_thread_ns'][base]/row['panel_thread_ns']['sha_pairs'] for row in raw]
        ratios[base+'_over_sha_pairs'] = {'median_paired_ratio':median(paired), 'sha_pairs_wins':sum(x>1 for x in paired)}
    receipt = {'status':'PASS', 'algorithm':name, 'payments':PAYMENTS, 'record_format':'pk[32] || digest[32] || sig[7856]',
               'public_records_base64':base64.b64encode(records).decode(), 'public_records_sha256':sha(records),
               'valid_per_mode':dict(zip(MODES,positives)), 'negative_acceptances':negatives, 'samples':raw,
               'median_thread_ns_per_payment':medians, 'comparisons':ratios, 'pinned_cpu':cpu,
               'cpu_model':cpu_fields['model name'], 'kernel':platform.release(), 'liboqs':lib.OQS_version().decode(),
               'liboqs_binary_sha256':sha(libpath.read_bytes()), 'openssl':openssl, 'compile_flags':FLAGS,
               'compiler':subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
               'native_source_sha256':sha(NATIVE.encode()), 'driver_sha256':sha(Path(__file__).read_bytes()),
               'scope':'Resident independent signatures, pure empty-context SLH-DSA. Includes H_msg, seed setup, FORS, WOTS+, authentication paths and root comparison. Timings include one FFI call per panel. Consensus charge, other CPU architectures and whole-node validation remain unmeasured.'}
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, prefix=DATA.stem+'.', suffix='.tmp', delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(receipt,out,indent=2,allow_nan=False); out.write('\n'); out.flush(); os.fsync(out.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        reread = json.loads(tmp.read_text())
        require(reread == receipt, 'dataset round trip')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status':'PASS','dataset':str(DATA),'public_records_sha256':sha(records),
                      'median_thread_ns_per_payment':medians,'comparisons':ratios}))


if __name__ == '__main__':
    main()
