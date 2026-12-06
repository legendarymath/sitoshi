"""Measure full deterministic SLH-DSA-SHA2-128s signing with a host-supplied top path.

The first ordinary full tree walk can export public nodes. Subsequent payments request
only the siblings of their top leaf. The host sees that leaf index at request time.
The signer releases the payment signature only after checking its enrolled root.
All keys in this benchmark are disposable. Requires liboqs-python, g++ and libcrypto.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

KERNEL = r'''
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <array>
#include <cstdint>
#include <cstring>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Fetch = int (*)(unsigned, Byte*);
static void put32(Byte* p, uint32_t x) {
    for (int i=3; i>=0; --i) { p[i]=Byte(x); x >>= 8; }
}
static uint64_t read_be(const Byte* p, int n) {
    uint64_t v=0;
    for (int i=0; i<n; ++i) v=(v<<8)|p[i];
    return v;
}
struct Layer {
    const Byte* sk;
    SHA256_CTX prefix;
    unsigned layer=0;
    uint64_t tree=0;
    explicit Layer(const Byte* key): sk(key) {
        Byte block[64]={};
        std::memcpy(block,sk+32,16);
        SHA256_Init(&prefix);
        SHA256_Update(&prefix,block,sizeof block);
    }
    Node hash(unsigned type, unsigned kp, unsigned a, unsigned b,
              const void* data, size_t len) const {
        Byte addr[22]={}, digest[32];
        addr[0]=Byte(layer);
        for (int i=0; i<8; ++i) addr[8-i]=Byte(tree>>(8*i));
        addr[9]=Byte(type);
        put32(addr+10,kp); put32(addr+14,a); put32(addr+18,b);
        SHA256_CTX ctx=prefix;
        SHA256_Update(&ctx,addr,sizeof addr);
        SHA256_Update(&ctx,data,len);
        SHA256_Final(digest,&ctx);
        Node out; std::memcpy(out.data(),digest,16); return out;
    }
    Node parent(unsigned type, unsigned kp, unsigned height, unsigned index,
                const Node& left, const Node& right) const {
        std::array<Node,2> pair={left,right};
        return hash(type,kp,height,index,pair.data(),32);
    }
};

template<class Leaf,class Parent,class Visit>
static Node walk(unsigned h, unsigned i, const Leaf& leaf, const Parent& parent,
                 const Visit& visit) {
    Node v;
    if (h==0) v=leaf(i);
    else {
        Node left=walk(h-1,2*i,leaf,parent,visit);
        Node right=walk(h-1,2*i+1,leaf,parent,visit);
        v=parent(h,i,left,right);
    }
    visit(h,i,v);
    return v;
}
static Node sign_fors(const Layer& l, unsigned kp, const Byte* digest, Byte* out) {
    std::array<Node,14> roots;
    for (unsigned t=0; t<14; ++t) {
        unsigned digit=0;
        for (unsigned j=0; j<12; ++j) {
            unsigned bit=12*t+j;
            digit=(digit<<1)|((digest[bit/8]>>(7-bit%8))&1);
        }
        unsigned target=(t<<12)+digit;
        Byte* proof=out+t*13*16;
        auto leaf=[&](unsigned i) {
            Node secret=l.hash(6,kp,0,i,l.sk,16);
            if (i==target) std::memcpy(proof,secret.data(),16);
            return l.hash(3,kp,0,i,secret.data(),16);
        };
        auto parent=[&](unsigned h,unsigned i,const Node& a,const Node& b) {
            return l.parent(3,kp,h,i,a,b);
        };
        auto visit=[&](unsigned h,unsigned i,const Node& v) {
            if (h<12 && i==((target>>h)^1U)) std::memcpy(proof+(h+1)*16,v.data(),16);
        };
        roots[t]=walk(12,t,leaf,parent,visit);
    }
    return l.hash(4,kp,0,0,roots.data(),sizeof roots);
}
static std::array<unsigned,35> wots_digits(const Node& msg) {
    std::array<unsigned,35> d={}; unsigned sum=0;
    for (unsigned i=0; i<32; ++i) {
        d[i]=(msg[i/2]>>(i%2==0 ? 4 : 0))&15;
        sum+=15-d[i];
    }
    d[32]=sum>>8; d[33]=(sum>>4)&15; d[34]=sum&15;
    return d;
}
static Node wots_leaf(const Layer& l,unsigned i,const std::array<unsigned,35>& digits,
                      Byte* sig) {
    std::array<Node,35> ends;
    for (unsigned j=0; j<35; ++j) {
        Node v=l.hash(5,i,j,0,l.sk,16);
        for (unsigned s=0; s<=15; ++s) {
            if (sig && s==digits[j]) std::memcpy(sig+16*j,v.data(),16);
            if (s<15) v=l.hash(0,i,j,s,v.data(),16);
        }
        ends[j]=v;
    }
    return l.hash(1,i,0,0,ends.data(),sizeof ends);
}
static Node xmss(const Layer& l,unsigned target,const Node& msg,Byte* out,
                 Byte* export_tree,Fetch fetch,int& used) {
    auto digits=wots_digits(msg);
    Byte* auth=out+35*16;
    auto leaf=[&](unsigned i) { return wots_leaf(l,i,digits,i==target ? out : nullptr); };
    auto parent=[&](unsigned h,unsigned i,const Node& a,const Node& b) {
        return l.parent(2,0,h,i,a,b);
    };
    if (fetch) {
        used=2;
        if (fetch(target,auth)==9*16) {
            Node v=leaf(target);
            for (unsigned h=0; h<9; ++h) {
                Node sib; std::memcpy(sib.data(),auth+16*h,16);
                unsigned i=target>>h;
                v=(i&1) ? parent(h+1,i>>1,sib,v) : parent(h+1,i>>1,v,sib);
            }
            if (std::memcmp(v.data(),l.sk+48,16)==0) { used=1; return v; }
        }
    }
    auto visit=[&](unsigned h,unsigned i,const Node& v) {
        if (h<9 && i==((target>>h)^1U)) std::memcpy(auth+16*h,v.data(),16);
        if (export_tree) {
            unsigned slot=(512U>>h)+i-1;
            std::memcpy(export_tree+16*slot,v.data(),16);
        }
    };
    return walk(9,0,leaf,parent,visit);
}
// Fixed benchmark ABI: sk[64], payment[32], signature[7856], optional tree[16368].
extern "C" int payment(const Byte* sk,const Byte* msg,Byte* out,Byte* table,Fetch fetch) {
    Byte mac_input[50]={}, mac[32], inner[82]={}, mgf[68]={}, digest[32];
    std::memcpy(mac_input,sk+32,16); // deterministic opt_rand = PK.seed
    std::memcpy(mac_input+18,msg,32); // pure mode, empty context
    unsigned mac_len=0;
    if (!HMAC(EVP_sha256(),sk+16,16,mac_input,sizeof mac_input,mac,&mac_len) || mac_len!=32) return -2;
    std::memcpy(out,mac,16);
    std::memcpy(inner,mac,16); std::memcpy(inner+16,sk+32,32);
    std::memcpy(inner+48,mac_input+16,34);
    std::memcpy(mgf,mac,16); std::memcpy(mgf+16,sk+32,16);
    SHA256(inner,sizeof inner,mgf+32);
    SHA256(mgf,sizeof mgf,digest); // first MGF1 block, counter zero
    Layer l(sk);
    l.tree=read_be(digest+21,7)&((uint64_t(1)<<54)-1);
    unsigned target=unsigned(read_be(digest+28,2))&511;
    Node root=sign_fors(l,target,digest,out+16);
    Byte* pos=out+16+14*13*16;
    int used=0;
    for (l.layer=0; l.layer<7; ++l.layer) {
        bool top=l.layer==6;
        root=xmss(l,target,root,pos,top ? table : nullptr,top ? fetch : nullptr,used);
        target=unsigned(l.tree&511); l.tree>>=9; pos+=(35+9)*16;
    }
    if (pos!=out+7856 || std::memcmp(root.data(),sk+48,16)!=0) return -1;
    return used;
}
'''

BYTE = ct.c_ubyte
PTR = ct.POINTER(BYTE)
FETCH = ct.CFUNCTYPE(ct.c_int, ct.c_uint, PTR)
TREE_BYTES = 1023 * 16
SIG_BYTES = 7856


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def host(table, fault=None):
    @FETCH
    def lookup(index, dest):
        if fault == 'offline' or index >= 512:
            return 0
        slot = 512 + index
        path = bytearray()
        for height in range(9):
            offset = ((slot ^ 1) - 1) * 16
            path.extend(table[offset:offset + 16])
            if fault == height:
                path[-1] ^= 1
            slot //= 2
        ct.memmove(dest, bytes(path), len(path))
        return len(path)
    return lookup


def run(lib):
    payment = lib.payment
    payment.argtypes = [ct.c_char_p, ct.c_char_p, PTR, PTR, FETCH]
    payment.restype = ct.c_int
    direct = FETCH()
    mechanisms = [m for m in oqs.get_enabled_sig_mechanisms()
                  if ''.join(ch for ch in m.upper() if ch.isalnum())
                  in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S')]
    require(bool(mechanisms), 'Missing pure SLH-DSA-SHA2-128s signer')
    mech = mechanisms[0]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows, captures, recovery = [], [], []
    prior_tree = None
    for key_index in range(3):
        with oqs.Signature(mech) as stock:
            pk = stock.generate_keypair()
            sk = stock.export_secret_key()
            require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'Unexpected key layout')
            def sign(msg, lookup=direct, export=None):
                require(len(msg) == 32, 'Payment digest length')
                buf = (BYTE * SIG_BYTES)()
                start = time.thread_time_ns()
                status = payment(sk, msg, buf, export, lookup)
                elapsed = time.thread_time_ns() - start
                require(status >= 0, 'Full signature failed enrolled-root check')
                return bytes(buf), status, elapsed
            def message(i):
                return hashlib.sha256(f'Sitoshi/host-path/{key_index}/{i}'.encode()).digest()
            table_buffer = (BYTE * TREE_BYTES)()
            cold_msg = message('export')
            cold_sig, mode, elapsed = sign(cold_msg, export=table_buffer)
            table = bytes(table_buffer)
            require(mode == 0 and table[:16] == pk[16:] and stock.verify(cold_msg, cold_sig, pk), 'Cold export')
            captures.append(elapsed)
            good = host(table)
            for i in range(4):
                msg = message(i)
                order = [0, 1] if (i + key_index) % 2 == 0 else [1, 0]
                pair = {m: sign(msg, good if m else direct) for m in order}
                baseline, bmode, direct_ns = pair[0]
                delegated, dmode, host_ns = pair[1]
                require((bmode, dmode) == (0, 1) and delegated == baseline, 'Paired signing mismatch')
                require(stock.verify(msg, delegated, pk) and not stock.verify(cold_msg, delegated, pk), 'Stock verification')
                rows.append({'key': key_index, 'payment': i, 'order': order, 'direct_ns': direct_ns, 'host_ns': host_ns})
            if key_index == 1:
                faults = [(str(h), host(table, h)) for h in range(9)]
                faults += [('foreign', host(prior_tree)), ('offline', host(table, 'offline'))]
                for label, bad in faults:
                    sig, mode, ns = sign(cold_msg, bad)
                    require(mode == 2 and sig == cold_sig and stock.verify(cold_msg, sig, pk), 'Fallback failed: ' + label)
                    recovery.append({'fault': label, 'full_sign_ns': ns})
            prior_tree = table
    ratios = [r['host_ns'] / r['direct_ns'] for r in rows]
    print(json.dumps({'status': 'PASS', 'mechanism': mech, 'machine': platform.machine(), 'cpu': cpu,
          'liboqs': str(oqs.oqs_version()), 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
          'signature_B': SIG_BYTES, 'host_tree_B': TREE_BYTES, 'host_reply_B': 144,
          'kernel_sha256': hashlib.sha256(KERNEL.encode()).hexdigest(), 'export_full_sign_ns': captures,
          'paired_full_sign_thread_cpu': rows, 'median_host_over_direct': statistics.median(ratios),
          'fallback_full_sign_thread_cpu': recovery,
          'scope': 'Fresh disposable keys. Both timing arms use this deterministic signer. Stock liboqs checks the resulting signatures outside timing. Host lookup is an in-process callback. The host learns the top leaf before signing completes. Device I/O, flash, peak RAM, physical leakage and stock signing speed are unmeasured.'}))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'payment.cpp'
        so = Path(tmp) / 'payment.so'
        src.write_text(KERNEL)
        subprocess.run(['g++', '-std=c++17', '-O3', '-shared', '-fPIC', '-Wno-deprecated-declarations',
                        str(src), '-lcrypto', '-o', str(so)], check=True)
        run(ct.CDLL(str(so)))
