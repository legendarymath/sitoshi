"""Build and test a freestanding Linux x86-64 SLH-DSA-SHA2-128s restore signer.

The worker accepts a 48-byte algorithm seed, an expected 32-byte public key
and a 32-byte payment digest. The caller must authenticate the expected key.
Stdout carries the pure FIPS 205 signature, with an empty context. A receiver
must discard any incomplete frame. Fixtures and the verifier run outside the
worker. This measures a host memory bound, not physical-device leakage.
"""
import hashlib
import hmac
import json
import os
import platform
import resource
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs

ENTRY = r'''
.text
.globl _start
_start:
    mov $9, %eax
    xor %edi, %edi
    mov $12288, %esi
    xor %edx, %edx
    mov $34, %r10d
    mov $-1, %r8
    xor %r9d, %r9d
    syscall
    test %rax, %rax
    js .Lfailure
    lea 4096(%rax), %rdi
    lea 8192(%rax), %r12
    mov $10, %eax
    mov $4096, %esi
    mov $3, %edx
    syscall
    test %rax, %rax
    js .Lfailure
    mov %r12, %rsp
    xor %ebp, %ebp
    call sign_entry
    mov %eax, %edi
    jmp .Lexit
.Lfailure:
    mov $90, %edi
.Lexit:
    mov $60, %eax
    syscall
    ud2
.section .note.GNU-stack,"",@progbits
'''

WORKER = r'''
#include <stdint.h>
#include <stddef.h>
typedef uint8_t B;
typedef uint32_t W;
typedef uint64_t Q;
enum { N=16, FORS_HEIGHT=12, XMSS_HEIGHT=9, WOTS_LEN=35 };

void *memcpy(void *dst, const void *src, size_t n) {
    B *d=dst; const B *s=src;
    for (size_t i=0;i<n;i++) d[i]=s[i];
    return dst;
}
void *memset(void *dst, int value, size_t n) {
    B *d=dst;
    for (size_t i=0;i<n;i++) d[i]=(B)value;
    return dst;
}
static long io(long op, long fd, const void *buf, unsigned n) {
    long result;
    __asm__ volatile("syscall" : "=a"(result) : "a"(op), "D"(fd), "S"(buf), "d"((long)n) : "rcx","r11","memory");
    return result;
}
static int transfer(long op, B *buf, unsigned n) {
    while (n) {
        long used=io(op,op,buf,n); /* read fd 0 or write fd 1 */
        if (used==-4) continue;
        if (used<=0) return 0;
        buf+=used; n-=(unsigned)used;
    }
    return 1;
}
static W load32(const B *p) {
    return (W)p[0]<<24 | (W)p[1]<<16 | (W)p[2]<<8 | p[3];
}
static void store32(B *p,W x) {
    p[0]=x>>24; p[1]=x>>16; p[2]=x>>8; p[3]=x;
}
static void store64(B *p,Q x) { store32(p,x>>32); store32(p+4,(W)x); }
static W rot(W x,unsigned n) { return (x>>n)|(x<<(32-n)); }
static const W initial[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
static const W constants[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
typedef struct { W v[8]; Q count; B block[64]; } Hash;
static void compress(W *v,const B *block) {
    W w[16],a=v[0],b=v[1],c=v[2],d=v[3],e=v[4],f=v[5],g=v[6],h=v[7];
    for (unsigned i=0;i<64;i++) {
        unsigned j=i&15;
        if (i<16) w[j]=load32(block+4*i);
        else {
            W x=w[(i-15)&15],y=w[(i-2)&15];
            w[j]+=(rot(x,7)^rot(x,18)^(x>>3))+w[(i-7)&15]+(rot(y,17)^rot(y,19)^(y>>10));
        }
        W t=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^(~e&g))+constants[i]+w[j];
        W u=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    v[0]+=a; v[1]+=b; v[2]+=c; v[3]+=d; v[4]+=e; v[5]+=f; v[6]+=g; v[7]+=h;
}
static void init(Hash *h) { memcpy(h->v,initial,32); h->count=0; }
static void add(Hash *h,const B *p,unsigned n) {
    while (n) {
        unsigned off=h->count&63, take=64-off;
        if (take>n) take=n;
        memcpy(h->block+off,p,take); p+=take; n-=take; h->count+=take;
        if (off+take==64) compress(h->v,h->block);
    }
}
static void finish(Hash *h,B *out,unsigned bytes) {
    unsigned off=h->count&63;
    h->block[off++]=128;
    if (off>56) { memset(h->block+off,0,64-off); compress(h->v,h->block); off=0; }
    memset(h->block+off,0,56-off); store64(h->block+56,h->count*8); compress(h->v,h->block);
    for (unsigned i=0;i<bytes/4;i++) store32(out+4*i,h->v[i]);
}

typedef struct { B seed[48],expected[32],msg[32]; W prefix[8]; } Job;
/* FIPS 205 SHA2 compressed address. Each call supplies all address fields. */
static void addressed(Hash *h,const Job *j,unsigned layer,Q tree,unsigned type,W pair,W x,W y) {
    B ad[22]; ad[0]=layer; store64(ad+1,tree); ad[9]=type;
    store32(ad+10,pair); store32(ad+14,x); store32(ad+18,y);
    memcpy(h->v,j->prefix,32); h->count=64; add(h,ad,sizeof(ad));
}
static void single(const Job *j,unsigned layer,Q tree,unsigned type,W pair,W x,W y,const B *in,B *out) {
    Hash h; addressed(&h,j,layer,tree,type,pair,x,y); add(&h,in,N); finish(&h,out,N);
}
static void digits(const B *root,B *steps) {
    W checksum=0;
    for (unsigned i=0;i<32;i++) {
        steps[i]=(root[i/2]>>(i%2?0:4))&15; checksum+=15-steps[i];
    }
    steps[32]=checksum>>8; steps[33]=(checksum>>4)&15; steps[34]=checksum&15;
}
/* Emit the selected WOTS chain points while computing the XMSS leaf. */
static int wots(const Job *j,unsigned layer,Q tree,W leaf,const B *steps,B *out) {
    Hash endpoints; B value[N];
    addressed(&endpoints,j,layer,tree,1,leaf,0,0);
    for (W chain=0;chain<WOTS_LEN;chain++) {
        single(j,layer,tree,5,leaf,chain,0,j->seed,value);
        for (W step=0;step<=15;step++) {
            if (steps && step==steps[chain] && !transfer(1,value,N)) return 0;
            if (step<15) single(j,layer,tree,0,leaf,chain,step,value,value);
        }
        add(&endpoints,value,N);
    }
    finish(&endpoints,out,N); return 1;
}
/* Tree nodes have absolute indices within their FORS forest or XMSS tree. */
static int treehash(const Job *j,int forest,unsigned layer,Q tree,W pair,W base,W target,
                    const B *steps,B auth[][N],B *root) {
    B pending[FORS_HEIGHT][N],node[N];
    unsigned height=forest?FORS_HEIGHT:XMSS_HEIGHT;
    for (W leaf=base;leaf<base+(1u<<height);leaf++) {
        if (forest) {
            single(j,layer,tree,6,pair,0,leaf,j->seed,node);
            if (leaf==target && !transfer(1,node,N)) return 0;
            single(j,layer,tree,3,pair,0,leaf,node,node);
        } else if (!wots(j,layer,tree,leaf,leaf==target?steps:0,node)) return 0;
        W index=leaf;
        for (unsigned level=0;;level++) {
            if (level==height) { memcpy(root,node,N); return 1; }
            if (auth && index==((target>>level)^1u)) memcpy(auth[level],node,N);
            if (!(index&1)) { memcpy(pending[level],node,N); break; }
            index>>=1;
            Hash h; addressed(&h,j,layer,tree,forest?3:2,forest?pair:0,level+1,index);
            add(&h,pending[level],N); add(&h,node,N); finish(&h,node,N);
        }
    }
    return 0;
}
static void message_hashes(const Job *j,B *r,B *selection) {
    static const B domain[2]={0,0}, counter[4]={0,0,0,0};
    B pad[64],digest[32]; Hash h;
    memset(pad,0x36,64);
    for (unsigned i=0;i<N;i++) pad[i]^=j->seed[N+i];
    init(&h); add(&h,pad,64); add(&h,j->seed+32,N); add(&h,domain,2); add(&h,j->msg,32); finish(&h,digest,32);
    for (unsigned i=0;i<64;i++) pad[i]^=0x36^0x5c;
    init(&h); add(&h,pad,64); add(&h,digest,32); finish(&h,r,N);
    init(&h); add(&h,r,N); add(&h,j->expected,32); add(&h,domain,2); add(&h,j->msg,32); finish(&h,digest,32);
    init(&h); add(&h,r,N); add(&h,j->seed+32,N); add(&h,digest,32); add(&h,counter,4); finish(&h,selection,32);
}
int sign_entry(void) {
    Job j; B root[N],auth[FORS_HEIGHT][N],steps[WOTS_LEN],r[N],select[32],pad[64]={0};
    if (!transfer(0,j.seed,48) || !transfer(0,j.expected,32) || !transfer(0,j.msg,32)) return 2;
    memcpy(pad,j.seed+32,N); memcpy(j.prefix,initial,32); compress(j.prefix,pad);
    if (!treehash(&j,0,6,0,0,0,UINT32_MAX,0,0,root)) return 3;
    unsigned diff=0;
    for (unsigned i=0;i<N;i++) diff|=(root[i]^j.expected[N+i])|(j.seed[32+i]^j.expected[i]);
    if (diff) return 4;
    message_hashes(&j,r,select);
    if (!transfer(1,r,N)) return 5;
    Q tree=0;
    for (unsigned i=21;i<28;i++) tree=(tree<<8)|select[i];
    tree&=((Q)1<<54)-1;
    W leaf=(((W)select[28]<<8)|select[29])&511;
    Hash tops; addressed(&tops,&j,0,tree,4,leaf,0,0);
    for (W t=0;t<14;t++) {
        W index=0;
        for (unsigned k=0;k<FORS_HEIGHT;k++) {
            unsigned bit=t*FORS_HEIGHT+k;
            index=(index<<1)|((select[bit/8]>>(7-bit%8))&1);
        }
        W base=t<<FORS_HEIGHT;
        if (!treehash(&j,1,0,tree,leaf,base,base+index,0,auth,root)) return 5;
        if (!transfer(1,(B *)auth,FORS_HEIGHT*N)) return 5;
        add(&tops,root,N);
    }
    finish(&tops,root,N);
    for (unsigned layer=0;layer<7;layer++) {
        digits(root,steps);
        if (!treehash(&j,0,layer,tree,0,0,leaf,steps,auth,root)) return 5;
        if (!transfer(1,(B *)auth,XMSS_HEIGHT*N)) return 5;
        leaf=tree&511; tree>>=9;
    }
    for (unsigned i=0;i<N;i++) if (root[i]!=j.expected[N+i]) return 6;
    return 0;
}
'''


def build(directory):
    (directory / 'entry.S').write_text(ENTRY)
    (directory / 'sign.c').write_text(WORKER)
    binary = directory / 'sign'
    subprocess.run(['gcc', '-std=c11', '-O2', '-ffreestanding', '-fno-builtin',
                    '-fno-tree-loop-distribute-patterns', '-fno-stack-protector',
                    '-fno-pie', '-no-pie', '-mno-red-zone', '-nostdlib', '-static',
                    '-Wl,-e,_start,-z,noexecstack,--build-id=none', 'entry.S',
                    'sign.c', '-o', str(binary)], cwd=directory, check=True)
    assert not subprocess.check_output(['nm', '-u', binary]).strip()
    headers = subprocess.check_output(['readelf', '-lW', binary], text=True)
    segments = [line.split() for line in headers.splitlines() if line.lstrip().startswith('LOAD ')]
    assert segments and all('W' not in ''.join(s[6:-1]) for s in segments if int(s[5], 16))
    return binary


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def changed(value):
    return bytes([value[0] ^ 1]) + value[1:]


def main():
    assert platform.system() == 'Linux' and platform.machine() == 'x86_64'
    assert os.sysconf('SC_PAGE_SIZE') == 4096
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    mechanism = 'SLH_DSA_PURE_SHA2_128S'
    rows = []
    with tempfile.TemporaryDirectory() as temporary, oqs.Signature(mechanism) as oracle:
        binary = build(Path(temporary))
        assert subprocess.run([binary], input=b'', capture_output=True).returncode == 2
        for index in range(2):
            public = oracle.generate_keypair()
            secret = oracle.export_secret_key()
            assert len(secret) == 64 and public == secret[32:]
            seed = secret[:48]
            payment = hashlib.sha256(f'Sitoshi/one-page/payment/{index}'.encode()).digest()
            frame = seed + public + payment
            previous = None
            timings = []
            for _ in range(2):
                start = child_cpu()
                result = subprocess.run([binary], input=frame, capture_output=True, timeout=120)
                timings.append(round((child_cpu() - start) * 1000, 3))
                assert result.returncode == 0, ('signer exit', result.returncode)
                signature = result.stdout
                assert len(signature) == 7856 and oracle.verify(payment, signature, public)
                expected_r = hmac.digest(seed[16:32], public[:16] + bytes(2) + payment, 'sha256')[:16]
                assert signature[:16] == expected_r
                assert previous is None or previous == signature
                previous = signature
            assert not oracle.verify(changed(payment), signature, public)
            assert not oracle.verify(payment, changed(signature), public)
            assert not oracle.verify(payment, signature[:-1], public)
            for wrong_pin in (changed(public), public[:16] + changed(public[16:])):
                rejected = subprocess.run([binary], input=seed + wrong_pin + payment,
                                          capture_output=True, timeout=120)
                assert rejected.returncode == 4 and rejected.stdout == b''
            rows.append({'fixture': index, 'restore_sign_child_cpu_ms': timings,
                         'signature_B': len(signature), 'wrong_pins_rejected_before_output': 2})
    print(json.dumps({'status': 'PASS', 'mechanism': mechanism, 'liboqs': oqs.oqs_version(),
                      'cpu': core, 'writable_worker_page_B': 4096, 'writable_ELF_load_segments': 0,
                      'median_restore_sign_child_cpu_ms': statistics.median(
                          t for row in rows for t in row['restore_sign_child_cpu_ms']),
                      'rows': rows, 'scope': 'Fresh Linux process per signature. CPU includes startup, seed-to-root reconstruction, public-key comparison, deterministic signing and pipe writes. The only mutable algorithm storage is the guarded page. Kernel pipe storage, read-only code, receiver, stock verifier and unused Linux startup stack are outside this bound. Two synthetic keys. Physical RAM, power leakage and production signer suitability remain unmeasured.'}))


if __name__ == '__main__':
    main()
