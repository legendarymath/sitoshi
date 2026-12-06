"""Measure retaining the SLH-DSA upper authentication path in a one-page Linux worker.

Run on x86-64 Linux with gcc, readelf and the council's liboqs-python. The two
modes share an executable. Mode 0 discards the path; mode 1 collects it while
checking the funded key. Only synthetic stock-generated keys enter the worker.
"""
import hashlib
import hmac
import json
import os
import platform
import re
import resource
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs


WORKER = r'''
#include <stdint.h>
#include <stddef.h>
typedef uint8_t Byte;
typedef uint32_t U32;
typedef uint64_t U64;
typedef Byte Node[16];

/* No CRT or writable ELF data. Establish the guarded stack before entering C. */
__asm__(".text\n.global _start\n_start:\n"
        "xor %edi,%edi\nmov $12288,%esi\nxor %edx,%edx\nmov $34,%r10d\n"
        "mov $-1,%r8\nxor %r9d,%r9d\nmov $9,%eax\nsyscall\ntest %rax,%rax\njs 1f\n"
        "lea 4096(%rax),%rdi\nmov $4096,%esi\nmov $3,%edx\nmov $10,%eax\nsyscall\n"
        "test %rax,%rax\njs 1f\nlea 4096(%rdi),%rsp\nxor %ebp,%ebp\ncall worker\n"
        "mov %eax,%edi\njmp 2f\n1: mov $70,%edi\n2: mov $60,%eax\nsyscall\nud2\n");

static long sys3(long nr, long fd, const void *buf, size_t size) {
    long result;
    __asm__ volatile("syscall" : "=a"(result) : "0"(nr), "D"(fd), "S"(buf), "d"(size) : "rcx", "r11", "memory");
    return result;
}
static int transfer(long nr, long fd, const Byte *buf, size_t size) {
    while (size) {
        long n = sys3(nr, fd, buf, size);
        if (n == -4) continue;
        if (n <= 0) return 0;
        buf += n;
        size -= (size_t)n;
    }
    return 1;
}
static void emit(const void *buf, size_t size) {
    if (!transfer(1, 1, buf, size)) { sys3(60, 74, 0, 0); __builtin_unreachable(); }
}
static void copy(Byte *dst, const Byte *src, size_t size) {
    for (size_t i = 0; i < size; ++i) dst[i] = src[i];
}
static void be32(Byte *out, U32 x) {
    for (int i = 3; i >= 0; --i) { out[i] = (Byte)x; x >>= 8; }
}
static void be64(Byte *out, U64 x) {
    be32(out, (U32)(x >> 32)); be32(out + 4, (U32)x);
}
static U32 read32(const Byte *p) {
    return (U32)p[0]<<24 | (U32)p[1]<<16 | (U32)p[2]<<8 | p[3];
}
static U32 rot(U32 x, unsigned n) { return (x >> n) | (x << (32-n)); }
static const U32 K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
typedef struct { U32 s[8]; U64 count; Byte block[64]; } Hash;
static void compress(Hash *s) {
    U32 w[16];
    U32 a=s->s[0], b=s->s[1], c=s->s[2], d=s->s[3];
    U32 e=s->s[4], f=s->s[5], g=s->s[6], h=s->s[7];
    for (unsigned i=0; i<64; ++i) {
        unsigned j=i&15;
        if (i<16) w[j]=read32(s->block+4*i);
        else {
            U32 x=w[(j+1)&15], y=w[(j+14)&15];
            w[j]+=(rot(x,7)^rot(x,18)^(x>>3))+w[(j+9)&15]+(rot(y,17)^rot(y,19)^(y>>10));
        }
        U32 t=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^(~e&g))+K[i]+w[j];
        U32 u=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    s->s[0]+=a; s->s[1]+=b; s->s[2]+=c; s->s[3]+=d;
    s->s[4]+=e; s->s[5]+=f; s->s[6]+=g; s->s[7]+=h;
}
static void init(Hash *s) {
    static const U32 iv[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    for (unsigned i=0;i<8;++i) s->s[i]=iv[i];
    s->count=0;
}
static void add(Hash *s,const Byte *p,size_t n) {
    while (n) {
        unsigned used=s->count&63, take=64-used;
        if (take>n) take=(unsigned)n;
        copy(s->block+used,p,take); s->count+=take; p+=take; n-=take;
        if (used+take==64) compress(s);
    }
}
static void finish(Hash *s,Byte *out,unsigned bytes) {
    unsigned used=s->count&63;
    s->block[used++]=0x80;
    if (used>56) { while(used<64) s->block[used++]=0; compress(s); used=0; }
    while(used<56) s->block[used++]=0;
    be64(s->block+56,s->count*8); compress(s);
    for(unsigned i=0;i<bytes/4;++i) be32(out+4*i,s->s[i]);
}

typedef struct {
    Hash prefix;
    Byte seed[48], pin[32], message[34];
    U32 upper_leaves;
} State;
typedef struct { unsigned layer; U64 tree; unsigned key; } Location;
static void begin(Hash *s,const State *st,Location loc,unsigned type,unsigned word1,unsigned word2) {
    Byte addr[22];
    addr[0]=(Byte)loc.layer; be64(addr+1,loc.tree); addr[9]=(Byte)type;
    be32(addr+10,loc.key); be32(addr+14,word1); be32(addr+18,word2);
    *s=st->prefix; add(s,addr,sizeof(addr));
}
static void tweak(const State *st,Location loc,unsigned type,unsigned a,unsigned b,const Byte *left,const Byte *right,Node out) {
    Hash s; begin(&s,st,loc,type,a,b); add(&s,left,16);
    if(right) add(&s,right,16);
    finish(&s,out,16);
}
static void message_indices(const State *st,Node randomizer,Byte digest[32]) {
    Byte pad[64], inner[32]; Hash s;
    for(unsigned i=0;i<64;++i) pad[i]=0x36^(i<16 ? st->seed[16+i] : 0);
    init(&s); add(&s,pad,64); add(&s,st->seed+32,16); add(&s,st->message,34); finish(&s,inner,32);
    for(unsigned i=0;i<64;++i) pad[i]^=0x36^0x5c;
    init(&s); add(&s,pad,64); add(&s,inner,32); finish(&s,randomizer,16);
    init(&s); add(&s,randomizer,16); add(&s,st->pin,32); add(&s,st->message,34); finish(&s,inner,32);
    static const Byte zero[4]={0};
    init(&s); add(&s,randomizer,16); add(&s,st->seed+32,16); add(&s,inner,32); add(&s,zero,4); finish(&s,digest,32);
}
static void chain_digits(const Node msg,Byte digits[35]) {
    unsigned sum=0;
    for(unsigned i=0;i<32;++i) {
        digits[i]=(msg[i/2]>>(i%2 ? 0 : 4))&15; sum+=15-digits[i];
    }
    digits[32]=sum>>8; digits[33]=(sum>>4)&15; digits[34]=sum&15;
}
/* With digits, stream a WOTS signature. With out, also compute its leaf. */
static void wots(const State *st,Location loc,const Byte *digits,Byte *out) {
    Hash pk; Node x;
    if(out) begin(&pk,st,loc,1,0,0);
    for(unsigned i=0;i<35;++i) {
        tweak(st,loc,5,i,0,st->seed,0,x);
        unsigned end=out ? 15 : digits[i];
        for(unsigned j=0;;++j) {
            if(digits && j==digits[i]) emit(x,16);
            if(j==end) break;
            tweak(st,loc,0,i,j,x,0,x);
        }
        if(out) add(&pk,x,16);
    }
    if(out) finish(&pk,out,16);
}
/* start is aligned to 2^height. A captured path belongs to this full XMSS tree. */
static void subtree(State *st,Location loc,int fors,unsigned start,unsigned height,unsigned target,Node *capture,Node out) {
    Node left[13], x;
    for(unsigned pos=start;pos<start+(1u<<height);++pos) {
        if(fors) {
            tweak(st,loc,6,0,pos,st->seed,0,x); tweak(st,loc,3,0,pos,x,0,x);
        } else {
            Location leaf=loc; leaf.key=pos; wots(st,leaf,0,x);
            if(loc.layer==6) ++st->upper_leaves;
        }
        unsigned index=pos;
        for(unsigned h=0;;++h) {
            if(capture && h<height && index==((target>>h)^1u)) copy(capture[h],x,16);
            if(h==height) { copy(out,x,16); break; }
            if(!(index&1)) { copy(left[h],x,16); break; }
            index>>=1; tweak(st,loc,fors ? 3 : 2,h+1,index,left[h],x,x);
        }
    }
}
/* Emit the ordinary path in leaf-to-root order; reconstruct its root in x. */
static void siblings(State *st,Location loc,int fors,unsigned index,unsigned height,Node x) {
    Node other;
    for(unsigned h=0;h<height;++h) {
        unsigned sibling=((index>>h)^1u)<<h;
        subtree(st,loc,fors,sibling,h,0,0,other); emit(other,16);
        if((index>>h)&1) tweak(st,loc,fors ? 3 : 2,h+1,index>>(h+1),other,x,x);
        else tweak(st,loc,fors ? 3 : 2,h+1,index>>(h+1),x,other,x);
    }
}
static void sign_fors(State *st,Location loc,const Byte *md,Node root) {
    Hash pk; Node x;
    begin(&pk,st,loc,4,0,0);
    for(unsigned i=0;i<14;++i) {
        unsigned offset=3*(i/2);
        unsigned digit=(i&1) ? ((md[offset+1]&15u)<<8)|md[offset+2] : ((unsigned)md[offset]<<4)|(md[offset+1]>>4);
        unsigned index=(i<<12)|digit;
        tweak(st,loc,6,0,index,st->seed,0,x); emit(x,16);
        tweak(st,loc,3,0,index,x,0,x); siblings(st,loc,1,index,12,x); add(&pk,x,16);
    }
    finish(&pk,root,16);
}
int worker(void) {
    State st; Byte mode, digest[32], digits[35]; Node r, root, path[9];
    if(!transfer(0,0,&mode,1) || mode>1 || !transfer(0,0,st.seed,48) || !transfer(0,0,st.pin,32) || !transfer(0,0,st.message+2,32)) return 64;
    st.message[0]=0; st.message[1]=0; st.upper_leaves=0;
    static const Byte zeros[48]={0};
    init(&st.prefix); add(&st.prefix,st.seed+32,16); add(&st.prefix,zeros,48);
    message_indices(&st,r,digest);
    U64 tree=0;
    for(unsigned i=21;i<28;++i) tree=(tree<<8)|digest[i];
    tree&=(((U64)1<<54)-1);
    unsigned leaf=((unsigned)digest[28]<<8|digest[29])&511, top=(unsigned)(tree>>45);
    Location upper={6,0,0};
    subtree(&st,upper,0,0,9,top,mode ? path : 0,root);
    unsigned mismatch=0;
    for(unsigned i=0;i<16;++i) mismatch|=(st.pin[i]^st.seed[32+i])|(st.pin[16+i]^root[i]);
    if(mismatch) return 23;
    emit(r,16);
    Location loc={0,tree,leaf}; sign_fors(&st,loc,digest,root);
    for(unsigned layer=0;layer<7;++layer) {
        loc=(Location){layer,tree,leaf}; chain_digits(root,digits);
        wots(&st,loc,digits,layer<6 ? root : 0);
        loc.key=0;
        if(layer<6) siblings(&st,loc,0,leaf,9,root);
        else if(mode) emit(path,sizeof(path));
        else {
            Node sibling;
            for(unsigned h=0;h<9;++h) {
                subtree(&st,loc,0,((leaf>>h)^1u)<<h,h,0,0,sibling); emit(sibling,16);
            }
        }
        leaf=(unsigned)tree&511; tree>>=9;
    }
    Byte counters[8]; be32(counters,top); be32(counters+4,st.upper_leaves);
    return transfer(1,2,counters,sizeof(counters)) ? 0 : 74;
}
'''


def payment_at(seed, pk, target):
    for nonce in range(100_000):
        msg = hashlib.sha256(b'Sitoshi retained-path fixture' + nonce.to_bytes(4, 'big')).digest()
        framed = bytes(2) + msg
        r = hmac.digest(seed[16:32], pk[:16] + framed, 'sha256')[:16]
        inner = hashlib.sha256(r + pk + framed).digest()
        md = hashlib.sha256(r + pk[:16] + inner + bytes(4)).digest()
        if (int.from_bytes(md[21:28], 'big') >> 45) & 511 == target:
            return msg, r
    raise RuntimeError('fixture search exhausted')


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def run_worker(binary, mode, seed, pk, msg):
    before = child_cpu()
    run = subprocess.run([binary], input=bytes([mode]) + seed + pk + msg,
                         capture_output=True, timeout=120, check=False)
    return run, 1000 * (child_cpu() - before)


def changed(data, index):
    out = bytearray(data)
    out[index] ^= 1
    return bytes(out)


def measure(binary, mechanism):
    rows = []
    for key_number, targets in enumerate(((0, 341), (170, 511))):
        with oqs.Signature(mechanism) as signer:
            pk = bytes(signer.generate_keypair())
            sk = bytes(signer.export_secret_key())
            assert len(pk) == 32 and len(sk) == 64 and sk[32:] == pk
            seed = sk[:48]
            for target in targets:
                msg, expected_r = payment_at(seed, pk, target)
                order = (0, 1) if len(rows) % 2 == 0 else (1, 0)
                sigs, timings, counts = {}, {}, {}
                for mode in order:
                    run, elapsed = run_worker(binary, mode, seed, pk, msg)
                    assert run.returncode == 0, (target, mode, run.returncode)
                    assert len(run.stderr) == 8 and int.from_bytes(run.stderr[:4], 'big') == target
                    counts[mode] = int.from_bytes(run.stderr[4:], 'big')
                    assert counts[mode] == (512 if mode else 1023)
                    sig = run.stdout
                    assert len(sig) == 7856 and sig[:16] == expected_r and signer.verify(msg, sig, pk)
                    assert not signer.verify(changed(msg, 0), sig, pk)
                    assert not signer.verify(msg, changed(sig, -1), pk)
                    sigs[mode], timings[mode] = sig, elapsed
                assert sigs[0] == sigs[1]
                # Exercise both independently supplied pin fields, for both modes.
                for mode in order:
                    for index in (0, 16):
                        bad, _ = run_worker(binary, mode, seed, changed(pk, index), msg)
                        assert (bad.returncode, bad.stdout, bad.stderr) == (23, b'', b'')
                rows.append(dict(key=key_number, upper_leaf=target, first_mode=order[0],
                                 discard_cpu_ms=timings[0], retain_cpu_ms=timings[1],
                                 paired_saved_cpu_ms=timings[0]-timings[1],
                                 discard_upper_leaves=counts[0], retain_upper_leaves=counts[1],
                                 signature_B=len(sigs[0]), wrong_pin_rejections=4))
    return rows


def main():
    if not __debug__:
        raise RuntimeError('run without Python optimization so acceptance checks execute')
    if platform.system() != 'Linux' or platform.machine() != 'x86_64' or os.sysconf('SC_PAGE_SIZE') != 4096:
        raise RuntimeError('requires x86-64 Linux with 4096-byte pages')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    mechanism = 'SLH_DSA_PURE_SHA2_128S'
    assert mechanism in oqs.get_enabled_sig_mechanisms()
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'worker.c'
        binary = Path(tmp) / 'worker'
        source.write_text(WORKER, encoding='ascii')
        subprocess.run(['gcc', '-std=gnu11', '-O2', '-ffreestanding', '-fno-builtin',
                        '-fno-stack-protector', '-fno-pie', '-no-pie', '-static', '-nostdlib',
                        '-Wl,-e,_start', '-Wl,-z,noexecstack', str(source), '-o', str(binary)], check=True)
        elf = subprocess.check_output(['readelf', '-lW', binary], text=True)
        loads = [line.split() for line in elf.splitlines() if line.lstrip().startswith('LOAD ')]
        assert loads and all('W' not in ''.join(row[6:-1]) for row in loads)
        assert not re.search(r'^\s*(INTERP|DYNAMIC)\s', elf, re.MULTILINE)
        rows = measure(binary, mechanism)
    print(json.dumps(dict(status='PASS', mechanism=mechanism, liboqs=oqs.oqs_version(),
                          cpu=cpu, writable_worker_page_B=4096, writable_ELF_loads=0,
                          retained_authentication_path_B=144, rows=rows,
                          median_paired_saved_cpu_ms=statistics.median(r['paired_saved_cpu_ms'] for r in rows),
                          scope='Matched native scalar SHA-256 worker, two synthetic stock-generated keys, four chosen leaf positions. Child CPU includes process startup and pipe writes. Page covers mutable algorithm state and active stack. Kernel buffers, inactive startup stack, read-only code and the external verifier are excluded. Physical signer RAM, timing leakage and device latency are unmeasured.')))


if __name__ == '__main__':
    main()
