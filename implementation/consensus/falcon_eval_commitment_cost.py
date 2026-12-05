"""Measure two Falcon key commitments on identical real first-disclosure inputs.

The proposed digest hashes 0xe1 followed by 512 unsigned 14-bit evaluations in
MSB-first order. Slot j is h(psi**(2*j+1)) mod 12289. psi is the smallest
positive residue of order 1024. The coefficient digest hashes the standard
897-byte Falcon public key. The two hash domains have different first bytes.

The experimental recovery operand is 0xd1, a byte-aligned signed s1 stream,
then one big-endian uint16 per zero of NTT(s2), in increasing slot order.
The signed stream uses Falcon's sign/low-seven/unary encoding. Its bound for
s1 is the centered field range. The signature is ordinary Falcon-padded-512.
This is a candidate future-leaf operand. R6.21 specifies FD-1 for 0xc2.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon_eval_commitment_cost.json'
Q, N = 12289, 512
PSI = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)
ROOTS = [pow(PSI, 2*j + 1, Q) for j in range(N)]
SCHEME = 'Falcon-padded-512'
MODES = ('standard', 'coefficient_recovery', 'evaluation_recovery')
KEYS, REPEATS = 48, 4
U8 = ct.c_ubyte

C = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdlib.h>
#include <openssl/sha.h>
#include <openssl/evp.h>
#define Q 12289u
#define N 512

typedef struct {
    uint8_t msg[32], sig[666], pk[897], coeff[32], eval[32], op[4096];
    uint16_t oplen;
} Record;
typedef int (*Stock)(const void *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
static uint16_t rev[N], tw[2][N], twist[N], untwist[N], recip[Q];
static unsigned mul(unsigned x, unsigned y) { return x*y%Q; }
static unsigned power(unsigned x, unsigned k) {
    unsigned r=1;
    for (; k; k >>= 1, x=mul(x,x)) if (k&1) r=mul(r,x);
    return r;
}
int init_tables(unsigned psi) {
    if (power(psi,N)!=Q-1) return 0;
    unsigned omega=mul(psi,psi), inv_n=power(N,Q-2);
    for (unsigned j=0; j<N; ++j) {
        unsigned v=j, r=0;
        for (int k=0; k<9; ++k, v>>=1) r=(r<<1)|(v&1);
        rev[j]=r;
        twist[j]=power(psi,j);
        untwist[j]=mul(inv_n,power(psi,(1024-j)%1024));
        tw[0][j]=power(omega,j);
        tw[1][j]=power(omega,(N-j)%N);
    }
    for (unsigned j=1; j<Q; ++j) recip[j]=power(j,Q-2);
    return 1;
}
static void ntt(uint16_t a[N], int inverse) {
    if (!inverse) for (int i=0; i<N; ++i) a[i]=mul(a[i],twist[i]);
    for (int i=0; i<N; ++i) if (i<rev[i]) {
        uint16_t t=a[i]; a[i]=a[rev[i]]; a[rev[i]]=t;
    }
    for (int width=2; width<=N; width*=2) {
        int half=width/2, step=N/width;
        for (int i=0; i<N; i+=width) for (int j=0; j<half; ++j) {
            unsigned u=a[i+j], v=mul(a[i+j+half],tw[inverse][j*step]);
            unsigned sum=u+v, diff=u+Q-v;
            a[i+j]=sum>=Q ? sum-Q : sum;
            a[i+j+half]=diff>=Q ? diff-Q : diff;
        }
    }
    if (inverse) for (int i=0; i<N; ++i) a[i]=mul(a[i],untwist[i]);
}
typedef struct { const uint8_t *src; size_t size,pos; unsigned acc,bits; } Reader;
static int take(Reader *r, unsigned n) {
    if (r->bits<n) {
        if (r->pos==r->size) return -1;
        r->acc=(r->acc<<8)|r->src[r->pos++]; r->bits+=8;
    }
    r->bits-=n;
    int value=(int)(r->acc>>r->bits);
    r->acc &= (1u<<r->bits)-1;
    return value;
}
static int unpack(const uint8_t *src,size_t len,int bound,int16_t out[N]) {
    Reader r={src,len,0,0,0};
    for (int i=0; i<N; ++i) {
        int low=take(&r,8);
        if (low<0) return -1;
        int mag=low&127, bit;
        while ((bit=take(&r,1))==0) { mag+=128; if (mag>bound) return -1; }
        if (bit<0 || ((low&128) && !mag)) return -1;
        out[i]=(low&128) ? -mag : mag;
    }
    return r.acc ? -1 : (int)r.pos;
}
static void key_digest(uint8_t tag,const uint16_t a[N],uint8_t digest[32]) {
    uint8_t key[897]; size_t pos=1; unsigned acc=0, bits=0;
    key[0]=tag;
    for (int i=0; i<N; ++i) {
        acc=(acc<<14)|a[i]; bits+=14;
        while (bits>=8) { bits-=8; key[pos++]=(uint8_t)(acc>>bits); }
        acc &= (1u<<bits)-1;
    }
    SHA256(key,sizeof(key),digest);
}
/* Repeat with a longer XOF prefix if rejection sampling exhausts this one. */
static int point(const Record *r,uint16_t out[N]) {
    uint8_t local[1280], input[72]; size_t len=sizeof(local);
    memcpy(input,r->sig+1,40); memcpy(input+40,r->msg,32);
    for (;;) {
        uint8_t *buf=len==sizeof(local) ? local : malloc(len);
        if (!buf) return 0;
        EVP_MD_CTX *ctx=EVP_MD_CTX_new();
        int ok=ctx && EVP_DigestInit_ex(ctx,EVP_shake256(),NULL)==1 &&
            EVP_DigestUpdate(ctx,input,sizeof(input))==1 && EVP_DigestFinalXOF(ctx,buf,len)==1;
        EVP_MD_CTX_free(ctx);
        int n=0;
        if (ok) for (size_t i=0; i<len && n<N; i+=2) {
            unsigned v=((unsigned)buf[i]<<8)|buf[i+1];
            if (v<5*Q) out[n++]=v%Q;
        }
        if (buf!=local) free(buf);
        if (!ok || n==N) return ok;
        if (len>SIZE_MAX/2) return 0;
        len*=2;
    }
}
static int divide_slots(uint16_t a[N],const uint16_t b[N],const uint8_t *tail,size_t len) {
    for (int i=0; i<N; ++i) {
        if (b[i]) { a[i]=mul(a[i],recip[b[i]]); continue; }
        if (a[i] || len<2) return 0;
        unsigned v=((unsigned)tail[0]<<8)|tail[1];
        if (v>=Q) return 0;
        a[i]=v; tail+=2; len-=2;
    }
    return len==0;
}
int correction_test(void) {
    uint16_t a[N]={0}, b[N]; uint8_t tail[]={0,7,48,0};
    for (int i=0; i<N; ++i) b[i]=1;
    b[0]=b[N-1]=0;
    if (!divide_slots(a,b,tail,4) || a[0]!=7 || a[N-1]!=Q-1) return 0;
    if (divide_slots(a,b,tail,4)) return 0;
    memset(a,0,sizeof(a)); if (divide_slots(a,b,tail,3)) return 0;
    memset(a,0,sizeof(a)); tail[3]=1; return !divide_slots(a,b,tail,4);
}
static int verify(const Record *r,int mode,const void *alg,Stock stock) {
    uint8_t digest[32];
    if (mode==0) {
        SHA256(r->pk,sizeof(r->pk),digest);
        return !memcmp(digest,r->coeff,32) && stock(alg,r->msg,32,r->sig,666,r->pk)==0;
    }
    if ((mode!=1 && mode!=2) || r->sig[0]!=0x39 || r->oplen<1 ||
            r->oplen>sizeof(r->op) || r->op[0]!=0xd1) return 0;
    int16_t s1[N],s2[N]; uint16_t a[N],b[N];
    int n2=unpack(r->sig+41,625,2047,s2);
    if (n2<0) return 0;
    for (int i=41+n2; i<666; ++i) if (r->sig[i]) return 0;
    int n1=unpack(r->op+1,r->oplen-1,6144,s1);
    if (n1<0) return 0;
    uint64_t norm=0;
    for (int i=0; i<N; ++i) norm+=(uint64_t)(s1[i]*s1[i]+s2[i]*s2[i]);
    if (norm>34034726 || !point(r,a)) return 0;
    for (int i=0; i<N; ++i) {
        a[i]=((int)a[i]+(int)Q-s1[i])%Q;
        b[i]=(s2[i]+(int)Q)%Q;
    }
    ntt(a,0); ntt(b,0);
    if (!divide_slots(a,b,r->op+1+n1,r->oplen-1-n1)) return 0;
    if (mode==1) ntt(a,1);
    key_digest(mode==1 ? 0x09 : 0xe1,a,digest);
    return !memcmp(digest,mode==1 ? r->coeff : r->eval,32);
}
size_t record_size(void) { return sizeof(Record); }
int batch(const Record *rows,int n,int repeats,int mode,const void *alg,Stock stock) {
    int accepted=0;
    for (int k=0; k<repeats; ++k) for (int i=0; i<n; ++i)
        accepted+=verify(rows+i,mode,alg,stock);
    return accepted;
}
'''

SIZES = {'msg':32, 'sig':666, 'pk':897, 'coeff':32, 'eval':32, 'op':4096}
class Record(ct.Structure):
    _fields_ = [(k, U8*v) for k,v in SIZES.items()] + [('oplen', ct.c_uint16)]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def pack14(values):
    return int(''.join(format(v, '014b') for v in values), 2).to_bytes(896, 'big')


def decode_signature(sig):
    require(len(sig)==666 and sig[0]==0x39, 'signature format')
    bits = ''.join(format(b, '08b') for b in sig[41:])
    pos, values = 0, []
    for _ in range(N):
        sign = bits[pos] == '1'
        low = int(bits[pos+1:pos+8], 2)
        end = bits.index('1', pos+8)
        mag = low + 128*(end-pos-8)
        require(mag<=2047 and (mag or not sign), 'signature coefficient')
        values.append(-mag if sign else mag)
        pos = end+1
    require('1' not in bits[pos:], 'signature padding')
    return values


def encode_short(values):
    parts = []
    for v in values:
        mag = abs(v)
        parts.append(format((128 if v<0 else 0) | (mag%128), '08b') + '0'*(mag//128) + '1')
    bits = ''.join(parts)
    bits += '0'*(-len(bits)%8)
    return int(bits, 2).to_bytes(len(bits)//8, 'big')


def evaluate(poly, x):
    acc = 0
    for v in reversed(poly):
        acc = (acc*x + v) % Q
    return acc


def hash_point(nonce, msg):
    size = 1280
    while True:
        data = hashlib.shake_256(nonce+msg).digest(size)
        words = (int.from_bytes(data[i:i+2], 'big') for i in range(0,size,2))
        values = list(itertools.islice((x%Q for x in words if x<5*Q), N))
        if len(values)==N:
            return values
        size *= 2


def fixture(pk, msg, sig):
    require(len(pk)==897 and pk[0]==9 and len(msg)==32, 'public key or digest format')
    packed = int.from_bytes(pk[1:], 'big')
    h = [(packed >> (14*(N-1-j))) & 16383 for j in range(N)]
    require(max(h)<Q and pack14(h)==pk[1:], 'public key coefficient')
    s2 = decode_signature(sig)
    # Schoolbook negacyclic multiplication, independent of the C verifier NTT.
    prod = [0]*(2*N)
    for i,x in enumerate(h):
        for j,y in enumerate(s2):
            prod[i+j] += x*y
    point = hash_point(sig[1:41],msg)
    s1 = [(c-prod[i]+prod[i+N]+Q//2)%Q-Q//2 for i,c in enumerate(point)]
    require(sum(x*x+y*y for x,y in zip(s1,s2))<=34034726, 'Falcon norm')
    evaluations = [evaluate(h,x) for x in ROOTS]
    missing = [j for j,x in enumerate(ROOTS) if evaluate(s2,x)==0]
    tail = b''.join(evaluations[j].to_bytes(2,'big') for j in missing)
    operand = bytes([0xd1])+encode_short(s1)+tail
    return {'msg':msg.hex(), 'sig':sig.hex(), 'pk':pk.hex(), 'op':operand.hex(),
            'coeff':hashlib.sha256(pk).hexdigest(),
            'eval':hashlib.sha256(bytes([0xe1])+pack14(evaluations)).hexdigest(),
            'zero_slots':missing}


def make_fixtures():
    rows = []
    with oqs.Signature(SCHEME) as signer:
        for i in range(KEYS):
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Sitoshi Falcon eval commitment v1'+i.to_bytes(4,'big')).digest()
            sig = signer.sign(msg)
            require(signer.verify(msg,sig,pk), 'stock signing control')
            rows.append(fixture(pk,msg,sig))
    return rows


def as_native(rows):
    records = (Record*len(rows))()
    for dst,src in zip(records,rows):
        for name,limit in SIZES.items():
            value = bytes.fromhex(src[name])
            require((0<len(value)<=limit) if name=='op' else len(value)==limit, name)
            getattr(dst,name)[:len(value)] = value
        dst.oplen = len(bytes.fromhex(src['op']))
    return records


def native_library(folder):
    src, so = folder/'check.c', folder/'check.so'
    src.write_text(C,encoding='utf-8')
    cmd = ['cc','-O3','-std=c11','-fPIC','-shared',str(src),'-lcrypto','-o',str(so)]
    subprocess.run(cmd,check=True)
    lib = ct.CDLL(str(so))
    lib.record_size.restype = ct.c_size_t
    require(lib.record_size()==ct.sizeof(Record), 'C/Python layout')
    require(lib.init_tables(PSI)==1 and lib.correction_test()==1, 'NTT/correction controls')
    lib.batch.argtypes = [ct.POINTER(Record),ct.c_int,ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p]
    lib.batch.restype = ct.c_int
    return lib


def already_loaded_oqs():
    with oqs.Signature(SCHEME):
        paths = set()
        for line in Path('/proc/self/maps').read_text().splitlines():
            fields = line.split(maxsplit=5)
            if len(fields)==6 and Path(fields[5]).name.split('.so')[0]=='liboqs':
                paths.add(fields[5])
    require(len(paths)==1, f'expected one loaded liboqs, found {sorted(paths)}')
    path = paths.pop()
    lib = ct.CDLL(path)
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib,path


def controls(lib, records, alg, stock):
    n = len(records)
    for mode in range(3):
        require(lib.batch(records,n,1,mode,alg,stock)==n, f'valid mode {mode}')
    for i,r in enumerate(records):
        def check(modes, label):
            for mode in modes:
                require(lib.batch(ct.byref(r),1,1,mode,alg,stock)==0,(i,mode,label))
        r.msg[0] ^= 1
        check(range(3), 'changed payment digest')
        r.msg[0] ^= 1
        r.coeff[0] ^= 1
        check((0,1), 'changed coefficient commitment')
        r.coeff[0] ^= 1
        r.eval[0] ^= 1
        check((2,), 'changed evaluation commitment')
        r.eval[0] ^= 1
        r.oplen += 1
        check((1,2), 'trailing recovery byte')
        r.oplen -= 1
        r.oplen -= 1
        check((1,2), 'truncated recovery operand')
        r.oplen += 1
        r.op[0] ^= 1
        check((1,2), 'wrong recovery tag')
        r.op[0] ^= 1
        saved = r.sig[0]
        r.sig[0] = 0
        check(range(3), 'wrong signature header')
        r.sig[0] = saved


def timings(lib, records, alg, stock):
    samples = {m:[] for m in MODES}
    orders = list(itertools.permutations(range(3)))
    n = len(records)
    for mode in range(3):
        require(lib.batch(records,n,1,mode,alg,stock)==n,'warmup')
    for order in orders+orders[::-1]:
        for mode in order:
            t = time.thread_time_ns()
            count = lib.batch(records,n,REPEATS,mode,alg,stock)
            elapsed = time.thread_time_ns()-t
            require(count==n*REPEATS and elapsed>0,'timed pass')
            samples[MODES[mode]].append(elapsed)
    return samples


def summary(rows, samples):
    require(set(samples)==set(MODES),'timing modes')
    for vals in samples.values():
        require(len(vals)==12 and all(type(x) is int and x>0 for x in vals),'timing samples')
    us = {m:statistics.median(samples[m])/(1000*len(rows)*REPEATS) for m in MODES}
    def ratios(a,b):
        return [x/y for x,y in zip(samples[a],samples[b])]
    def describe(vals):
        return {'min':min(vals),'median':statistics.median(vals),'max':max(vals)}
    comp = ratios(MODES[2],MODES[1])
    gate = ratios(MODES[2],MODES[0])
    # R6.22's integer target for strictly beating a 1780-WU incumbent.
    below = sum(x*40000000 <= y*1779*27672 for x,y in zip(samples[MODES[2]],samples[MODES[0]]))
    return {'median_cpu_us_per_payment':us,'paired_evaluation_over_coefficient':describe(comp),
            'paired_evaluation_over_stock':describe(gate),'passes_within_r622_cpu_screen':below,
            'recovery_operand_bytes':describe([len(bytes.fromhex(r['op'])) for r in rows]),
            'payments_with_zero_slots':sum(bool(r['zero_slots']) for r in rows)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay',action='store_true')
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{core})
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if args.replay:
        receipt = json.loads(DATA.read_text())
        require(receipt['source_sha256']==source_hash and receipt['psi']==PSI and
                receipt['repeats']==REPEATS, 'receipt parameters')
        rows = receipt['fixtures']
        for r in rows:
            fresh = fixture(*(bytes.fromhex(r[k]) for k in ('pk','msg','sig')))
            require(fresh==r,'independent public fixture replay')
    else:
        rows = make_fixtures()
    require(len(rows)==KEYS and len({r['pk'] for r in rows})==KEYS,'distinct keys')
    records = as_native(rows)
    oqslib,oqspath = already_loaded_oqs()
    stock = ct.cast(oqslib.OQS_SIG_verify,ct.c_void_p)
    alg = oqslib.OQS_SIG_new(SCHEME.encode())
    require(alg,'native Falcon backend')
    try:
        with tempfile.TemporaryDirectory() as tmp:
            lib = native_library(Path(tmp))
            controls(lib,records,alg,stock)
            if args.replay:
                stats = summary(rows,receipt['raw_thread_cpu_ns'])
                require(stats==receipt['summary'],'receipt arithmetic')
            else:
                samples = timings(lib,records,alg,stock)
                stats = summary(rows,samples)
                receipt = {'schema':1,'source_sha256':source_hash,'psi':PSI,'repeats':REPEATS,
                    'core':core,'host':platform.uname()._asdict(),'liboqs':oqslib.OQS_version().decode(),
                    'liboqs_path':oqspath,'compiler':subprocess.check_output(['cc','--version'],text=True).splitlines()[0],
                    'compiler_flags':['-O3','-std=c11','-fPIC','-shared'],
                    'timing_orders':[list(x) for x in list(itertools.permutations(MODES))+list(itertools.permutations(MODES))[::-1]],
                    'fixtures':rows,'raw_thread_cpu_ns':samples,'summary':stats,
                    'scope':'Hot valid first disclosures on one pinned core. Both recovery modes parse identical operands, hash the message to a point, enforce the norm, recover all slots and hash an 897-byte key image. Stock checks the coefficient commitment and calls native liboqs. The R6.22 screen uses these sampled CPU ratios. Block parsing, full consensus pricing, FD-1 decoding and wallet enrollment are outside the measurement.'}
    finally:
        oqslib.OQS_SIG_free(alg)
    if not args.replay:
        DATA.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.NamedTemporaryFile('w',encoding='utf-8',dir=DATA.parent,delete=False) as f:
            json.dump(receipt,f,sort_keys=True,indent=2)
            f.write('\n')
        os.replace(f.name,DATA)
    print(json.dumps({'status':'PASS','replay':args.replay,'dataset':str(DATA.relative_to(ROOT)),
          'dataset_sha256':hashlib.sha256(DATA.read_bytes()).hexdigest(),'keys':KEYS,**stats},sort_keys=True))


if __name__=='__main__':
    main()
