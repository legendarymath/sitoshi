"""Measure transaction-local Taproot tweak caching on genuine signed input digests.

Run from the repository root. Set SITOSHI_SECP256K1_SRC to an existing
libsecp256k1 source checkout to select it explicitly. The default searches
known pod source locations, then fetches the official v0.5.1 tag if needed.
The timed C loop rebuilds each leaf and branch, checks the output commitment
on a cache miss, and calls the stock PQ verifier on every input. TapSighash
construction, script interpretation, signing and cache allocation are untimed.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/pq_taproot_interleaved_tweak_cache.json'
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44')
N = 64
MODES = (0, 1, 4)
U8 = ct.c_ubyte
PTR = ct.POINTER(U8)
INTERNAL = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')

NATIVE = r'''
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
typedef unsigned char byte;
typedef struct {
    byte pk[1312], sig[2420], digest[32], internal[32], output[32], path[4][32], parity;
} Row;
typedef struct { byte internal[32], root[32], output[32], parity; } Entry;
static secp256k1_context *ec;
static OQS_SIG *pq;
static SHA256_CTX leaf_tag, branch_tag, tweak_tag;
static void prefix(SHA256_CTX *s, const char *tag) {
    byte h[32]; SHA256((const byte*)tag, strlen(tag), h);
    SHA256_Init(s); SHA256_Update(s,h,32); SHA256_Update(s,h,32);
}
static void tagged(const SHA256_CTX *prefix_ctx, const byte *a, size_t na,
                   const byte *b, size_t nb, byte h[32]) {
    SHA256_CTX s=*prefix_ctx; SHA256_Update(&s,a,na);
    if(nb) SHA256_Update(&s,b,nb);
    SHA256_Final(h,&s);
}
int start(const char *scheme, size_t pk, size_t sig) {
    ec=secp256k1_context_create(SECP256K1_CONTEXT_VERIFY);
    pq=OQS_SIG_new(scheme);
    prefix(&leaf_tag,"TapLeaf"); prefix(&branch_tag,"TapBranch"); prefix(&tweak_tag,"TapTweak");
    return ec && pq && pq->length_public_key==pk && pq->length_signature==sig;
}
void finish(void) { if(pq) OQS_SIG_free(pq); if(ec) secp256k1_context_destroy(ec); pq=NULL; ec=NULL; }
size_t row_size(void) { return sizeof(Row); }
size_t entry_size(void) { return sizeof(Entry); }
int output_key(const byte *internal, const byte *root, byte *out, int *parity) {
    secp256k1_xonly_pubkey in, x; secp256k1_pubkey q; byte tweak[32];
    tagged(&tweak_tag,internal,32,root,32,tweak);
    return secp256k1_xonly_pubkey_parse(ec,&in,internal)
        && secp256k1_xonly_pubkey_tweak_add(ec,&q,&in,tweak)
        && secp256k1_xonly_pubkey_from_pubkey(ec,&x,parity,&q)
        && secp256k1_xonly_pubkey_serialize(ec,out,&x);
}
static int verify_opening(const Entry *key) {
    secp256k1_xonly_pubkey in; byte tweak[32];
    tagged(&tweak_tag,key->internal,32,key->root,32,tweak);
    return secp256k1_xonly_pubkey_parse(ec,&in,key->internal)
        && secp256k1_xonly_pubkey_tweak_add_check(ec,key->output,key->parity,&in,tweak);
}
static void opening(const Row *r, Entry *key) {
    byte leaf[37]={0xc0,35,32};
    SHA256(r->pk,pq->length_public_key,leaf+3); leaf[35]=0x75; leaf[36]=0x51;
    memcpy(key->internal,r->internal,32); memcpy(key->output,r->output,32); key->parity=r->parity;
    tagged(&leaf_tag,leaf,sizeof(leaf),NULL,0,key->root);
    for(int d=0;d<4;d++) {
        const byte *sib=r->path[d]; int swap=memcmp(key->root,sib,32)>0;
        tagged(&branch_tag,swap?sib:key->root,32,swap?key->root:sib,32,key->root);
    }
}
static uint64_t cpu_ns(void) {
    struct timespec ts; if(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)) return 0;
    return (uint64_t)ts.tv_sec*1000000000ULL+ts.tv_nsec;
}
int panel(const Row *rows,const byte *order,int cap,uint64_t *elapsed,unsigned *checks) {
    Entry cache[4]; int used=0,next=0; *checks=0;
    if(cap!=0 && cap!=1 && cap!=4) return 0;
    uint64_t t=cpu_ns();
    for(int j=0;j<64;j++) {
        if(order[j]>=64) return 0;
        const Row *r=rows+order[j]; Entry key; opening(r,&key);
        int hit=0;
        for(int k=0;k<used;k++) if(!memcmp(&key,&cache[k],sizeof(key))) { hit=1; break; }
        if(!hit) {
            ++*checks; if(!verify_opening(&key)) return 0;
            if(cap) { cache[next]=key; next=(next+1)%cap; if(used<cap) ++used; }
        }
        if(OQS_SIG_verify(pq,r->digest,32,r->sig,pq->length_signature,r->pk)!=OQS_SUCCESS) return 0;
    }
    uint64_t end=cpu_ns(); if(!t || end<=t) return 0; *elapsed=end-t; return 1;
}
'''


class Row(ct.Structure):
    _fields_ = [('pk', U8*1312), ('sig', U8*2420), ('digest', U8*32),
                ('internal', U8*32), ('output', U8*32), ('path', (U8*32)*4), ('parity', U8)]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tag(name, data):
    h = sha(name.encode())
    return sha(h+h+data)


def branch(a, b):
    return tag('TapBranch', min(a,b)+max(a,b))


def filehash(path):
    with open(path, 'rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def capture(*args):
    return subprocess.check_output(args, text=True, stderr=subprocess.DEVNULL).strip()


def build(tmp):
    specified = os.getenv('SITOSHI_SECP256K1_SRC')
    bases = [Path(specified)] if specified else [Path(p) for p in (
        '/workspace/sitoshi/bitcoin/src/secp256k1', '/workspace/bitcoin/src/secp256k1',
        '/workspace/sitoshi/tools/secp256k1', '/workspace/secp256k1')]
    src = next((p.resolve() for p in bases if (p/'src/secp256k1.c').is_file() and (p/'CMakeLists.txt').is_file()), None)
    if src is None:
        require(not specified, 'SITOSHI_SECP256K1_SRC must name a CMake libsecp256k1 checkout')
        src = tmp/'secp256k1'
        subprocess.run(['git','clone','--quiet','--depth','1','--branch','v0.5.1',
                        'https://github.com/bitcoin-core/secp256k1.git',str(src)], check=True)
    build_dir = tmp/'build'
    subprocess.run(['cmake','-S',str(src),'-B',str(build_dir),'-DCMAKE_BUILD_TYPE=Release',
                    '-DBUILD_SHARED_LIBS=ON','-DSECP256K1_ENABLE_MODULE_EXTRAKEYS=ON',
                    '-DSECP256K1_BUILD_TESTS=OFF','-DSECP256K1_BUILD_EXHAUSTIVE_TESTS=OFF',
                    '-DSECP256K1_BUILD_BENCHMARK=OFF'], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(['cmake','--build',str(build_dir),'--target','secp256k1','-j','2'],
                   check=True, stdout=subprocess.DEVNULL)
    ec = next(build_dir.rglob('libsecp256k1.so')).resolve()
    mapped = [line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()]
    oq = next(Path(p).resolve() for p in mapped if Path(p).name.startswith('liboqs.so') and Path(p).is_file())
    includes = [oq.parent.parent/'include', Path('/usr/local/include'), Path('/usr/include'),
                Path('/workspace/sitoshi/liboqs/build/include')]
    args = ['cc','-O3','-std=gnu11','-fPIC','-shared','-Wno-deprecated-declarations','-I'+str(src/'include')]
    args.extend('-I'+str(p) for p in includes if (p/'oqs/oqs.h').is_file())
    cfile = tmp/'panel.c'; cfile.write_text(NATIVE)
    lib = tmp/'panel.so'
    ct.CDLL(str(ec), mode=ct.RTLD_GLOBAL)
    subprocess.run(args+[str(cfile),str(ec),str(oq),'-lcrypto','-Wl,-rpath,'+str(ec.parent),
                         '-Wl,-rpath,'+str(oq.parent),'-o',str(lib)], check=True)
    dll = ct.CDLL(str(lib))
    dll.start.argtypes = [ct.c_char_p,ct.c_size_t,ct.c_size_t]
    dll.finish.argtypes = []; dll.finish.restype = None
    dll.row_size.restype = dll.entry_size.restype = ct.c_size_t
    dll.output_key.argtypes = [PTR,PTR,PTR,ct.POINTER(ct.c_int)]
    dll.panel.argtypes = [ct.POINTER(Row),PTR,ct.c_int,ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_uint)]
    require(dll.row_size()==ct.sizeof(Row) and dll.entry_size()==97, 'native layout mismatch')
    return dll, {'libsecp256k1_sha256':filehash(ec),'liboqs_sha256':filehash(oq),
                 'secp_source_sha256':filehash(src/'src/secp256k1.c'), 'panel_binary_sha256':filehash(lib),
                 'compiler':capture('cc','--version').splitlines()[0]}


def tree(leaves):
    levels = [leaves]
    while len(levels[-1])>1:
        level = levels[-1]
        levels.append([branch(level[i],level[i+1]) for i in range(0,len(level),2)])
    return levels[-1][0], [[levels[d][(i>>d)^1] for d in range(4)] for i in range(16)]


def output(dll, root):
    out = (U8*32)(); parity = ct.c_int()
    require(dll.output_key((U8*32).from_buffer_copy(INTERNAL),(U8*32).from_buffer_copy(root),
                           out,ct.byref(parity)), 'could not construct Taproot output')
    return bytes(out), parity.value


def bank(dll, signers, keys, shared):
    leaves = [tag('TapLeaf',b'\xc0\x23\x20'+sha(pk)+b'\x75\x51') for pk in keys]
    openings = []
    if shared:
        for j in range(0,N,16):
            root, paths = tree(leaves[j:j+16]); key, parity = output(dll,root)
            openings.extend((key,parity,path) for path in paths)
    else:
        for i, leaf in enumerate(leaves):
            fillers = [sha(b'sitoshi-unused-leaf'+bytes([i,j])) for j in range(15)]
            root, paths = tree([leaf]+fillers); key, parity = output(dll,root)
            openings.append((key,parity,paths[0]))
    require(len({o[0] for o in openings})==(4 if shared else N), 'output cardinality')
    prevouts = b''.join(sha(b'sitoshi-tweak-cache'+bytes([i]))+bytes(4) for i in range(N))
    amounts = struct.pack('<Q',10000)*N
    scripts = b''.join(b'\x22\x51\x20'+key for key,_,_ in openings)
    sequences = bytes.fromhex('feffffff')*N
    txout = struct.pack('<Q',N*10000-1000)+b'\x22\x51\x20'+INTERNAL
    common = b'\x00\x00'+struct.pack('<II',2,0)+b''.join(map(sha,(prevouts,amounts,scripts,sequences,txout)))+b'\x02'
    rows = (Row*N)()
    for i,(r,(key,parity,path)) in enumerate(zip(rows,openings)):
        digest = tag('TapSighash',common+struct.pack('<I',i)+leaves[i]+b'\x00\xff\xff\xff\xff')
        sig = signers[i].sign(digest)
        require(len(sig)==(666 if len(keys[i])==897 else 2420), 'unexpected signature length')
        r.pk[:len(keys[i])] = keys[i]; r.sig[:len(sig)] = sig; r.digest[:] = digest
        r.internal[:] = INTERNAL; r.output[:] = key; r.parity = parity
        for d in range(4): r.path[d][:] = path[d]
    return rows


def run_panel(dll, rows, order, cap):
    elapsed = ct.c_uint64(); calls = ct.c_uint()
    ok = dll.panel(rows,order,cap,ct.byref(elapsed),ct.byref(calls))
    return bool(ok), elapsed.value, calls.value


def expected(layout, cap):
    if layout=='distinct' or not cap or (layout=='interleaved' and cap==1): return N
    return 4


def trials(dll, rows, indices, layout, rng):
    order = (U8*N)(*indices)
    for cap in MODES:
        ok,_,calls = run_panel(dll,rows,order,cap)
        require(ok and calls==expected(layout,cap), 'warmup '+layout)
    # After one successful opening, a changed parity or digest must fail in every arm.
    victim = rows[indices[1]]
    for field in ('parity','digest'):
        if field=='parity': victim.parity ^= 1
        else: victim.digest[0] ^= 1
        try:
            for cap in MODES: require(not run_panel(dll,rows,order,cap)[0], 'accepted changed '+field)
        finally:
            if field=='parity': victim.parity ^= 1
            else: victim.digest[0] ^= 1
    orders = list(itertools.permutations(MODES))*2; rng.shuffle(orders)
    samples = []
    for modes in orders:
        times = {}; calls_by_mode = {}
        for cap in modes:
            ok,ns,calls = run_panel(dll,rows,order,cap)
            require(ok and ns>0 and calls==expected(layout,cap), 'timed panel '+layout)
            times[str(cap)] = ns; calls_by_mode[str(cap)] = calls
        samples.append({'order':list(modes),'thread_cpu_ns':times,'tweak_checks':calls_by_mode})
    return {'layout':layout,'raw':samples,'summary':summarize(samples,layout)}


def summarize(samples, layout):
    require(sorted(tuple(s['order']) for s in samples)==sorted(list(itertools.permutations(MODES))*2), 'round balance')
    for s in samples:
        for cap in MODES:
            require(s['thread_cpu_ns'][str(cap)]>0 and s['tweak_checks'][str(cap)]==expected(layout,cap), 'raw sample')
    result = {}
    for cap in MODES:
        t = [s['thread_cpu_ns'] for s in samples]; k = str(cap)
        result[k] = {'median_ns_per_input':statistics.median(x[k]/N for x in t),
                     'paired_saved_ns_per_input_vs_disabled':statistics.median((x['0']-x[k])/N for x in t),
                     'faster_rounds_vs_disabled':sum(x[k]<x['0'] for x in t)}
    return result


def main():
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0,{cpu})
    receipt = {'schema':'sitoshi-tweak-cache/1','cpu':cpu,'machine':platform.machine(),'inputs':N,
               'cpu_model':next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')),platform.machine()),
               'scope':'Stock PQ verification, precomputed SIGHASH_DEFAULT digests and BIP341 commitments. Fixture leaves push a key hash, drop it and push true. The harness enforces PQ signatures. All strategies see identical witnesses within a transaction. Timings exclude the Bitcoin script interpreter and sighash construction.',
               'cases':[]}
    with tempfile.TemporaryDirectory() as folder:
        dll, receipt['build'] = build(Path(folder)); rng = random.Random(2543)
        receipt['cache_entry_bytes'] = dll.entry_size()
        for scheme in SCHEMES:
            signers = []
            try:
                for _ in range(N): signers.append(oqs.Signature(scheme))
                keys = [s.generate_keypair() for s in signers]
                require(len(set(keys))==N,'duplicate public key')
                require(dll.start(scheme.encode(),len(keys[0]),666 if scheme==SCHEMES[0] else 2420),'native scheme setup')
                for shared in (True,False):
                    rows = bank(dll,signers,keys,shared)
                    schedules = [('grouped',list(range(N))),('interleaved',[g*16+i for i in range(16) for g in range(4)])] if shared else [('distinct',list(range(N)))]
                    fixture_hash = sha(bytes(rows)).hex()
                    for layout,order in schedules:
                        require(sorted(order)==list(range(N)),'input visitation order')
                        case = trials(dll,rows,order,layout,rng)
                        case.update(scheme=scheme,fixture_sha256=fixture_hash)
                        receipt['cases'].append(case)
            finally:
                dll.finish()
                for signer in signers: signer.free()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w',dir=DATA.parent,delete=False) as out:
        dest = Path(out.name); json.dump(receipt,out,indent=2,allow_nan=False); out.write('\n')
    try:
        saved = json.loads(dest.read_text()); cases = saved['cases']
        require(len(cases)==6,'incomplete dataset')
        for scheme in SCHEMES:
            subset = {c['layout']:c for c in cases if c['scheme']==scheme}
            require(set(subset)=={'grouped','interleaved','distinct'},'layout coverage')
            require(subset['grouped']['fixture_sha256']==subset['interleaved']['fixture_sha256'],'unpaired layouts')
        for c in cases: require(summarize(c['raw'],c['layout'])==c['summary'],'summary replay')
        dest.replace(DATA)
    finally:
        dest.unlink(missing_ok=True)
    print(json.dumps({'status':'PASS','dataset':str(DATA.relative_to(ROOT)), 'build':receipt['build'],
                      'results':{c['scheme']+'/'+c['layout']:c['summary'] for c in cases}}))


if __name__=='__main__':
    main()
