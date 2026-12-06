"""Measure the public BIP-86 derivation component of the SIT-BIP-0501 R9.3 debit.

Run from any directory. Synthetic account and signing keys only. The default
output is benchmarks/sr1h_bip86_paired_native_debit.json. Requires Linux,
Python 3, a C++11 compiler and the libcrypto runtime used by Python. If a
libsecp256k1 runtime exports extrakeys and schnorrsig, test it separately.
SITOSHI_SECP256K1 may name an explicit shared library. No downloads.
"""
import ctypes as ct
import ctypes.util
import hashlib
import hmac
import itertools
import json
import os
import platform
import shutil
import ssl
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks/sr1h_bip86_paired_native_debit.json'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SIZES = (1, 16, 32, 64, 255)
PATHS = ('rebuild', 'reuse', 'schnorr_allowance')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def u256(x):
    return x.to_bytes(32, 'big')


def tagged(tag, payload):
    t = hashlib.sha256(tag.encode('ascii')).digest()
    return hashlib.sha256(t + t + payload).digest()


def point(scalar):
    # Independent private-side oracle. Jacobian double and mixed add of G.
    require(0 < scalar < N, 'invalid oracle scalar')
    x, y, z = GX, GY, 1
    for bit in bin(scalar)[3:]:
        yy = y*y % P
        s = 4*x*yy % P
        m = 3*x*x % P
        nx = (m*m - 2*s) % P
        x, y, z = nx, (m*(s-nx)-8*yy*yy) % P, 2*y*z % P
        if bit == '1':
            zz = z*z % P
            h = (GX*zz - x) % P
            r = (GY*z*zz - y) % P
            require(h != 0, 'unexpected exceptional oracle prefix')
            hh = h*h % P
            hhh = h*hh % P
            v = x*hh % P
            nx = (r*r-hhh-2*v) % P
            x, y, z = nx, (r*(v-nx)-y*hhh) % P, z*h % P
    iz = pow(z, P-2, P)
    return x*iz*iz % P, y*iz**3 % P


def sec1(scalar):
    x, y = point(scalar)
    return bytes([2 + (y & 1)]) + u256(x)


def child(parent, i):
    d, chain = parent
    prefix = b'\x00' + u256(d) if i >= 2**31 else sec1(d)
    digest = hmac.digest(chain, prefix + i.to_bytes(4, 'big'), 'sha512')
    tweak = int.from_bytes(digest[:32], 'big')
    result = (tweak + d) % N
    require(tweak < N and result != 0, 'invalid synthetic BIP-32 child')
    return result, digest[32:]


def fixtures():
    seed = hashlib.sha512(b'Sitoshi public R9.3 timing fixture v1').digest()
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    acct = int.from_bytes(master[:32], 'big'), master[32:]
    for i in (86, 1, 0):
        acct = child(acct, 2**31 + i)
    branches = [child(acct, b) for b in (0, 1)]
    rows = {}
    for layout in ('receive', 'mixed'):
        records = []
        for j in range(max(SIZES)):
            branch, index = (0, j) if layout == 'receive' else (j % 2, j // 2)
            d, _ = child(branches[branch], index)
            x, y = point(d)
            t = int.from_bytes(tagged('TapTweak', u256(x)), 'big')
            require(t < N, 'invalid synthetic TapTweak')
            output, _ = point(((N-d if y & 1 else d) + t) % N)
            records.append(bytes([branch]) + index.to_bytes(4, 'big') + u256(output))
        rows[layout] = b''.join(records)
    return sec1(acct[0]), acct[1], rows


def sign_record(d, msg):
    # BIP-340 signing with all-zero auxiliary randomness on public test keys.
    x, y = point(d)
    secret = u256(N-d if y & 1 else d)
    masked = bytes(a ^ b for a, b in zip(secret, tagged('BIP0340/aux', bytes(32))))
    pk = u256(x)
    k = int.from_bytes(tagged('BIP0340/nonce', masked + pk + msg), 'big') % N
    rx, ry = point(k)
    e = int.from_bytes(tagged('BIP0340/challenge', u256(rx) + pk + msg), 'big') % N
    s = ((N-k if ry & 1 else k) + e*int.from_bytes(secret, 'big')) % N
    return pk + msg + u256(rx) + u256(s)


# Only public, stable runtime entry points. The pod need not have developer
# headers or the unversioned linker symlinks for its installed shared objects.
NATIVE = r'''
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
using byte = unsigned char;
extern "C" {
struct EVP_MD;
const EVP_MD* EVP_sha512();
byte* HMAC(const EVP_MD*, const void*, int, const byte*, size_t, byte*, unsigned int*);
byte* SHA256(const byte*, size_t, byte*);
#ifdef USE_SECP
struct Ctx;
struct Pub { byte d[64]; };
struct XOnly { byte d[64]; };
Ctx* secp256k1_context_create(unsigned int);
void secp256k1_context_destroy(Ctx*);
int secp256k1_ec_pubkey_parse(const Ctx*, Pub*, const byte*, size_t);
int secp256k1_ec_pubkey_serialize(const Ctx*, byte*, size_t*, const Pub*, unsigned int);
int secp256k1_ec_pubkey_negate(const Ctx*, Pub*);
int secp256k1_ec_pubkey_tweak_add(const Ctx*, Pub*, const byte*);
int secp256k1_xonly_pubkey_parse(const Ctx*, XOnly*, const byte*);
int secp256k1_schnorrsig_verify(const Ctx*, const byte*, const byte*, size_t, const XOnly*);
#else
struct BIGNUM; struct BN_CTX; struct EC_GROUP; struct EC_POINT;
int OBJ_txt2nid(const char*);
EC_GROUP* EC_GROUP_new_by_curve_name(int);
void EC_GROUP_free(EC_GROUP*);
BN_CTX* BN_CTX_new(); void BN_CTX_free(BN_CTX*);
BIGNUM* BN_new(); void BN_free(BIGNUM*);
BIGNUM* BN_bin2bn(const byte*, int, BIGNUM*);
int BN_cmp(const BIGNUM*, const BIGNUM*);
int BN_mod_sub(BIGNUM*, const BIGNUM*, const BIGNUM*, const BIGNUM*, BN_CTX*);
int EC_GROUP_get_order(const EC_GROUP*, BIGNUM*, BN_CTX*);
EC_POINT* EC_POINT_new(const EC_GROUP*); void EC_POINT_free(EC_POINT*);
int EC_POINT_copy(EC_POINT*, const EC_POINT*);
int EC_POINT_oct2point(const EC_GROUP*, EC_POINT*, const byte*, size_t, BN_CTX*);
size_t EC_POINT_point2oct(const EC_GROUP*, const EC_POINT*, int, byte*, size_t, BN_CTX*);
int EC_POINT_invert(const EC_GROUP*, EC_POINT*, BN_CTX*);
int EC_POINT_mul(const EC_GROUP*, EC_POINT*, const BIGNUM*, const EC_POINT*, const BIGNUM*, BN_CTX*);
int EC_POINT_add(const EC_GROUP*, EC_POINT*, const EC_POINT*, const EC_POINT*, BN_CTX*);
#endif
}
static void check(bool ok) { if (!ok) throw std::runtime_error("native check"); }
struct Tag {
    byte prefix[64];
    explicit Tag(const char* name) {
        check(SHA256(reinterpret_cast<const byte*>(name),std::strlen(name),prefix));
        std::memcpy(prefix+32,prefix,32);
    }
    void hash(const byte* data,size_t n,byte out[32]) const {
        byte buffer[160]; check(n<=96);
        std::memcpy(buffer,prefix,64); std::memcpy(buffer+64,data,n);
        check(SHA256(buffer,64+n,out));
    }
};
#ifdef USE_SECP
struct Engine {
    Ctx* ctx = secp256k1_context_create(257);
    Tag tap{"TapTweak"};
    Engine() { check(ctx); }
    ~Engine() { secp256k1_context_destroy(ctx); }
    void parse(Pub& p,const byte* in) { check(secp256k1_ec_pubkey_parse(ctx,&p,in,33)); }
    void encode(const Pub& p,byte* out) {
        size_t n=33; check(secp256k1_ec_pubkey_serialize(ctx,out,&n,&p,258) && n==33);
    }
    void add(Pub& out,const Pub& in,const byte* scalar,bool negate) {
        out=in; if(negate) check(secp256k1_ec_pubkey_negate(ctx,&out));
        check(secp256k1_ec_pubkey_tweak_add(ctx,&out,scalar));
    }
    bool signature(const byte* r) {
        XOnly key;
        return secp256k1_xonly_pubkey_parse(ctx,&key,r) && secp256k1_schnorrsig_verify(ctx,r+64,r+32,32,&key);
    }
};
#else
struct Curve {
    EC_GROUP* g = EC_GROUP_new_by_curve_name(OBJ_txt2nid("secp256k1"));
    Curve() { check(g); } ~Curve() { EC_GROUP_free(g); }
};
static Curve& curve() { static Curve c; return c; }
struct Pub {
    EC_POINT* p = EC_POINT_new(curve().g);
    Pub() { check(p); } ~Pub() { EC_POINT_free(p); }
    Pub(const Pub&) = delete; Pub& operator=(const Pub&) = delete;
};
struct Engine {
    EC_GROUP* g = curve().g;
    BN_CTX* ctx = BN_CTX_new();
    BIGNUM *order=BN_new(), *a=BN_new(), *b=BN_new();
    Pub term, sigkey, result;
    Tag tap{"TapTweak"}, challenge{"BIP0340/challenge"};
    Engine() { check(ctx && order && a && b && EC_GROUP_get_order(g,order,ctx)); }
    ~Engine() { BN_free(b); BN_free(a); BN_free(order); BN_CTX_free(ctx); }
    void parse(Pub& p,const byte* in) { check(EC_POINT_oct2point(g,p.p,in,33,ctx)); }
    void encode(const Pub& p,byte* out) { check(EC_POINT_point2oct(g,p.p,2,out,33,ctx)==33); }
    void add(Pub& out,const Pub& in,const byte* scalar,bool negate) {
        check(BN_bin2bn(scalar,32,a) && BN_cmp(a,order)<0);
        check(EC_POINT_copy(out.p,in.p));
        if (negate) check(EC_POINT_invert(g,out.p,ctx));
        check(EC_POINT_mul(g,term.p,a,nullptr,nullptr,ctx));
        check(EC_POINT_add(g,out.p,out.p,term.p,ctx));
    }
    bool signature(const byte* r) {
        byte compressed[33]={2}, payload[96], digest[32];
        std::memcpy(compressed+1,r,32); parse(sigkey,compressed);
        std::memcpy(payload,r+64,32); std::memcpy(payload+32,r,64);
        challenge.hash(payload,96,digest);
        check(BN_bin2bn(r+96,32,a) && BN_bin2bn(digest,32,b));
        if(BN_cmp(a,order)>=0) return false;
        check(BN_mod_sub(b,order,b,order,ctx));
        check(EC_POINT_mul(g,result.p,a,sigkey.p,b,ctx));
        return EC_POINT_point2oct(g,result.p,2,compressed,33,ctx)==33 && compressed[0]==2 && std::memcmp(compressed+1,r+64,32)==0;
    }
};
#endif
static Engine& engine() { static Engine e; return e; }
struct Node { Pub key; byte enc[33], chain[32]; };
static void child(Engine& e,const Node& parent,const byte index[4],Node& out) {
    byte input[37], digest[64]; unsigned int n=0;
    check((index[0]&128)==0);
    std::memcpy(input,parent.enc,33); std::memcpy(input+33,index,4);
    check(HMAC(EVP_sha512(),parent.chain,32,input,37,digest,&n) && n==64);
    e.add(out.key,parent.key,digest,false); e.encode(out.key,out.enc);
    std::memcpy(out.chain,digest+32,32);
}
extern "C" int claims(const byte* pk,const byte* chain,const byte* rows,int n,int reuse) {
    try {
        Engine& e=engine(); Node acct, branches[2], leaf; Pub output;
        bool ready[2]={false,false};
        e.parse(acct.key,pk); std::memcpy(acct.enc,pk,33); std::memcpy(acct.chain,chain,32);
        for(int i=0;i<n;++i) {
            const byte* r=rows+37*i; const byte branch=r[0]; if(branch>1) return 0;
            if(!reuse || !ready[branch]) {
                const byte idx[4]={0,0,0,branch}; child(e,acct,idx,branches[branch]); ready[branch]=true;
            }
            child(e,branches[branch],r+1,leaf);
            byte tweak[32], encoded[33]; e.tap.hash(leaf.enc+1,32,tweak);
            e.add(output,leaf.key,tweak,leaf.enc[0]==3); e.encode(output,encoded);
            if(std::memcmp(encoded+1,r+5,32)!=0) return 0;
        }
        return 1;
    } catch(...) { return -1; }
}
extern "C" int signatures(const byte* rows,int n) {
    try {
        Engine& e=engine();
        for(int i=0;i<n;++i) if(!e.signature(rows+128*i)) return 0;
        return 1;
    } catch(...) { return -1; }
}
'''


def link_name(name):
    return name if '/' in name else '-l:' + name


def crypto_runtime():
    # Use the exact file already mapped by Python when available.
    for line in Path('/proc/self/maps').read_text().splitlines():
        path = line.split()[-1]
        if path.startswith('/') and Path(path).name.startswith('libcrypto.so'):
            return path
    name = ctypes.util.find_library('crypto')
    require(name, 'Python has no discoverable libcrypto runtime')
    return name


def secp_runtime():
    explicit = os.environ.get('SITOSHI_SECP256K1')
    names = [explicit] if explicit else [ctypes.util.find_library('secp256k1')] + ['libsecp256k1.so' + suffix for suffix in ('', '.0', '.1', '.2', '.5', '.6')]
    for name in filter(None, names):
        try:
            lib = ct.CDLL(name)
            for symbol in ('secp256k1_schnorrsig_verify', 'secp256k1_xonly_pubkey_parse', 'secp256k1_ec_pubkey_tweak_add', 'secp256k1_ec_pubkey_negate'):
                getattr(lib, symbol)
            return name
        except (OSError, AttributeError):
            if explicit:
                raise
    return None


def build(directory, compiler, crypto, secp=None):
    source = directory / 'bench.cpp'
    source.write_text(NATIVE)
    target = directory / ('secp.so' if secp else 'openssl.so')
    cmd = [compiler, '-O3', '-std=c++11', '-fPIC', '-shared', '-Wl,-z,defs']
    if secp:
        cmd.append('-DUSE_SECP')
    cmd += [str(source), '-o', str(target), link_name(crypto)]
    if secp:
        cmd.append(link_name(secp))
    subprocess.run(cmd, check=True)
    lib = ct.CDLL(str(target))
    lib.claims.argtypes = [ct.c_char_p]*3 + [ct.c_int]*2
    lib.claims.restype = ct.c_int
    lib.signatures.argtypes = [ct.c_char_p, ct.c_int]
    lib.signatures.restype = ct.c_int
    return lib


def flipped(blob, index):
    out = bytearray(blob)
    out[index] ^= 1
    return bytes(out)


def benchmark(lib, pk, chain, layouts, sigs):
    # Establish correct answers before taking samples. Exercise an incorrect
    # script, chain code, branch, index, message and a noncanonical scalar.
    require(lib.signatures(sigs, len(sigs)//128) == 1, 'signature oracle disagreement')
    require(lib.signatures(flipped(sigs[:128],32),1) == 0, 'changed message accepted')
    require(lib.signatures(sigs[:96]+u256(N),1) == 0, 'noncanonical s accepted')
    result = []
    orders = list(itertools.permutations(PATHS))
    for layout, records in layouts.items():
        for reuse in (0,1):
            require(lib.claims(pk,chain,records,max(SIZES),reuse)==1, 'private oracle disagreement')
            one = records[:37]
            for changed in (flipped(one,0), flipped(one,4), flipped(one,36), b'\x02'+one[1:]):
                require(lib.claims(pk,chain,changed,1,reuse)==0, 'changed claim accepted')
            require(lib.claims(pk,flipped(chain,0),one,1,reuse)==0, 'changed account accepted')
        for n in SIZES:
            branches = len({records[37*i] for i in range(n)})
            debit = 2*n + branches
            repeats = max(1,(16+n-1)//n)
            calls = {'rebuild': (lib.claims,(pk,chain,records,n,0)), 'reuse': (lib.claims,(pk,chain,records,n,1)), 'schnorr_allowance': (lib.signatures,(sigs,debit))}
            samples = {name: [] for name in PATHS}
            for fn, args in calls.values():
                require(fn(*args)==1, 'panel warmup failure')
            for order in orders*2:
                for name in order:
                    fn,args = calls[name]
                    start = time.thread_time_ns()
                    for _ in range(repeats):
                        if fn(*args) != 1:
                            raise ValueError('timed verification failed')
                    samples[name].append(time.thread_time_ns()-start)
            ratios = {name: [v/d for v,d in zip(samples[name],samples['schnorr_allowance'])] for name in ('rebuild','reuse')}
            result.append({'layout':layout,'outputs':n,'distinct_branches':branches,'allowance_signatures':debit,'sweeps_per_sample':repeats,'total_thread_cpu_ns':samples,'median_cpu_ms_per_sweep':{k:statistics.median(v)/repeats/1e6 for k,v in samples.items()},'median_paired_ratio_to_allowance':{k:statistics.median(v) for k,v in ratios.items()},'trials_over_allowance':{k:sum(x>1 for x in v) for k,v in ratios.items()}})
    return result


def publish(data):
    for rows in data['panels_by_backend'].values():
        require(len(rows)==2*len(SIZES), 'missing panel')
        for row in rows:
            for samples in row['total_thread_cpu_ns'].values():
                require(len(samples)==12 and min(samples)>0, 'missing CPU samples')
    OUT.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix='.'+OUT.stem+'-', dir=OUT.parent)
    try:
        with os.fdopen(fd,'w') as f:
            json.dump(data,f,indent=2,allow_nan=False)
            f.write('\n')
        require(json.loads(Path(tmp).read_text())==data, 'JSON round-trip failed')
        os.replace(tmp,OUT)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0,{cpu})
    require(os.sched_getaffinity(0)=={cpu}, 'CPU pin failed')
    compiler = shutil.which('g++') or shutil.which('clang++')
    require(compiler, 'C++ compiler required')
    crypto, secp = crypto_runtime(), secp_runtime()
    pk, chain, layouts = fixtures()
    vector = sign_record(3,bytes(32))
    require(vector[64:96].hex()=='e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca8215', 'BIP-340 vector 0 nonce mismatch')
    sigs = [vector]
    for i in range(1,2*max(SIZES)+2):
        j = i.to_bytes(4,'big')
        d = 1 + int.from_bytes(hashlib.sha256(b'debit test key'+j).digest(),'big') % (N-1)
        msg = hashlib.sha256(b'debit test message'+j).digest()
        sigs.append(sign_record(d,msg))
    require(len({r[:32] for r in sigs})==len(sigs), 'duplicate signing key')
    sigs = b''.join(sigs)
    panels = {}
    with tempfile.TemporaryDirectory() as tmp:
        for label, library in [('openssl',None)] + ([('libsecp256k1',secp)] if secp else []):
            native = build(Path(tmp),compiler,crypto,library)
            panels[label] = benchmark(native,pk,chain,layouts,sigs)
    cpu_model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine())
    data = {'schema':1,'proposal':'SIT-BIP-0501 R9.3','status':'PASS','cpu_model':cpu_model,'machine':platform.machine(),'cpu_affinity':[cpu],'python':sys.version.split()[0],'compiler':subprocess.check_output([compiler,'--version'],text=True).splitlines()[0],'build_flags':['-O3','-std=c++11'],'openssl':ssl.OPENSSL_VERSION,'crypto_library':crypto,'secp_library':secp,'libsecp256k1_status':'measured' if secp else 'runtime with required modules unavailable','fixture_sha256':hashlib.sha256(pk+chain+layouts['receive']+layouts['mixed']+sigs).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'clock':'thread CPU ns including one Python/native call per sweep','sample_order':[list(p) for p in itertools.permutations(PATHS)]*2,'scope':'Warm public account parsing, CKDpub, empty-tree TapTweak and comparison with expected script keys. Reuse starts empty for each sweep. The allowance parses an independent x-only key and verifies a valid BIP-340 signature on an existing 32-byte message per unit. Each ratio uses the same backend on both sides. Full proof parsing, payment sighash construction, VOLE, IBD and mixed-block costs are outside this timing. PASS checks consistency and sample completeness. Ratios above one are retained.','panels_by_backend':panels}
    publish(data)
    print(json.dumps({'status':'PASS','dataset':str(OUT.relative_to(ROOT)),'dataset_sha256':hashlib.sha256(OUT.read_bytes()).hexdigest(),'libsecp256k1_status':data['libsecp256k1_status'],'largest_panel_by_backend':{k:v[-1] for k,v in panels.items()}},allow_nan=False))


if __name__ == '__main__':
    main()
