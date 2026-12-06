"""Compare public BIP-86 derivation and its R9.3 Schnorr debit on one core.

Run from any directory with Python 3.8+, g++ and OpenSSL development headers.
Fixtures are deterministic synthetic keys. The generator table is for public
verification scalars. This experiment covers the public derivation kernel.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1h_bip86_generator_table_debit.json'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
SIZES = (1, 16, 32, 64, 255)
ARMS = ('claims_stock', 'claims_table', 'schnorr_stock', 'schnorr_table')


def word(x):
    return x.to_bytes(32, 'big')


def sha(b):
    return hashlib.sha256(b).digest()


def tag(name, payload):
    digest = sha(name.encode('ascii'))
    return sha(digest + digest + payload)


def plus(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y)*pow(u-x, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


POWERS = [G]
for _ in range(255):
    POWERS.append(plus(POWERS[-1], POWERS[-1]))


def public(d):
    if not 0 < d < N:
        raise ValueError('invalid fixture scalar')
    pt = None
    for i in range(d.bit_length()):
        if (d >> i) & 1:
            pt = plus(pt, POWERS[i])
    return pt


def compressed(pt):
    return bytes([2 + (pt[1] & 1)]) + word(pt[0])


def child(d, chain, index):
    prefix = b'\0' + word(d) if index >= 2**31 else compressed(public(d))
    digest = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
    tweak = int.from_bytes(digest[:32], 'big')
    k = (d + tweak) % N
    if tweak >= N or k == 0:
        raise ValueError('invalid BIP-32 fixture child')
    return k, digest[32:]


def fixture():
    seed = hashlib.sha512(b'Sitoshi public generator table fixture v1').digest()
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    d, c = int.from_bytes(master[:32], 'big'), master[32:]
    for step in (86, 0, 0):
        d, c = child(d, c, 2**31 + step)
    tokens = [compressed(public(d)).hex(), c.hex()]
    for branch in (0, 1):
        bd, bc = child(d, c, branch)
        for index in range(max(SIZES)):
            k, _ = child(bd, bc, index)
            x, y = public(k)
            tweak = int.from_bytes(tag('TapTweak', word(x)), 'big')
            if tweak >= N:
                raise ValueError('invalid fixture TapTweak')
            output = public(((N-k if y & 1 else k) + tweak) % N)
            tokens.append((b'\x51\x20' + word(output[0])).hex())
    # Distinct public keys, messages and valid BIP-340 signatures for the debit.
    for i in range(2*max(SIZES) + 2):
        label = i.to_bytes(4, 'big')
        secret = int.from_bytes(sha(b'synthetic key' + label), 'big') % N
        x, y = public(secret)
        secret = N-secret if y & 1 else secret
        msg = sha(b'payment fixture' + label)
        masked = bytes(a ^ b for a, b in zip(word(secret), tag('BIP0340/aux', bytes(32))))
        nonce = int.from_bytes(tag('BIP0340/nonce', masked + word(x) + msg), 'big') % N
        rx, ry = public(nonce)
        nonce = N-nonce if ry & 1 else nonce
        e = int.from_bytes(tag('BIP0340/challenge', word(rx) + word(x) + msg), 'big') % N
        tokens.extend((word(x).hex(), msg.hex(), (word(rx) + word((nonce+e*secret) % N)).hex()))
    return ('\n'.join(tokens) + '\n').encode('ascii')


NATIVE = r'''
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <time.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<unsigned char>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
using Num = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
void check(bool ok) { if (!ok) throw std::runtime_error("native verification check failed"); }
struct Curve {
    EC_GROUP* g = EC_GROUP_new_by_curve_name(NID_secp256k1);
    BN_CTX* ctx = BN_CTX_new();
    Num n{BN_new(), BN_free};
    std::vector<Point> table;
    Curve() { check(g && ctx && n && EC_GROUP_get_order(g,n.get(),ctx)); }
    ~Curve() { table.clear(); BN_CTX_free(ctx); EC_GROUP_free(g); }
    Point point() const { Point p(EC_POINT_new(g), EC_POINT_free); check(bool(p)); return p; }
    Point copy(const EC_POINT* src) const { auto p=point(); check(EC_POINT_copy(p.get(),src)); return p; }
    void build() {
        table.reserve(960);
        auto base=copy(EC_GROUP_get0_generator(g));
        for (int row=0; row<64; ++row) {
            table.push_back(copy(base.get()));
            for (int digit=2; digit<=15; ++digit) {
                auto p=point(); check(EC_POINT_add(g,p.get(),table.back().get(),base.get(),ctx));
                table.push_back(std::move(p));
            }
            if (row<63) for (int bit=0; bit<4; ++bit) check(EC_POINT_dbl(g,base.get(),base.get(),ctx));
        }
        std::vector<EC_POINT*> points;
        for (auto& p:table) points.push_back(p.get());
        check(EC_POINTs_make_affine(g,points.size(),points.data(),ctx));
    }
    void add_generator(EC_POINT* acc, const Bytes& scalar, bool use_table) const {
        check(scalar.size()==32);
        if (!use_table) {
            Num k(BN_bin2bn(scalar.data(),32,nullptr),BN_free); auto t=point();
            check(k && EC_POINT_mul(g,t.get(),k.get(),nullptr,nullptr,ctx));
            check(EC_POINT_add(g,acc,acc,t.get(),ctx)); return;
        }
        for (int i=0; i<32; ++i) {
            unsigned byte=scalar[31-i];
            for (int half=0; half<2; ++half) {
                unsigned digit=(byte>>(4*half))&15;
                if (digit) check(EC_POINT_add(g,acc,acc,table[15*(2*i+half)+digit-1].get(),ctx));
            }
        }
    }
    Bytes encode(const EC_POINT* p) const {
        Bytes out(33); check(EC_POINT_point2oct(g,p,POINT_CONVERSION_COMPRESSED,out.data(),33,ctx)==33); return out;
    }
};
uint64_t cpu() { timespec t; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0); return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec; }
Bytes read_hex(size_t size) {
    std::string text; check(bool(std::cin>>text) && text.size()==2*size); Bytes out;
    for (size_t i=0;i<text.size();i+=2) out.push_back(std::stoul(text.substr(i,2),nullptr,16));
    return out;
}
Bytes digest(const Bytes& data) { Bytes out(32); check(SHA256(data.data(),data.size(),out.data())); return out; }
Bytes tag_prefix(const std::string& name) {
    Bytes a=digest(Bytes(name.begin(),name.end())); Bytes out=a; out.insert(out.end(),a.begin(),a.end()); return out;
}
void append(Bytes& a,const Bytes& b) { a.insert(a.end(),b.begin(),b.end()); }
const Bytes tap_tag=tag_prefix("TapTweak"), challenge_tag=tag_prefix("BIP0340/challenge");
struct Node { Point key; Bytes chain; };
Node derive(const Curve& c,const Node& parent,unsigned index,bool table) {
    Bytes input=c.encode(parent.key.get());
    for (int shift=24;shift>=0;shift-=8) input.push_back((index>>shift)&255);
    unsigned len=0; std::array<unsigned char,64> h;
    check(HMAC(EVP_sha512(),parent.chain.data(),32,input.data(),input.size(),h.data(),&len) && len==64);
    Bytes tweak(h.begin(),h.begin()+32); Num k(BN_bin2bn(tweak.data(),32,nullptr),BN_free);
    check(k && BN_cmp(k.get(),c.n.get())<0); auto child=c.copy(parent.key.get());
    c.add_generator(child.get(),tweak,table); check(EC_POINT_is_at_infinity(c.g,child.get())==0);
    return {std::move(child),Bytes(h.begin()+32,h.end())};
}
using Scripts=std::array<std::vector<Bytes>,2>;
bool claims(const Curve& c,const Node& account,const Scripts& scripts,int count,bool mixed,bool table) {
    std::vector<Node> branches;
    for (int b=0;b<(mixed && count>1 ? 2 : 1);++b) branches.push_back(derive(c,account,b,table));
    for (int i=0;i<count;++i) {
        int b=mixed ? i%2 : 0, j=mixed ? i/2 : i;
        auto leaf=derive(c,branches[b],j,table); Bytes internal=c.encode(leaf.key.get());
        Bytes preimage=tap_tag; preimage.insert(preimage.end(),internal.begin()+1,internal.end());
        Bytes t=digest(preimage); Num k(BN_bin2bn(t.data(),32,nullptr),BN_free); check(k && BN_cmp(k.get(),c.n.get())<0);
        if (internal[0]==3) check(EC_POINT_invert(c.g,leaf.key.get(),c.ctx));
        c.add_generator(leaf.key.get(),t,table); Bytes key=c.encode(leaf.key.get());
        Bytes script={0x51,0x20}; script.insert(script.end(),key.begin()+1,key.end());
        if (script!=scripts[b][j]) return false;
    }
    return true;
}
struct Sig { Bytes x,msg,sig; };
bool verify_sig(const Curve& c,const Sig& v,bool table) {
    auto pk=c.point(), r=c.point(); Bytes enc={2}; append(enc,v.x);
    if (!EC_POINT_oct2point(c.g,pk.get(),enc.data(),enc.size(),c.ctx)) return false;
    Bytes sx(v.sig.begin()+32,v.sig.end()), rx(v.sig.begin(),v.sig.begin()+32);
    Num s(BN_bin2bn(sx.data(),32,nullptr),BN_free); check(bool(s)); if (BN_cmp(s.get(),c.n.get())>=0) return false;
    Bytes data=challenge_tag; append(data,rx); append(data,v.x); append(data,v.msg); Bytes h=digest(data);
    Num e(BN_bin2bn(h.data(),32,nullptr),BN_free); check(e && BN_mod_sub(e.get(),c.n.get(),e.get(),c.n.get(),c.ctx));
    if (table) {
        check(EC_POINT_mul(c.g,r.get(),nullptr,pk.get(),e.get(),c.ctx)); c.add_generator(r.get(),sx,true);
    } else check(EC_POINT_mul(c.g,r.get(),s.get(),pk.get(),e.get(),c.ctx));
    if (EC_POINT_is_at_infinity(c.g,r.get())) return false;
    Bytes actual=c.encode(r.get()); enc.assign(1,2); append(enc,rx); return actual==enc;
}
void test_table(const Curve& c) {
    for (int row=-1;row<64;++row) for (int digit:{1,15}) {
        Bytes scalar(32,0); if (row>=0) scalar[31-row/2]=digit<<(4*(row%2));
        auto a=c.copy(EC_GROUP_get0_generator(c.g)), b=c.copy(a.get());
        c.add_generator(a.get(),scalar,false); c.add_generator(b.get(),scalar,true);
        check(EC_POINT_cmp(c.g,a.get(),b.get(),c.ctx)==0);
    }
}
int main() { try {
    Curve c; uint64_t start=cpu(); c.build(); uint64_t setup=cpu()-start; test_table(c);
    std::cout<<"setup "<<setup<<'\n';
#if OPENSSL_VERSION_NUMBER >= 0x10100000L
    std::cout<<"library "<<OpenSSL_version(OPENSSL_VERSION)<<'\n';
#else
    std::cout<<"library "<<SSLeay_version(SSLEAY_VERSION)<<'\n';
#endif
    Bytes account_key=read_hex(33); Node account={c.point(),read_hex(32)};
    check(EC_POINT_oct2point(c.g,account.key.get(),account_key.data(),33,c.ctx));
    Scripts scripts; for (auto& branch:scripts) for(int i=0;i<255;++i) branch.push_back(read_hex(34));
    std::vector<Sig> sigs; for(int i=0;i<512;++i) sigs.push_back({read_hex(32),read_hex(32),read_hex(64)});
    for (bool table:{false,true}) {
        Sig changed=sigs.back(); changed.msg[0]^=1; check(!verify_sig(c,changed,table));
        scripts[1][126][33]^=1; check(!claims(c,account,scripts,255,true,table)); scripts[1][126][33]^=1;
    }
    const int orders[4][4]={{0,1,3,2},{1,2,0,3},{2,3,1,0},{3,0,2,1}};
    for (int n:{1,16,32,64,255}) for (int mixed=0;mixed<=1;++mixed) {
        int debit=2*n+(mixed && n>1 ? 2 : 1);
        auto run=[&](int arm) {
            if (arm<2) check(claims(c,account,scripts,n,mixed,arm==1));
            else for (int j=0;j<debit;++j) check(verify_sig(c,sigs[j],arm==3));
        };
        for(int arm=0;arm<4;++arm) run(arm);
        for(int trial=0;trial<12;++trial) {
            uint64_t ns[4]={};
            for(int arm:orders[trial%4]) { uint64_t before=cpu(); run(arm); ns[arm]=cpu()-before; }
            std::cout<<"row "<<n<<' '<<mixed<<' '<<debit<<' '<<trial;
            for(auto t:ns) std::cout<<' '<<t;
            std::cout<<'\n';
        }
    }
    return 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
'''


def measure():
    affinity = os.sched_getaffinity(0)
    core = min(affinity)
    os.sched_setaffinity(0, {core})
    if os.sched_getaffinity(0) != {core}:
        raise RuntimeError('CPU affinity mismatch')
    payload = fixture()
    flags = ['-O3', '-std=c++11']
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'measure.cpp'
        exe = source.with_suffix('')
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(source), '-o', str(exe), '-lcrypto'], check=True)
        result = subprocess.run([str(exe)], input=payload, stdout=subprocess.PIPE, check=True)
    lines = result.stdout.decode('ascii').splitlines()
    if len(lines) != 122 or not lines[0].startswith('setup ') or not lines[1].startswith('library '):
        raise ValueError('incomplete native measurement')
    setup = int(lines[0].split()[1])
    if setup <= 0:
        raise ValueError('invalid setup time')
    panels = []
    rows = iter(lines[2:])
    for n in SIZES:
        for mixed in (0, 1):
            debit = 2*n + (2 if mixed and n > 1 else 1)
            samples = {arm: [] for arm in ARMS}
            for trial in range(12):
                label, *values = next(rows).split()
                size, layout, units, idx, *times = map(int, values)
                if (label, size, layout, units, idx) != ('row', n, mixed, debit, trial) or len(times) != 4 or min(times) <= 0:
                    raise ValueError('native trial mismatch')
                for arm, value in zip(ARMS, times):
                    samples[arm].append(value)
            medians = {arm: statistics.median(v) for arm, v in samples.items()}
            comparator = min(ARMS[2:], key=medians.get)
            ref = samples[comparator]
            ratios = {arm: [a/b for a, b in zip(samples[arm], ref)] for arm in ARMS[:2]}
            panels.append({'outputs': n, 'layout': 'mixed' if mixed else 'receive',
                           'allowance_signatures': debit, 'cpu_ns': samples, 'median_cpu_ns': medians,
                           'faster_schnorr_by_panel_median': comparator,
                           'median_paired_claims_to_allowance': {a: statistics.median(v) for a, v in ratios.items()},
                           'trials_over_allowance': {a: sum(x > 1 for x in v) for a, v in ratios.items()},
                           'median_paired_table_to_stock_claims': statistics.median(
                               a/b for a, b in zip(samples['claims_table'], samples['claims_stock']))})
    cpu_model = next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                      if s.startswith('model name')), platform.machine())
    return {'status': 'PASS', 'cpu_model': cpu_model, 'pinned_cpu': core, 'machine': platform.machine(),
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'flags': flags, 'openssl_runtime': lines[1][8:], 'fixture_sha256': hashlib.sha256(payload).hexdigest(),
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'clock': 'CLOCK_THREAD_CPUTIME_ID', 'trial_order': '0132,1203,2310,3021 repeated three times',
            'table_points': 960, 'table_setup_thread_cpu_ns': setup, 'panels': panels,
            'scope': 'Warm public CKD and Taproot script comparison against distinct-key BIP-340 verification. Both claim arms derive distinct branches once per sweep. Table setup is separate. The one-output mixed panel also uses only the receive branch. Debit ratios use the faster Schnorr panel median on this OpenSSL host. No transaction parsing, payment-proof verification or Bitcoin Core timing is included.'}


def main():
    dataset = measure()
    data = (json.dumps(dataset, indent=2, allow_nan=False) + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, prefix=DATASET.stem+'.', delete=False) as handle:
        tmp = Path(handle.name)
        try:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            handle.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        if json.loads(tmp.read_bytes()) != dataset:
            raise ValueError('dataset readback failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    last = dataset['panels'][-1]
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(data).hexdigest(), 'panels': len(dataset['panels']),
                      'table_setup_thread_cpu_ns': dataset['table_setup_thread_cpu_ns'],
                      'largest_mixed_panel': {k: v for k, v in last.items() if k != 'cpu_ns'}}))


if __name__ == '__main__':
    main()
