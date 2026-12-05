"""Time the post-lookup Falcon reference kernel against the installed liboqs verifier.

Run with --replay to verify and remeasure the public corpus saved in the receipt.
Cache construction is outside both timers. Each timed operation includes signature
parsing, HashToPoint, ring arithmetic and the norm check. The cached representation
is internal to this kernel. This does not implement the FE-1 disclosure wire format.
"""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'fe1_cached_evaluation_reference_cost.json'
KEYS, REFS, PASSES = 32, 8, 12
ALGORITHM = 'Falcon-padded-512'

NATIVE = r'''
#include <openssl/evp.h>
#include <dlfcn.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

using Byte = unsigned char;
constexpr int N = 512, Q = 12289, K = 32, R = 8, PASSES = 12;
using Poly = std::array<int,N>;
using Pk = std::array<Byte,897>;
using Msg = std::array<Byte,32>;
using Sig = std::array<Byte,666>;
struct Payment { Msg message; Sig signature; };

void need(bool ok, const char* what) { if (!ok) throw std::runtime_error(what); }
int modpow(int x, int n) {
    int v = 1;
    for (; n; n >>= 1, x = x*x % Q) if (n & 1) v = v*x % Q;
    return v;
}
int residue(int x) { x %= Q; return x < 0 ? x + Q : x; }

struct Ring {
    Poly reverse{}, twist{}, untwist{}, forward{}, backward{};
    Ring() {
        int psi = 2;
        while (psi < Q && modpow(psi,N) != Q-1) ++psi;
        need(psi < Q, "missing primitive root");
        int omega = psi*psi % Q;
        for (int i = 0; i < N; ++i) {
            reverse[i] = (reverse[i >> 1] >> 1) | ((i & 1) * (N/2));
            twist[i] = modpow(psi,i);
            untwist[i] = modpow(twist[i],Q-2) * modpow(N,Q-2) % Q;
        }
        for (int half = 1; half < N; half *= 2) {
            for (int j = 0; j < half; ++j) {
                forward[half+j] = modpow(omega,j*N/(2*half));
                backward[half+j] = modpow(forward[half+j],Q-2);
            }
        }
    }
    void transform(Poly& a, const Poly& table) const {
        for (int i = 0; i < N; ++i) if (i < reverse[i]) std::swap(a[i],a[reverse[i]]);
        for (int half = 1; half < N; half *= 2) {
            for (int base = 0; base < N; base += 2*half) {
                for (int j = 0; j < half; ++j) {
                    int u = a[base+j], v = a[base+j+half]*table[half+j] % Q;
                    int sum = u+v, diff = u-v;
                    a[base+j] = sum >= Q ? sum-Q : sum;
                    a[base+j+half] = diff < 0 ? diff+Q : diff;
                }
            }
        }
    }
    Poly evaluations(const Poly& a) const {
        Poly out;
        for (int i = 0; i < N; ++i) out[i] = residue(a[i]*twist[i]);
        transform(out,forward);
        return out;
    }
    Poly product(const Poly& s, const Poly& cached) const {
        Poly p = evaluations(s);
        for (int i = 0; i < N; ++i) p[i] = p[i]*cached[i] % Q;
        transform(p,backward);
        for (int i = 0; i < N; ++i) p[i] = p[i]*untwist[i] % Q;
        return p;
    }
};

struct Bits {
    const Byte* data;
    size_t at, limit;
    unsigned get(int n) {
        need(at + n <= limit, "truncated fixture operand");
        unsigned v = 0;
        while (n--) { v = 2*v + ((data[at/8] >> (7-at%8)) & 1); ++at; }
        return v;
    }
};
Poly decode_key(const Pk& pk) {
    need(pk[0] == 9, "unexpected public key header");
    Bits b{pk.data()+1,0,896*8};
    Poly a;
    for (int& x : a) { x = b.get(14); need(x < Q,"public coefficient range"); }
    return a;
}
bool decode_signature(const Sig& sig, Poly& s) {
    if (sig[0] != 0x39) return false;
    Bits b{sig.data()+41,0,(sig.size()-41)*8};
    for (int& x : s) {
        if (b.limit-b.at < 9) return false;
        int negative = b.get(1), value = b.get(7);
        for (;;) {
            if (b.at == b.limit) return false;
            if (b.get(1)) break;
            value += 128;
            if (value > 2047) return false;
        }
        if (negative && !value) return false;
        x = negative ? -value : value;
    }
    while ((b.at & 7) && b.at < b.limit) if (b.get(1)) return false;
    return std::all_of(b.data+b.at/8,b.data+b.limit/8,[](Byte x){return x == 0;});
}
Poly point(const Msg& message, const Sig& sig) {
    using Ctx = std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)>;
    std::vector<Byte> bytes(1280);
    for (;;) {
        Ctx ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
        need(ctx && EVP_DigestInit_ex(ctx.get(),EVP_shake256(),nullptr) &&
             EVP_DigestUpdate(ctx.get(),sig.data()+1,40) &&
             EVP_DigestUpdate(ctx.get(),message.data(),message.size()) &&
             EVP_DigestFinalXOF(ctx.get(),bytes.data(),bytes.size()),"SHAKE256 failure");
        Poly result;
        int count = 0;
        for (size_t i = 0; i < bytes.size(); i += 2) {
            int w = 256*bytes[i] + bytes[i+1];
            if (w < 5*Q) { result[count++] = w%Q; if (count == N) return result; }
        }
        bytes.resize(bytes.size()*2);
    }
}
bool cached_verify(const Ring& ring, const Poly& key, const Msg& message, const Sig& sig) {
    Poly s;
    if (!decode_signature(sig,s)) return false;
    Poly c = point(message,sig), p = ring.product(s,key);
    int64_t norm = 0;
    for (int i = 0; i < N; ++i) {
        int x = c[i]-p[i];
        if (x > Q/2) x -= Q;
        if (x < -Q/2) x += Q;
        norm += x*x + s[i]*s[i];
    }
    return norm <= 34034726;
}
void check_product(const Ring& ring, const Poly& key, const Poly& cached, const Sig& sig) {
    Poly s;
    need(decode_signature(sig,s),"fixture signature decoding");
    std::array<int64_t,N> slow{};
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
        int k = i+j, v = key[i]*s[j];
        slow[k%N] += k < N ? v : -v;
    }
    Poly p = ring.product(s,cached);
    for (int i = 0; i < N; ++i) need(p[i] == residue(int(slow[i]%Q)),"ring product mismatch");
}
uint64_t cpu_ns() {
    timespec t;
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000 + t.tv_nsec;
}
template<class T> T symbol(void* lib, const char* name) {
    auto p = dlsym(lib,name); need(p != nullptr,name); return reinterpret_cast<T>(p);
}
template<class T> void read_array(T& a) {
    need(std::fread(a.data(),1,a.size(),stdin)==a.size(),"truncated corpus");
}
int main(int argc, char** argv) try {
    need(argc==2,"expected loaded liboqs path");
    void* lib = dlopen(argv[1],RTLD_NOW | RTLD_LOCAL);
    need(lib != nullptr,"loading installed liboqs");
    struct OqsSig;
    auto create = symbol<OqsSig*(*)(const char*)>(lib,"OQS_SIG_new");
    auto release = symbol<void(*)(OqsSig*)>(lib,"OQS_SIG_free");
    auto verify = symbol<int(*)(const OqsSig*,const Byte*,size_t,const Byte*,size_t,const Byte*)>(lib,"OQS_SIG_verify");
    std::unique_ptr<OqsSig,decltype(release)> alg(create("Falcon-padded-512"),release);
    need(alg != nullptr,"Falcon-padded-512 unavailable");
    Ring ring;
    std::array<Pk,K> keys;
    std::array<Poly,K> coefficients, cache;
    for (int k = 0; k < K; ++k) {
        read_array(keys[k]); coefficients[k] = decode_key(keys[k]); cache[k] = ring.evaluations(coefficients[k]);
    }
    std::vector<Payment> payments(K*R);
    for (auto& p : payments) { read_array(p.message); read_array(p.signature); }
    need(std::fgetc(stdin)==EOF,"trailing corpus bytes");
    auto stock = [&](int k,const Msg& m,const Sig& s) {
        return verify(alg.get(),m.data(),m.size(),s.data(),s.size(),keys[k].data())==0;
    };
    for (int i = 0; i < K*R; ++i) {
        int k = i%K;
        const auto& p = payments[i];
        if (i < K) check_product(ring,coefficients[k],cache[k],p.signature);
        need(stock(k,p.message,p.signature) && cached_verify(ring,cache[k],p.message,p.signature),"valid payment rejected");
        Msg changed = p.message; changed[0] ^= 1;
        need(!stock(k,changed,p.signature) && !cached_verify(ring,cache[k],changed,p.signature),"changed message accepted");
    }
    auto timed = [&](bool use_cache) {
        int accepted = 0;
        uint64_t start = cpu_ns();
        for (int i = 0; i < K*R; ++i) {
            const auto& p = payments[i]; int k = i%K;
            accepted += use_cache ? cached_verify(ring,cache[k],p.message,p.signature) : stock(k,p.message,p.signature);
        }
        uint64_t ns = cpu_ns()-start;
        need(accepted==K*R && ns>0,"timed pass failed"); return ns;
    };
    std::cout << "[";
    for (int pass = 0; pass < PASSES; ++pass) {
        bool first_cached = (pass%2)==1;
        auto first = timed(first_cached); auto second = timed(!first_cached);
        if (pass) std::cout << ',';
        std::cout << '[' << (first_cached ? second : first) << ',' << (first_cached ? first : second) << ']';
    }
    std::cout << "]\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def public_corpus():
    rows = [[] for _ in range(REFS)]
    keys = []
    for k in range(KEYS):
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            if len(pk) != 897 or pk in keys:
                raise ValueError('unexpected or duplicate public key')
            keys.append(pk)
            for r, row in enumerate(rows):
                message = hashlib.sha256(b'Sitoshi/FE1/reference-kernel/v1' + bytes([k, r]) + pk).digest()
                signature = signer.sign(message)
                if len(signature) != 666 or not signer.verify(message, signature, pk):
                    raise ValueError('failed public fixture generation')
                row.append(message + signature)
    return b''.join(keys) + b''.join(item for row in rows for item in row)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'expected one loaded liboqs shared object, found {paths}')
    return paths.pop()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    prior = None
    if args.replay or DATASET.exists():
        prior = json.loads(DATASET.read_text())
        corpus = base64.b64decode(prior['public_corpus_b64'], validate=True)
        if digest(corpus) != prior['fixture_sha256'] or prior['schema'] != 1:
            raise ValueError('invalid receipt or fixture digest')
    else:
        corpus = public_corpus()
    if len(corpus) != KEYS*897 + KEYS*REFS*(32+666):
        raise ValueError('unexpected public corpus length')
    library = loaded_oqs()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    flags = ['-O3', '-std=c++11']
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'reference.cpp'
        binary = source.with_suffix('')
        source.write_text(NATIVE)
        subprocess.run(['g++', *flags, str(source), '-o', str(binary), '-lcrypto', '-ldl'], check=True)
        run = subprocess.run([str(binary), str(library)], input=corpus, stdout=subprocess.PIPE, check=True)
        pairs = json.loads(run.stdout)
    if len(pairs) != PASSES or any(len(p) != 2 or any(type(t) is not int or t <= 0 for t in p) for p in pairs):
        raise ValueError('incomplete timing series')
    count = KEYS * REFS
    ratios = [cached / stock for stock, cached in pairs]
    summary = {
        'stock_median_us_per_reference': statistics.median(p[0] for p in pairs) / (count * 1000),
        'cached_median_us_per_reference': statistics.median(p[1] for p in pairs) / (count * 1000),
        'paired_cached_over_stock_min_median_max': [min(ratios), statistics.median(ratios), max(ratios)],
        'paired_passes_at_or_below_stock': sum(r <= 1 for r in ratios),
    }
    if prior is None:
        cpu_model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine())
        receipt = {
            'schema': 1, 'proposal': 'sit-bip-0304-falcon-evaluation-committed-key',
            'fixture_sha256': digest(corpus), 'public_corpus_b64': base64.b64encode(corpus).decode('ascii'),
            'layout': '32 packed public keys, then 8 rounds of 32 (message, padded signature) records in key order',
            'native_source_sha256': digest(NATIVE.encode()), 'driver_sha256': digest(Path(__file__).read_bytes()),
            'liboqs_sha256': digest(library.read_bytes()), 'liboqs_path': str(library),
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'flags': flags, 'cpu': cpu_model, 'logical_cpu': core, 'kernel': platform.release(),
            'clock': 'CLOCK_THREAD_CPUTIME_ID', 'pass_order': 'stock first on zero-based even passes',
            'columns': ['stock_ns_for_256', 'cached_ns_for_256'], 'raw_pairs': pairs,
            'checks': {'valid_per_backend': count, 'changed_messages_rejected_per_backend': count, 'schoolbook_products': KEYS},
            'scope': 'Warm post-lookup kernel. Stock receives packed keys. Candidate receives local NTT evaluations. Both parse each signature and hash each message. No replay of disclosure, lookup, transaction parsing or block validation.',
            'summary': summary,
        }
        DATASET.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False) as f:
            tmp = Path(f.name)
            json.dump(receipt, f, separators=(',', ':'))
            f.write('\n')
        try:
            os.link(tmp, DATASET)
        finally:
            tmp.unlink()
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'replay': prior is not None,
                      'fixture_sha256': digest(corpus), 'summary': summary}))


if __name__ == '__main__':
    main()
