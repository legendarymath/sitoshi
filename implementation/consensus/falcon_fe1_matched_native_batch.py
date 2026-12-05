"""Compare two Falcon acceptance paths after witness decoding on one Linux CPU.

The direct control receives decoded h and its standard packed public key. FE-1
receives decoded s1 and any missing evaluations. Both receive decoded s2 and
hash-to-point c. Each invocation checks the norm and hashes its commitment.
Key generation, decoding, hash-to-point, fixture checks and setup are untimed.
The direct control does not measure the FD-1 radix decoder. Rows represent
independent payments, not a serialized Bitcoin block or an IBD workload.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import tempfile

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon_fe1_matched_native_batch.json'
ALGORITHM = 'Falcon-padded-512'
COUNT = 1024
Q = 12289
SCHEMA = 'falcon-fe1-matched-native-v1'

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <openssl/sha.h>

constexpr int N = 512, Q = 12289;
using Poly = std::array<uint16_t, N>;
using Packed = std::array<unsigned char, 897>;
using Digest = std::array<unsigned char, 32>;
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
              "native fixture reader requires a little-endian target");
void need(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
int mul(int a, int b) { return a*b % Q; }
int power(int a, int n) {
    int r = 1;
    while (n) { if (n & 1) r = mul(r,a); a = mul(a,a); n >>= 1; }
    return r;
}
int centered(int a) { return a > Q/2 ? a-Q : a; }
struct Transform {
    Poly twist{}, untwist{}, roots{}, inverse_roots{}, reversed{};
    Transform() {
        need(power(49,N) == Q-1, "wrong twist order");
        const int inverse_n = power(N,Q-2);
        for (int i=0; i<N; ++i) {
            twist[i] = power(49,i);
            untwist[i] = mul(power(power(49,Q-2),i), inverse_n);
            roots[i] = power(mul(49,49),i);
            inverse_roots[i] = power(roots[i],Q-2);
            int j=i, r=0;
            for (int k=0; k<9; ++k) { r=(r<<1)|(j&1); j>>=1; }
            reversed[i]=r;
        }
    }
    void apply(Poly& a, bool inverse=false) const {
        if (!inverse) for (int i=0; i<N; ++i) a[i]=mul(a[i],twist[i]);
        for (int i=0; i<N; ++i) if (i<reversed[i]) std::swap(a[i],a[reversed[i]]);
        const auto& table = inverse ? inverse_roots : roots;
        for (int span=2; span<=N; span*=2) {
            int half=span/2, step=N/span;
            for (int base=0; base<N; base+=span) for (int j=0; j<half; ++j) {
                int u=a[base+j], v=mul(a[base+j+half],table[j*step]);
                a[base+j]=u+v>=Q ? u+v-Q : u+v;
                a[base+j+half]=u<v ? u-v+Q : u-v;
            }
        }
        if (inverse) for (int i=0; i<N; ++i) a[i]=mul(a[i],untwist[i]);
    }
};
const Transform transform;
Digest hash(const Packed& wire) {
    Digest out{};
    need(SHA256(wire.data(),wire.size(),out.data()) != nullptr,"SHA256");
    return out;
}
Packed pack(const Poly& h, unsigned char domain) {
    Packed out{};
    out[0]=domain;
    uint32_t acc=0;
    int bits=0, pos=1;
    for (auto value:h) {
        acc=(acc<<14)|value; bits+=14;
        while (bits>=8) { bits-=8; out[pos++]=static_cast<unsigned char>(acc>>bits); }
    }
    need(pos==897 && bits==0,"pack14 length");
    return out;
}
struct Row {
    Poly h{}, s2{}, c{}, s1{};
    Packed public_key{};
    Digest direct_id{}, eval_id{};
    std::vector<uint16_t> tail;
};
Poly first_coordinate(const Row& row) {
    Poly h=row.h, x=row.s2;
    transform.apply(h); transform.apply(x);
    for (int i=0; i<N; ++i) h[i]=mul(h[i],x[i]);
    transform.apply(h,true);
    for (int i=0; i<N; ++i) h[i]=(row.c[i]+Q-h[i])%Q;
    return h;
}
bool short_pair(const Poly& a, const Poly& b) {
    int64_t sum=0;
    for (int i=0; i<N; ++i) {
        int x=centered(a[i]), y=centered(b[i]);
        sum+=x*x+y*y;
    }
    return sum<=34034726;
}
bool direct(const Row& row) {
    if (hash(row.public_key)!=row.direct_id) return false;
    return short_pair(first_coordinate(row),row.s2);
}
bool recovered(const Row& row) {
    if (!short_pair(row.s1,row.s2)) return false;
    Poly x=row.s2, y{}, prefix{};
    for (int i=0; i<N; ++i) y[i]=(row.c[i]+Q-row.s1[i])%Q;
    transform.apply(x); transform.apply(y);
    int product=1;
    for (int i=0; i<N; ++i) {
        prefix[i]=product;
        if (x[i]) product=mul(product,x[i]);
    }
    int inverse=power(product,Q-2);
    size_t tail_pos=row.tail.size();
    for (int i=N-1; i>=0; --i) {
        if (x[i]) {
            y[i]=mul(y[i],mul(prefix[i],inverse));
            inverse=mul(inverse,x[i]);
        } else {
            if (y[i] || !tail_pos) return false;
            y[i]=row.tail[--tail_pos];
        }
    }
    return !tail_pos && hash(pack(y,0xe1))==row.eval_id;
}
void prepare(Row& row, bool independent) {
    need(pack(row.h,9)==row.public_key,"public key representation");
    Poly h=row.h, x=row.s2;
    transform.apply(h); transform.apply(x);
    if (independent) {
        for (int i=0; i<N; ++i) {
            int point=power(49,2*i+1), expected=0;
            for (int j=N-1; j>=0; --j) expected=(mul(expected,point)+row.h[j])%Q;
            need(h[i]==expected,"evaluation order differs from Horner");
        }
    }
    for (int i=0; i<N; ++i) if (!x[i]) row.tail.push_back(h[i]);
    row.s1=first_coordinate(row);
    row.direct_id=hash(row.public_key);
    row.eval_id=hash(pack(h,0xe1));
    need(direct(row) && recovered(row),"valid payment failed");
    row.eval_id[0]^=1; row.direct_id[0]^=1;
    need(!direct(row) && !recovered(row),"commitment check failed");
    row.eval_id[0]^=1; row.direct_id[0]^=1;
    if (!row.tail.empty()) {
        auto saved=row.tail.back(); row.tail.pop_back();
        need(!recovered(row),"missing tail accepted"); row.tail.push_back(saved);
    }
}
int64_t cpu_ns() {
    timespec t{};
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return int64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
int64_t batch(const std::vector<Row>& rows, bool recover) {
    auto start=cpu_ns();
    size_t accepted=0;
    if (recover) for (const auto& r:rows) accepted+=recovered(r);
    else for (const auto& r:rows) accepted+=direct(r);
    auto elapsed=cpu_ns()-start;
    need(accepted==rows.size() && elapsed>0,"batch verification failed");
    return elapsed;
}
template<class A> void read_array(std::ifstream& in,A& a) {
    in.read(reinterpret_cast<char*>(a.data()),sizeof(a));
    need(bool(in),"short fixture");
}
int main(int argc, char** argv) try {
    need(argc==2,"expected fixture path");
    std::ifstream in(argv[1],std::ios::binary);
    std::vector<Row> rows(1024);
    size_t exceptional=0;
    for (size_t i=0; i<rows.size(); ++i) {
        auto& r=rows[i];
        read_array(in,r.public_key); read_array(in,r.h); read_array(in,r.s2); read_array(in,r.c);
        prepare(r,i<2); exceptional+=!r.tail.empty();
    }
    need(in.peek()==std::ifstream::traits_type::eof(),"extra fixture bytes");
    batch(rows,false); batch(rows,true);
    std::cout << "{\"exceptional_payments\":" << exceptional << ",\"passes\":[";
    for (int i=0; i<12; ++i) {
        bool recover_first=i%2;
        auto first=batch(rows,recover_first), second=batch(rows,!recover_first);
        if (i) std::cout << ',';
        std::cout << "{\"recover_first\":" << (recover_first?"true":"false")
                  << ",\"direct_ns\":" << (recover_first?second:first)
                  << ",\"recover_ns\":" << (recover_first?first:second) << '}';
    }
    std::cout << "]}\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
'''


def need(ok, message):
    if not ok:
        raise ValueError(message)


def payment(index):
    return hashlib.sha256(b'Sitoshi/FE1/matched-native/v1' + struct.pack('>I', index)).digest()


def generate():
    fixtures = []
    for index in range(COUNT):
        with oqs.Signature(ALGORITHM) as signer:
            key = signer.generate_keypair()
            signature = signer.sign(payment(index))
        fixtures.append(base64.b64encode(key + signature).decode('ascii'))
    return fixtures


def decode_key(key):
    need(len(key) == 897 and key[0] == 9, 'public key header')
    value = int.from_bytes(key[1:], 'big')
    h = [(value >> (14 * i)) & 16383 for i in reversed(range(512))]
    need(max(h) < Q, 'noncanonical public key')
    return h


def decode_signature(signature):
    need(len(signature) == 666 and signature[0] == 0x39, 'signature header')
    bits = ''.join(format(b, '08b') for b in signature[41:])
    pos, coeffs = 0, []
    for _ in range(512):
        need(pos + 8 <= len(bits), 'short coefficient')
        prefix = int(bits[pos:pos + 8], 2)
        pos += 8
        end = bits.find('1', pos)
        need(pos <= end < pos + 16, 'invalid unary coefficient')
        magnitude = (prefix & 127) + 128 * (end - pos)
        need(magnitude or prefix < 128, 'negative zero')
        coeffs.append((-magnitude if prefix & 128 else magnitude) % Q)
        pos = end + 1
    need('1' not in bits[pos:], 'nonzero signature padding')
    return coeffs


def challenge(nonce, msg):
    shake = hashlib.shake_256(nonce + msg)
    length = 1280
    while True:
        words = struct.iter_unpack('>H', shake.digest(length))
        result = [v % Q for (v,) in words if v < 5 * Q]
        if len(result) >= 512:
            return result[:512]
        length *= 2


def write_workload(fixtures, path):
    need(len(fixtures) == COUNT, 'fixture count')
    keys = set()
    corpus = hashlib.sha256()
    with path.open('wb') as out, oqs.Signature(ALGORITHM) as verifier:
        for i, encoded in enumerate(fixtures):
            wire = base64.b64decode(encoded, validate=True)
            need(len(wire) == 1563, 'fixture length')
            key, sig, msg = wire[:897], wire[897:], payment(i)
            need(key not in keys, 'duplicate payment key')
            keys.add(key)
            need(verifier.verify(msg, sig, key), 'stock Falcon rejected payment')
            need(not verifier.verify(payment(i + COUNT), sig, key), 'stock digest control')
            h, s2, c = decode_key(key), decode_signature(sig), challenge(sig[1:41], msg)
            out.write(key)
            out.write(struct.pack('<1536H', *h, *s2, *c))
            corpus.update(msg + wire)
    return corpus.hexdigest()


def summarize(run):
    passes = run['passes']
    need(len(passes) == 12, 'pass count')
    need(0 <= run['exceptional_payments'] <= COUNT, 'invalid exceptional count')
    for i, p in enumerate(passes):
        need(p['recover_first'] is bool(i % 2), 'pass order')
        need(all(type(p[k]) is int and p[k] > 0 for k in ('direct_ns', 'recover_ns')), 'CPU samples')
    ratios = [p['recover_ns'] / p['direct_ns'] for p in passes]
    return {
        'direct_median_us_per_payment': statistics.median(p['direct_ns'] for p in passes) / (1000 * COUNT),
        'recover_median_us_per_payment': statistics.median(p['recover_ns'] for p in passes) / (1000 * COUNT),
        'paired_recover_over_direct_min_median_max': [min(ratios), statistics.median(ratios), max(ratios)],
        'exceptional_payments': run['exceptional_payments'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if args.replay:
        receipt = json.loads(DATA.read_text())
        need(receipt['schema'] == SCHEMA and receipt['source_sha256'] == source_hash, 'receipt identity')
        need(summarize(receipt['native_run']) == receipt['summary'], 'stored sample summary')
        fixtures = receipt['public_key_and_signature_base64']
    else:
        fixtures = generate()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        src, exe, frames = tmp / 'bench.cpp', tmp / 'bench', tmp / 'public.bin'
        src.write_text(NATIVE)
        flags = ['-O3', '-std=c++11']
        subprocess.run(['g++', *flags, str(src), '-o', str(exe), '-lcrypto'], check=True)
        corpus = write_workload(fixtures, frames)
        if args.replay:
            need(corpus == receipt['corpus_sha256'], 'public corpus hash')
        run = json.loads(subprocess.check_output([str(exe), str(frames)], text=True))
    summary = summarize(run)
    if args.replay:
        need(run['exceptional_payments'] == receipt['native_run']['exceptional_payments'], 'replay tail count')
    else:
        receipt = {
            'schema': SCHEMA, 'source_sha256': source_hash, 'algorithm': ALGORITHM,
            'corpus_sha256': corpus, 'payments': COUNT, 'public_key_and_signature_base64': fixtures,
            'native_run': run, 'summary': summary, 'platform': platform.platform(), 'pinned_cpu': cpu,
            'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unavailable'),
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'compiler_flags': flags, 'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
            'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else 'unreported',
            'scope': __doc__.strip(),
        }
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False) as out:
            json.dump(receipt, out, separators=(',', ':'), allow_nan=False)
            out.write('\n')
            temp_path = Path(out.name)
        temp_path.replace(DATA)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'replay': args.replay, 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    main()
