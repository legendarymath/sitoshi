"""Matched post-sighash verification of two 0414 profiles and committed-key ML-DSA.

Run from any directory with the council venv active. The default run stores its
public fixtures and raw timings. --replay checks those same authorizations again.
The chain address and endpoint commitment below are explicit benchmark choices.
"""
import argparse
import functools
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import secrets
import statistics
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'winternitz_0414_committed_payment_verify.json'
SCHEMA = '0414-committed-payment-v1'
PROFILES = ((8, 100, 541), (4, 128, 241))
N = 64
REPEATS = 8
NAMES = ('radix8', 'radix4', 'mldsa44')
TAG = hashlib.sha256(b'SIT0414/enc').digest()


def sha(data):
    return hashlib.sha256(data).digest()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def prefix_table(w, length, total):
    # Row k holds inclusive prefix sums of the coefficients of (1+...+x^(w-1))^k.
    deficit = length * (w - 1) - total
    coef = [1] + [0] * deficit
    wire = bytearray()
    for _ in range(length):
        prefix = list(itertools.accumulate(coef))
        for value in prefix:
            wire.extend(value.to_bytes(32, 'big'))
        coef = [v - (prefix[i - w] if i >= w else 0) for i, v in enumerate(prefix)]
    need(coef[deficit] >= 1 << 240, 'profile has too few codewords')
    return wire


@functools.lru_cache(maxsize=None)
def coefficient(w, k, d):
    # Independent signing oracle by inclusion-exclusion, with no prefix table.
    if d < 0 or d > (w - 1) * k:
        return 0
    if k == 0:
        return int(d == 0)
    return sum((-1)**j * math.comb(k, j) * math.comb(d - w*j + k - 1, k - 1)
               for j in range(min(k, d // w) + 1))


def oracle_digits(w, length, total, key, msg):
    rank = int.from_bytes(sha(TAG + TAG + key + msg)[:30], 'big')
    left = length * (w - 1) - total
    digits = []
    for k in reversed(range(length)):
        for digit in range(w):
            suffix = left - (w - 1 - digit)
            count = coefficient(w, k, suffix)
            if rank < count:
                left = suffix
                digits.append(digit)
                break
            rank -= count
        else:
            raise ValueError('rank outside layer')
    need(rank == left == 0 and sum(digits) == total, 'oracle unrank')
    return digits


def ots_fixture(profile, msg):
    w, length, total = profile
    nonce = secrets.token_bytes(16)
    seed = sha(nonce)
    chains = []
    for i in range(length):
        chain = [secrets.token_bytes(32)]
        for step in range(w - 1):
            chain.append(sha(seed + struct.pack('>II', i, step) + chain[-1]))
        chains.append(chain)
    root = sha(nonce + b''.join(c[-1] for c in chains))
    digits = oracle_digits(w, length, total, root, msg)
    return root + nonce + b''.join(c[digit] for c, digit in zip(chains, digits))


def fixtures():
    import oqs
    records = []
    for i in range(N):
        # Synthetic payment contexts. Every verifier receives the same 32 bytes.
        msg = sha(b'Sitoshi/0414/committed-payment/v1' + struct.pack('>I', i))
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            need(len(pk) == 1312 and len(sig) == 2420, 'ML-DSA-44 lengths')
        records.append((msg + b''.join(ots_fixture(p, msg) for p in PROFILES)
                        + sha(pk) + pk + sig).hex())
    return records


CPP = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#include <time.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>

using Byte = unsigned char;
using Hash = std::array<Byte,32>;
using Word = std::array<uint64_t,4>; // Most significant limb first.
using Bytes = std::vector<Byte>;
void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
void read_exact(std::istream& in, Byte* dst, size_t n) {
    in.read(reinterpret_cast<char*>(dst), n);
    check(bool(in), "short binary fixture");
}
Hash hash(const Byte* p, size_t n) {
    Hash out;
    SHA256_CTX ctx;
    SHA256_Init(&ctx); SHA256_Update(&ctx,p,n); SHA256_Final(out.data(),&ctx);
    return out;
}
Word word(const Byte* p) {
    Word out{};
    for (unsigned i=0; i<32; ++i) out[i/8]=(out[i/8]<<8)|p[i];
    return out;
}
Word subtract(Word a, const Word& b) {
    uint64_t borrow=0;
    for (int i=3; i>=0; --i) {
        uint64_t x=a[i];
        a[i]=x-b[i]-borrow;
        borrow=(x<b[i]) || (borrow && x==b[i]);
    }
    check(!borrow,"prefix underflow");
    return a;
}
void be32(Byte* p, unsigned value) {
    for (int i=3; i>=0; --i) { p[i]=static_cast<Byte>(value); value>>=8; }
}
struct Profile {
    int w, len, deficit;
    std::vector<Word> table;
    Profile(int radix,int count,int remaining,std::istream& in)
        : w(radix),len(count),deficit(remaining),table(count*(remaining+1)) {
        Hash buf;
        for (auto& cell: table) { read_exact(in,buf.data(),32); cell=word(buf.data()); }
    }
    Word prefix(int k,int d) const {
        return d<0 ? Word{} : table[k*(deficit+1)+d];
    }
};
struct Payment { Hash msg; std::array<Bytes,3> body; };
const Hash tag=hash(reinterpret_cast<const Byte*>("SIT0414/enc"),11);

bool ots(const Profile& p,const Hash& msg,const Bytes& body) {
    const Byte* key=body.data();
    const Byte* nonce=key+32;
    const Byte* openings=nonce+16;
    Byte encoded[128];
    std::memcpy(encoded,tag.data(),32); std::memcpy(encoded+32,tag.data(),32);
    std::memcpy(encoded+64,key,32); std::memcpy(encoded+96,msg.data(),32);
    Hash digest=hash(encoded,sizeof(encoded));
    Hash rank_bytes{};
    std::memcpy(rank_bytes.data()+2,digest.data(),30);
    Word rank=word(rank_bytes.data());
    Byte step_msg[72];
    Hash seed=hash(nonce,16);
    std::memcpy(step_msg,seed.data(),32);
    SHA256_CTX endpoints;
    SHA256_Init(&endpoints); SHA256_Update(&endpoints,nonce,16);
    int left=p.deficit;
    for (int i=0; i<p.len; ++i) {
        int k=p.len-1-i, base=left-(p.w-1);
        Word offset=p.prefix(k,base-1);
        int lo=0, hi=p.w-1;
        while (lo<hi) {
            int mid=(lo+hi)/2;
            if (rank<subtract(p.prefix(k,base+mid),offset)) hi=mid;
            else lo=mid+1;
        }
        rank=subtract(rank,subtract(p.prefix(k,base+lo-1),offset));
        left=base+lo;
        if (left<0) return false;
        be32(step_msg+32,i);
        std::memcpy(step_msg+40,openings+32*i,32);
        for (int step=lo; step<p.w-1; ++step) {
            be32(step_msg+36,step);
            Hash next=hash(step_msg,sizeof(step_msg));
            std::memcpy(step_msg+40,next.data(),32);
        }
        SHA256_Update(&endpoints,step_msg+40,32);
    }
    Hash result;
    SHA256_Final(result.data(),&endpoints);
    return left==0 && rank==Word{} && std::memcmp(key,result.data(),32)==0;
}
uint64_t thread_ns() {
    timespec t; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
int main(int argc,char** argv) {
    try {
        check(argc==4,"usage: bench tables fixtures count");
        std::ifstream tables(argv[1],std::ios::binary), input(argv[2],std::ios::binary);
        Profile p8(8,100,159,tables), p4(4,128,143,tables);
        check(tables.peek()==EOF,"trailing table");
        int n=std::stoi(argv[3]); check(n==64,"payment count");
        std::vector<Payment> payments(n);
        const int sizes[]={32+16+3200,32+16+4096,32+1312+2420};
        for (auto& pay: payments) {
            read_exact(input,pay.msg.data(),32);
            for (int m=0; m<3; ++m) {
                auto& b=pay.body[m]; b.resize(sizes[m]); read_exact(input,b.data(),b.size());
            }
        }
        check(input.peek()==EOF,"trailing payment");
        std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> ml(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free);
        check(ml && ml->length_public_key==1312 && ml->length_signature==2420,"liboqs mechanism");
        auto verify=[&](int mode,const Hash& msg,const Bytes& b) -> bool {
            if (mode<2) return ots(mode==0?p8:p4,msg,b);
            const Byte* pk=b.data()+32;
            Hash commitment=hash(pk,1312);
            return !std::memcmp(b.data(),commitment.data(),32) &&
                OQS_SIG_verify(ml.get(),msg.data(),32,pk+1312,2420,pk)==OQS_SUCCESS;
        };
        for (const auto& pay: payments) for (int m=0; m<3; ++m) {
            const Bytes& b=pay.body[m];
            check(verify(m,pay.msg,b),"positive control");
            Hash other=pay.msg; other[0]^=1;
            check(!verify(m,other,b),"changed payment accepted");
            Bytes edited=b; edited.back()^=1;
            check(!verify(m,pay.msg,edited),"changed signature accepted");
            edited=b; edited[0]^=1;
            check(!verify(m,pay.msg,edited),"changed commitment accepted");
        }
        std::cout << OQS_version() << std::endl << OpenSSL_version(OPENSSL_VERSION) << std::endl;
        std::array<int,3> order{{0,1,2}};
        int round=0;
        do {
            std::array<uint64_t,3> elapsed{};
            for (int m: order) {
                uint64_t start=thread_ns();
                for (int repeat=0; repeat<8; ++repeat) for (int i=0; i<n; ++i) {
                    const auto& pay=payments[(i+repeat+round)%n];
                    check(verify(m,pay.msg,pay.body[m]),"timed signature rejected");
                }
                elapsed[m]=thread_ns()-start;
            }
            std::cout << elapsed[0] << ' ' << elapsed[1] << ' ' << elapsed[2] << std::endl;
            ++round;
        } while (std::next_permutation(order.begin(),order.end()));
        return 0;
    } catch (const std::exception& e) { std::cerr<<e.what()<<std::endl; return 1; }
}
'''


def measure(records):
    need(len(records) == N, 'record count')
    record_size = 32 + (32+16+3200) + (32+16+4096) + (32+1312+2420)
    decoded = [bytes.fromhex(r) for r in records]
    need(all(len(r) == record_size for r in decoded), 'fixture framing')
    need(len({r[:32] for r in decoded}) == N, 'distinct messages')
    for offset in (32, 32+3248, 32+3248+4144):
        need(len({r[offset:offset+32] for r in decoded}) == N, 'distinct keys per scheme')
    tables = b''.join(prefix_table(*p) for p in PROFILES)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    flags = ['-std=c++11', '-O3', '-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-pthread']
    modes = {'native': None}
    if platform.machine().lower() in ('amd64', 'x86_64'):
        modes['openssl_no_sha_ni_requested'] = ':~0x20000000'
    results = {}
    with tempfile.TemporaryDirectory(prefix='sit0414-payment-') as work:
        tmp = Path(work)
        src, exe, tab, fix = [tmp / name for name in ('verify.cpp', 'verify', 'tables', 'public')]
        src.write_text(CPP, encoding='utf-8')
        fix.write_bytes(b''.join(decoded))
        tab.write_bytes(tables)
        subprocess.run(['g++', str(src), '-o', str(exe), *flags], check=True)
        for name, mask in modes.items():
            env = os.environ.copy()
            env.pop('OPENSSL_ia32cap', None)
            if mask:
                env['OPENSSL_ia32cap'] = mask
            lines = subprocess.check_output([str(exe), str(tab), str(fix), str(N)], env=env, text=True).splitlines()
            need(len(lines) == 8, 'missing timing round or backend version')
            times = [list(map(int, line.split())) for line in lines[2:]]
            need(all(len(row) == 3 and min(row) > 0 for row in times), 'bad native times')
            results[name] = {'liboqs': lines[0], 'openssl': lines[1], 'openssl_ia32cap': mask,
                             'raw_thread_ns': times, 'summary': {
                                 scheme: {'median_us_per_check': statistics.median(r[j] for r in times)/(N*REPEATS*1000),
                                          'median_paired_ratio_to_mldsa44': statistics.median(r[j]/r[2] for r in times)}
                                 for j, scheme in enumerate(NAMES)}}
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')
    cpu_record = next((block for block in cpuinfo if block.splitlines() and block.splitlines()[0].split(':')[-1].strip() == str(cpu)), '')
    return {'pinned_cpu': cpu, 'cpuinfo': cpu_record, 'kernel': platform.release(), 'arch': platform.machine(),
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'compiler_flags': flags, 'table_sha256': sha(tables).hex(), 'fixture_sha256': sha(b''.join(decoded)).hex(),
            'orders': list(itertools.permutations(NAMES)), 'columns': NAMES, 'checks_per_timed_cell': N*REPEATS,
            'positive_controls_per_scheme_per_mode': N, 'negative_controls_per_scheme_per_mode': 3*N,
            'modes': results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        saved = json.loads(DATA.read_text())
        need(saved['schema'] == SCHEMA, 'dataset schema')
        records = saved['public_records_hex']
    else:
        records = fixtures()
    obs = measure(records)
    if args.replay:
        for key in ('fixture_sha256', 'table_sha256'):
            need(obs[key] == saved['measurement'][key], key + ' mismatch')
    else:
        payload = {'schema': SCHEMA, 'measurement': obs, 'public_records_hex': records,
                   'profiles': [{'radix': w, 'chains': length, 'digit_sum': total, 'opening_and_nonce_B': 32*length+16}
                                for w, length, total in PROFILES],
                   'framing': 'Each record contains digest32, radix8 root and item, radix4 root and item, ML root, public key and signature. OTS item = nonce16 followed by openings. Chain step = SHA256(SHA256(nonce) || u32be(chain) || u32be(step) || value32). Root = SHA256(nonce || ordered endpoints). ML root = SHA256(pk).',
                   'scope': 'Single-thread honest verification from a supplied synthetic 32-byte payment digest and public commitment. Includes key-bound 240-bit unrank, addressed chains and commitment comparison for OTS. Includes key disclosure hashing and liboqs verification for ML. Excludes Bitcoin script, sighash construction, table setup and wallet recovery. The OpenSSL mask requests a library dispatch change on the same host. Profile timing alone establishes neither consensus conformance nor a worst-case work price.'}
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, prefix=DATA.stem+'.', delete=False) as dest:
            temp_path = Path(dest.name)
            json.dump(payload, dest, separators=(',', ':'))
            dest.write('\n')
        os.replace(temp_path, DATA)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(DATA.relative_to(ROOT)),
                      'dataset_sha256': sha(DATA.read_bytes()).hex(), 'fixture_sha256': obs['fixture_sha256'],
                      'summary_this_run': {k: v['summary'] for k, v in obs['modes'].items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
