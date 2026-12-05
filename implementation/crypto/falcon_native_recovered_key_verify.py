"""Benchmark first-disclosure reconstruction for liboqs Falcon-padded-512.

Run with no arguments to create public fixtures. Run with --replay FILE to
repeat on those fixtures. The experimental disclosure item is 'R', followed
by centered s1 coefficients in Falcon's signed unary encoding, padded with
zero bits to the next byte. Each zero of NTT(s2) takes one additional u16be
residue of NTT(h), in ascending evaluation-index order. Index j denotes
psi**(2*j+1), where psi is the smallest positive element of order 1024.
The stock signature is an independent item and is always verified by liboqs.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ALGORITHM = 'Falcon-padded-512'
N, Q = 512, 12289
PK, SIG, MSG = 897, 666, 32
SOURCE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>
#include <openssl/evp.h>

namespace {
using Byte = unsigned char;
constexpr int N=512, Q=12289;
using Poly = std::array<int,N>;
Poly twist, untwist;
int stage[2][10], inv_n;
uint16_t reciprocal[Q];

int power(int x, int e) {
    int y=1;
    for (; e; e>>=1, x=x*x%Q) if (e&1) y=y*x%Q;
    return y;
}
int sub(int a, int b) { int r=a-b; return r<0 ? r+Q : r; }
void transform(Poly& a, bool inverse) {
    if (!inverse) for (int i=0;i<N;i++) a[i]=a[i]*twist[i]%Q;
    for (int i=1,j=0;i<N;i++) {
        int bit=N/2;
        while (j&bit) { j^=bit; bit>>=1; }
        j^=bit;
        if (i<j) std::swap(a[i],a[j]);
    }
    for (int len=2,s=1;len<=N;len*=2,s++) {
        int root=stage[inverse][s];
        for (int k=0;k<N;k+=len) {
            int w=1;
            for (int j=0;j<len/2;j++) {
                int u=a[k+j], v=a[k+j+len/2]*w%Q;
                a[k+j]=(u+v)%Q;
                a[k+j+len/2]=sub(u,v);
                w=w*root%Q;
            }
        }
    }
    if (inverse) for (int i=0;i<N;i++) a[i]=a[i]*inv_n%Q*untwist[i]%Q;
}
struct Reader {
    const Byte* p;
    size_t bytes, pos=0;
    int take(int n) {
        if (pos+size_t(n)>8*bytes) return -1;
        int value=0;
        for (int j=0;j<n;j++,pos++) value=2*value+((p[pos/8]>>(7-pos%8))&1);
        return value;
    }
    bool align() { return take((8-pos%8)%8)==0; }
};
bool unpack_centered(Reader& r, Poly& a, int limit) {
    for (int& x:a) {
        int first=r.take(8);
        if (first<0) return false;
        int magnitude=first&127, end;
        while ((end=r.take(1))==0) {
            magnitude+=128;
            if (magnitude>limit) return false;
        }
        if (end<0 || magnitude>limit || (first>=128 && magnitude==0)) return false;
        x=first>=128 ? Q-magnitude : magnitude;
    }
    return r.align();
}
bool signature_poly(const Byte* sig, Poly& s2) {
    if (sig[0]!=0x39) return false;
    Reader r{sig+41,625};
    if (!unpack_centered(r,s2,2047)) return false;
    for (size_t i=r.pos/8;i<r.bytes;i++) if (r.p[i]) return false;
    return true;
}
bool challenge(const Byte* sig, const Byte* msg, Poly& c) {
    Byte input[72];
    std::memcpy(input,sig+1,40);
    std::memcpy(input+40,msg,32);
    // Re-read a longer SHAKE prefix if rejection sampling exhausts this one.
    for (size_t len=1280;;len*=2) {
        std::vector<Byte> buf(len);
        EVP_MD_CTX* ctx=EVP_MD_CTX_new();
        if (!ctx) return false;
        bool ok=EVP_DigestInit_ex(ctx,EVP_shake256(),nullptr)==1 &&
                EVP_DigestUpdate(ctx,input,sizeof input)==1 &&
                EVP_DigestFinalXOF(ctx,buf.data(),buf.size())==1;
        EVP_MD_CTX_free(ctx);
        if (!ok) return false;
        int j=0;
        for (size_t i=0;i<len && j<N;i+=2) {
            int x=256*buf[i]+buf[i+1];
            if (x<5*Q) c[j++]=x%Q;
        }
        if (j==N) return true;
    }
}
void pack_key(const Poly& h, Byte* pk) {
    pk[0]=9;
    unsigned acc=0;
    int bits=0, at=1;
    for (int x:h) {
        acc=(acc<<14)|unsigned(x);
        bits+=14;
        while (bits>=8) { bits-=8; pk[at++]=Byte(acc>>bits); }
    }
}
}
extern "C" int initialize() {
    int psi=2;
    while (psi<Q && power(psi,N)!=Q-1) psi++;
    if (psi==Q) return 0;
    inv_n=power(N,Q-2);
    for (int i=0;i<N;i++) {
        twist[i]=power(psi,i);
        untwist[i]=power(twist[i],Q-2);
    }
    for (int s=1;s<=9;s++) {
        stage[0][s]=power(psi,2*N/(1<<s));
        stage[1][s]=power(stage[0][s],Q-2);
    }
    reciprocal[1]=1;
    for (int i=2;i<Q;i++) reciprocal[i]=Q-(Q/i)*reciprocal[Q%i]%Q;
    for (int i=1;i<Q;i++) if (i*reciprocal[i]%Q!=1) return 0;
    return psi;
}
extern "C" int disclose(const Byte* pk, const Byte* sig, const Byte* msg,
                         int16_t* s1out, uint16_t* corrections) {
    Poly h,s2,c;
    if (pk[0]!=9 || !signature_poly(sig,s2) || !challenge(sig,msg,c)) return -1;
    Reader r{pk+1,896};
    for (int& x:h) { x=r.take(14); if (x<0 || x>=Q) return -1; }
    transform(h,false); transform(s2,false); transform(c,false);
    int holes=0;
    for (int i=0;i<N;i++) {
        if (s2[i]==0) corrections[holes++]=h[i];
        c[i]=sub(c[i],s2[i]*h[i]%Q);
    }
    transform(c,true);
    for (int i=0;i<N;i++) s1out[i]=c[i]>Q/2 ? c[i]-Q : c[i];
    return holes;
}
extern "C" int recover(const Byte* wire, size_t len, const Byte* sig,
                        const Byte* msg, int table, Byte* pk) {
    if (len<2 || len>8192 || wire[0]!='R') return 0;
    Poly s1,s2,c,prefix;
    Reader r{wire+1,len-1};
    if (!unpack_centered(r,s1,Q/2) || !signature_poly(sig,s2) || !challenge(sig,msg,c)) return 0;
    transform(s1,false); transform(s2,false); transform(c,false);
    int prod=1;
    for (int i=0;i<N;i++) {
        c[i]=sub(c[i],s1[i]);
        if (s2[i]==0) {
            if (c[i]!=0) return 0;
            c[i]=r.take(16);
            if (c[i]<0 || c[i]>=Q) return 0;
        } else if (table) {
            c[i]=c[i]*reciprocal[s2[i]]%Q;
        } else {
            prefix[i]=prod;
            prod=prod*s2[i]%Q;
        }
    }
    if (r.pos!=r.bytes*8) return 0;
    if (!table) {
        int inverse=power(prod,Q-2);
        for (int i=N-1;i>=0;i--) if (s2[i]) {
            c[i]=c[i]*prefix[i]%Q*inverse%Q;
            inverse=inverse*s2[i]%Q;
        }
    }
    transform(c,true);
    pack_key(c,pk);
    return 1;
}
'''


def digest(data):
    return hashlib.sha256(data).digest()


def build(directory):
    src = directory / 'recover.cpp'
    so = directory / 'recover.so'
    src.write_text(SOURCE)
    subprocess.run(['g++', '-O3', '-std=c++17', '-shared', '-fPIC', str(src), '-lcrypto', '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    ptr = ct.c_char_p
    lib.initialize.argtypes = []
    lib.disclose.argtypes = [ptr, ptr, ptr, ct.POINTER(ct.c_int16), ct.POINTER(ct.c_uint16)]
    lib.recover.argtypes = [ptr, ct.c_size_t, ptr, ptr, ct.c_int, ct.c_void_p]
    start = time.thread_time_ns()
    psi = lib.initialize()
    elapsed = time.thread_time_ns() - start
    assert 1 < psi < Q and pow(psi, N, Q) == Q - 1
    return lib, psi, elapsed


def signed_bytes(values):
    # Fixture production only. The measured decoders consume actual bytes.
    bits = ''.join(f'{int(x < 0):01b}{abs(x) % 128:07b}' + '0' * (abs(x) // 128) + '1' for x in values)
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def encode(lib, key, sig, msg):
    assert (len(key), len(sig), len(msg)) == (PK, SIG, MSG)
    s1 = (ct.c_int16 * N)()
    corrections = (ct.c_uint16 * N)()
    holes = lib.disclose(key, sig, msg, s1, corrections)
    assert 0 <= holes <= N
    return b'R' + signed_bytes(s1) + b''.join(int(x).to_bytes(2, 'big') for x in corrections[:holes]), holes


def decode(lib, wire, sig, msg, table):
    assert len(sig) == SIG and len(msg) == MSG
    out = ct.create_string_buffer(PK)
    if lib.recover(wire, len(wire), sig, msg, table, out):
        return out.raw
    return None


def fixture_file(replay):
    if replay:
        return Path(replay)
    records = []
    for i in range(48):
        msg = digest(b'Sitoshi native Falcon disclosure v1' + i.to_bytes(4, 'big'))
        with oqs.Signature(ALGORITHM) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
        records.append([x.hex() for x in (key, sig, msg)])
    with tempfile.NamedTemporaryFile(mode='w', prefix='sitoshi_falcon_public_', suffix='.json', delete=False) as f:
        json.dump(records, f, separators=(',', ':'))
        return Path(f.name)


def framed(x):
    assert len(x) < 65536
    return len(x) + (1 if len(x) < 253 else 3)


def benchmark(directory, replay):
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    lib, psi, init_ns = build(directory)
    path = fixture_file(replay)
    raw = path.read_bytes()
    records = [tuple(bytes.fromhex(x) for x in row) for row in json.loads(raw)]
    assert len(records) == len({row[0] for row in records}) == 48
    samples = []
    savings = []
    hole_counts = []
    with oqs.Signature(ALGORITHM) as verifier:
        for key, sig, msg in records:
            assert verifier.verify(msg, sig, key)
            wire, holes = encode(lib, key, sig, msg)
            for mode in (0, 1):
                assert decode(lib, wire, sig, msg, mode) == key
                assert decode(lib, wire + b'\x00', sig, msg, mode) is None
            samples.append((key, sig, msg, digest(key), wire))
            savings.append(framed(key) - framed(wire))
            hole_counts.append(holes)

        # Exercise every correction slot without waiting for a rare valid fixture.
        # A zero s2 is an algebraic codec control. Stock signature verification
        # separately decides payment validity, including the short-vector bound.
        key, sig, msg, commitment, wire = samples[0]
        zero_s2 = sig[:41] + signed_bytes([0] * N).ljust(SIG - 41, b'\x00')
        singular, holes = encode(lib, key, zero_s2, msg)
        assert holes == N and not verifier.verify(msg, zero_s2, key)
        for mode in (0, 1):
            assert decode(lib, singular, zero_s2, msg, mode) == key
            assert decode(lib, singular[:-2], zero_s2, msg, mode) is None
            assert decode(lib, singular[:-2] + Q.to_bytes(2, 'big'), zero_s2, msg, mode) is None

        def check(row, mode):
            key, sig, msg, commitment, wire = row
            presented = key if mode == 'standard' else decode(lib, wire, sig, msg, int(mode == 'table'))
            return presented is not None and digest(presented) == commitment and verifier.verify(msg, sig, presented)

        modes = ('standard', 'batch', 'table')
        wrong_msg = bytes([msg[0] ^ 1]) + msg[1:]
        for mode in modes:
            assert not check((key, sig, wrong_msg, commitment, wire), mode)
            assert not check((key, sig, msg, digest(samples[1][0]), wire), mode)
            assert not check((key, zero_s2, msg, commitment, singular), mode)
            assert all(check(row, mode) for row in samples)
        times = {mode: [] for mode in modes}
        for order in tuple(itertools.permutations(modes)) * 2:
            for mode in order:
                start = time.thread_time_ns()
                accepted = sum(check(row, mode) for row in samples)
                elapsed = time.thread_time_ns() - start
                assert accepted == len(samples)
                times[mode].append(elapsed)
    return {'status': 'PASS', 'algorithm': ALGORITHM, 'liboqs': oqs.oqs_version(),
            'machine': platform.machine(), 'core': core, 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'native_source_sha256': digest(SOURCE.encode()).hex(), 'public_fixture_file': str(path),
            'public_fixture_sha256': digest(raw).hex(), 'keys': len(samples), 'psi': psi,
            'public_reciprocal_table_bytes': Q * ct.sizeof(ct.c_uint16), 'all_tables_init_cpu_ns': init_ns,
            'real_correction_slot_counts': hole_counts, 'synthetic_correction_slots': holes,
            'framed_key_item_bytes_standard': framed(samples[0][0]),
            'framed_key_item_bytes_recovered': [framed(row[4]) for row in samples],
            'framed_signature_item_bytes_each_mode': framed(samples[0][1]),
            'bytes_saved_min_median_max': [min(savings), statistics.median(savings), max(savings)],
            'raw_thread_ns_per_48_checks': times,
            'median_us_per_check': {k: statistics.median(v) / len(samples) / 1000 for k, v in times.items()},
            'scope': 'Hot public inputs on one host. Timing includes Python dispatch, key hashing, and stock liboqs verification. Recovered paths also include disclosure decoding, SHAKE, polynomial arithmetic and key serialization. Reusable native table initialization is reported separately. Byte counts cover the two CompactSize-framed items. Consensus pricing, wallet signing and whole-block time are open.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', metavar='PUBLIC_FIXTURES_JSON')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(benchmark(Path(temp), args.replay), sort_keys=True))
