"""Compare native Falcon first-disclosure decoders on public, replayable fixtures.

The experimental operand encodes s1 with Falcon's signed coefficient code, pads
its last byte with zero bits, then appends one big-endian uint16 h evaluation
for each zero s2 evaluation, in ascending transform index. This benchmark
specifies its own operand for the paired comparison. It does not assume wire
compatibility with the Turn 1056 decoder or change FD-1. The stock signature,
public-key serialization and liboqs verification are common to all paths.
"""
import argparse
import ctypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs

N, Q = 512, 12289
ALG = 'Falcon-padded-512'
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon_disclosure_batch_inverse.json'
MODES = ('standard', 'individual', 'batch')
FLAGS = ['-std=c++11', '-O3', '-fPIC', '-shared']

CPP = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
using Poly = std::array<int, 512>;
constexpr int N = 512, Q = 12289;
static int mul(int a, int b) { return a*b % Q; }
static int power(int a, int n) {
    int v = 1;
    for (; n; n >>= 1, a = mul(a,a)) if (n & 1) v = mul(v,a);
    return v;
}
struct Tables {
    Poly rev{}, twist{}, untwist{};
    std::array<Poly, 2> roots{};
    Tables() {
        int psi = 0;
        for (int g = 2; g < Q; ++g) {
            psi = power(g, (Q-1)/(2*N));
            if (power(psi,N) == Q-1) break;
        }
        int omega = mul(psi,psi), invn = power(N,Q-2);
        for (int i=0; i<N; ++i) {
            rev[i] = (rev[i>>1]>>1) | ((i&1)<<8);
            twist[i] = power(psi,i);
            untwist[i] = mul(invn,power(power(psi,Q-2),i));
            roots[0][i] = power(omega,i);
            roots[1][i] = power(power(omega,Q-2),i);
        }
    }
};
static void transform(Poly &a, bool inverse) {
    static const Tables t;
    if (!inverse) for (int i=0; i<N; ++i) a[i] = mul(a[i],t.twist[i]);
    for (int i=0; i<N; ++i) if(i<t.rev[i]) std::swap(a[i],a[t.rev[i]]);
    for (int len=2; len<=N; len*=2) {
        for (int base=0; base<N; base+=len) for (int j=0; j<len/2; ++j) {
            int &lo=a[base+j], &hi=a[base+j+len/2];
            int u=lo, v=mul(hi,t.roots[inverse][j*(N/len)]);
            lo = u+v >= Q ? u+v-Q : u+v;
            hi = u<v ? u+Q-v : u-v;
        }
    }
    if (inverse) for (int i=0; i<N; ++i) a[i] = mul(a[i],t.untwist[i]);
}
struct Bits {
    const uint8_t *p; int size, pos;
    int bit() {
        if (pos/8 >= size) return -1;
        int i=pos++; return (p[i/8] >> (7-i%8)) & 1;
    }
    bool polynomial(Poly &out) {
        for (int &x : out) {
            int sign=bit(), mag=0;
            if (sign<0) return false;
            for (int i=0;i<7;++i) { int b=bit(); if(b<0) return false; mag=2*mag+b; }
            for (;;) {
                int b=bit(); if (b<0) return false; if(b) break;
                mag+=128; if(mag>2047) return false;
            }
            if(sign && !mag) return false;
            x=sign ? Q-mag : mag;
        }
        while(pos%8) if(bit()!=0) return false;
        return true;
    }
};
// num and den are in evaluation order. A zero denominator needs both a
// zero numerator and one canonical literal. The loop consumes literals once.
static bool quotient(Poly &num, const Poly &den, const uint8_t *tail, int size, bool batch) {
    Poly prefix; int product=1, used=0;
    for(int i=0;i<N;++i) {
        if (!den[i]) {
            if (num[i] || size-used<2) return false;
            int h=256*tail[used]+tail[used+1]; used+=2;
            if(h>=Q) return false;
            num[i]=h;
        } else if(batch) {
            prefix[i]=product; product=mul(product,den[i]);
        } else num[i]=mul(num[i],power(den[i],Q-2));
    }
    if(used!=size) return false;
    if(batch) {
        int inv=power(product,Q-2);
        for(int i=N-1;i>=0;--i) if(den[i]) {
            num[i]=mul(num[i],mul(prefix[i],inv)); inv=mul(inv,den[i]);
        }
    }
    return true;
}
extern "C" int division_test() {
    Poly h{}, den{}, raw{};
    for (int i=0;i<N;++i) { h[i]=(i*19+5)%Q; den[i]=i+1; }
    const int slots[]={0,211,511}; uint8_t tail[6];
    for(int j=0;j<3;++j) { int i=slots[j]; den[i]=0; tail[2*j]=h[i]>>8; tail[2*j+1]=h[i]&255; }
    for(int i=0;i<N;++i) raw[i]=mul(h[i],den[i]);
    for(int mode=0;mode<2;++mode) {
        Poly a=raw; if(!quotient(a,den,tail,6,mode) || a!=h) return 0;
        a=raw; if(quotient(a,den,tail,5,mode)) return 0;
        a=raw; a[211]=1; if(quotient(a,den,tail,6,mode)) return 0;
        uint8_t bad[6]; std::memcpy(bad,tail,6); bad[0]=Q>>8; bad[1]=Q&255;
        a=raw; if(quotient(a,den,bad,6,mode)) return 0;
    }
    return 1;
}
// Return 2 only if the SHAKE prefix ran out. The caller extends the same XOF.
extern "C" int recover(const uint8_t *sig, const uint8_t *aux, int auxlen,
                       const uint8_t *xof, int xlen, int batch, uint8_t *pk) {
    if(sig[0]!=0x39) return 0;
    Bits sb{sig+41,625,0}, ab{aux,auxlen,0}; Poly s2{}, s1{}, a{};
    if(!sb.polynomial(s2) || !ab.polynomial(s1)) return 0;
    for(int i=sb.pos/8;i<625;++i) if(sig[41+i]) return 0;
    int n=0;
    for(int i=0;i+1<xlen && n<N;i+=2) {
        int x=256*xof[i]+xof[i+1]; if(x>=5*Q) continue;
        a[n]=(x%Q+Q-s1[n])%Q; ++n;
    }
    if(n!=N) return 2;
    transform(a,false); transform(s2,false);
    int used=ab.pos/8;
    if(!quotient(a,s2,aux+used,auxlen-used,batch)) return 0;
    transform(a,true);
    uint32_t acc=0; int bits=0, off=1; pk[0]=9;
    for(int v:a) {
        acc=(acc<<14)|uint32_t(v); bits+=14;
        while(bits>=8) { bits-=8; pk[off++]=uint8_t(acc>>bits); }
    }
    return off==897 && !bits;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


# Independent recursive transform used only to generate and check operands.
PSI = next(r for g in range(2, Q) for r in [pow(g, 12, Q)] if pow(r, N, Q) == Q-1)


def fft(a, w):
    if len(a) == 1:
        return a
    even = fft(a[::2], w*w % Q)
    odd = fft(a[1::2], w*w % Q)
    terms = [value * pow(w, j, Q) % Q for j, value in enumerate(odd)]
    return [(u+v) % Q for u, v in zip(even, terms)] + [(u-v) % Q for u, v in zip(even, terms)]


def spectrum(a):
    return fft([v*pow(PSI, i, Q) % Q for i, v in enumerate(a)], PSI*PSI % Q)


def coefficients(a):
    vals = fft(a, pow(PSI, -2, Q))
    return [v*pow(N*pow(PSI, i, Q), -1, Q) % Q for i, v in enumerate(vals)]


def bitstring(buf):
    return ''.join(format(b, '08b') for b in buf)


def encode_short(values):
    parts = []
    for v in values:
        mag = abs(v)
        require(mag <= 2047, 's1 outside experimental coefficient code')
        parts.append(str(int(v < 0)) + format(mag % 128, '07b') + '0'*(mag//128) + '1')
    bits = ''.join(parts)
    bits += '0'*(-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits)//8, 'big')


def decode_signature(sig):
    require(len(sig) == 666 and sig[0] == 0x39, 'unexpected Falcon signature')
    bits = bitstring(sig[41:])
    vals, pos = [], 0
    for _ in range(N):
        stop = bits.index('1', pos+8)
        v = int(bits[pos+1:pos+8], 2) + 128*(stop-pos-8)
        require(v <= 2047 and (v or bits[pos] == '0'), 'bad signed coefficient')
        vals.append(-v if bits[pos] == '1' else v)
        pos = stop+1
    require('1' not in bits[pos:], 'nonzero signature padding')
    return vals


def challenge(sig, msg):
    xof = hashlib.shake_256(sig[1:41] + msg)
    size = 1536
    while True:
        buf = xof.digest(size)
        words = [int.from_bytes(buf[i:i+2], 'big') for i in range(0, size, 2)]
        vals = [w % Q for w in words if w < 5*Q]
        if len(vals) >= N:
            return vals[:N]
        size *= 2


def operand(pk, sig, msg):
    require(len(pk) == 897 and pk[0] == 9, 'unexpected Falcon public key')
    bits = bitstring(pk[1:])
    h = [int(bits[i:i+14], 2) for i in range(0, len(bits), 14)]
    require(max(h) < Q, 'noncanonical public key')
    hh, ss = spectrum(h), spectrum(decode_signature(sig))
    hs = coefficients([a*b % Q for a, b in zip(hh, ss)])
    short = [(c-v+Q//2) % Q-Q//2 for c, v in zip(challenge(sig, msg), hs)]
    missing = [v for v, d in zip(hh, ss) if not d]
    aux = encode_short(short) + b''.join(v.to_bytes(2, 'big') for v in missing)
    return aux, len(missing)


def compile_native(tmp):
    cpp = Path(tmp) / 'recover.cpp'
    lib = Path(tmp) / 'recover.so'
    cpp.write_text(CPP, encoding='utf-8')
    subprocess.run(['g++', *FLAGS, str(cpp), '-o', str(lib)], check=True)
    api = ctypes.CDLL(str(lib))
    buf, integer = ctypes.c_char_p, ctypes.c_int
    api.recover.argtypes = [buf, buf, integer, buf, integer, integer, ctypes.POINTER(ctypes.c_char)]
    api.recover.restype = integer
    api.division_test.argtypes = []
    api.division_test.restype = integer
    require(api.division_test() == 1, 'singular-slot division controls')
    return api


def recover(api, msg, sig, aux, batch):
    if len(sig) != 666 or len(aux) > 4096:
        return None
    xof = hashlib.shake_256(sig[1:41] + msg)
    size = 1536
    pk = ctypes.create_string_buffer(897)
    while True:
        status = api.recover(sig, aux, len(aux), xof.digest(size), size, batch, pk)
        if status != 2:
            return pk.raw if status == 1 else None
        size *= 2


def verify(api, oq, mode, row):
    msg, sig, pk, aux, commitment = row
    if mode != 'standard':
        pk = recover(api, msg, sig, aux, mode == 'batch')
    return pk is not None and sha(pk) == commitment and oq.verify(msg, sig, pk)


def norm_control(api, oq):
    # s2=1 makes h=c-s1 an exact solution for any s1. Choose s1 with a
    # deliberately excessive squared norm to exercise the final stock check.
    msg = sha(b'Sitoshi/Falcon/norm-control')
    body = encode_short([1]+[0]*(N-1))
    sig = b'\x39' + bytes(40) + body.ljust(625, b'\x00')
    aux = encode_short([300]*N)
    h = [(c-300) % Q for c in challenge(sig, msg)]
    packed = ''.join(format(v, '014b') for v in h)
    pk = b'\x09' + int(packed, 2).to_bytes(896, 'big')
    row = msg, sig, pk, aux, sha(pk)
    for mode in MODES[1:]:
        require(recover(api, msg, sig, aux, mode == 'batch') == pk, 'norm control reconstruction')
    require(all(not verify(api, oq, mode, row) for mode in MODES), 'over-norm signature accepted')


def fixtures():
    rows = []
    for i in range(48):
        msg = sha(b'Sitoshi/Falcon/disclosure-batch-inverse/' + i.to_bytes(4, 'big'))
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        aux, missing = operand(pk, sig, msg)
        rows.append(dict(message=msg.hex(), signature=sig.hex(), key=pk.hex(), operand=aux.hex(),
                         commitment=sha(pk).hex(), missing_evaluations=missing))
    return rows


def validate(api, oq, records):
    require(len(records) == 48 and len({r['key'] for r in records}) == 48, 'distinct fixture count')
    norm_control(api, oq)
    rows = []
    for rec in records:
        row = tuple(bytes.fromhex(rec[k]) for k in ('message','signature','key','operand','commitment'))
        msg, sig, pk, aux, commitment = row
        require(operand(pk, sig, msg) == (aux, rec['missing_evaluations']), 'reference operand mismatch')
        require(all(verify(api, oq, mode, row) for mode in MODES), 'positive fixture failed')
        for mode in MODES[1:]:
            require(recover(api, msg, sig, aux, mode == 'batch') == pk, 'recovered key differs')
            for bad in (aux[:-1], aux+b'\x00'):
                require(not verify(api, oq, mode, (msg,sig,pk,bad,commitment)), 'operand length alias')
        for mode in MODES:
            require(not verify(api, oq, mode, (sha(msg),sig,pk,aux,commitment)), 'changed message accepted')
            require(not verify(api, oq, mode, (msg,sig,pk,aux,sha(commitment))), 'changed commitment accepted')
        rows.append(row)
    return rows


def measure(api, oq, rows):
    samples = []
    for i, order in enumerate(list(itertools.permutations(MODES))*2):
        start = (7*i) % len(rows)
        sequence = rows[start:]+rows[:start]
        elapsed = {}
        for mode in order:
            before = time.thread_time_ns()
            count = sum(verify(api, oq, mode, row) for row in sequence)
            elapsed[mode] = time.thread_time_ns()-before
            require(count == len(rows), 'timed path failed')
        samples.append(dict(order=list(order), first_fixture=start, cpu_ns=elapsed))
    return samples


def summarize(records, samples):
    orders = [tuple(s['order']) for s in samples]
    require(sorted(orders) == sorted(list(itertools.permutations(MODES))*2), 'unbalanced receipt')
    times = [s['cpu_ns'] for s in samples]
    require(all(all(t[m] > 0 for m in MODES) for t in times), 'invalid time')
    us = {m: statistics.median(t[m] for t in times)/len(records)/1000 for m in MODES}
    # Both compared operands fall in the three-byte CompactSize length class.
    sizes = [len(bytes.fromhex(r['operand'])) for r in records]
    require(all(253 <= n < 65536 for n in sizes), 'CompactSize class changed')
    return dict(median_us_per_payment=us,
                median_paired_individual_over_batch=statistics.median(t['individual']/t['batch'] for t in times),
                median_paired_batch_over_standard=statistics.median(t['batch']/t['standard'] for t in times),
                median_operand_bytes_saved_vs_standard=statistics.median(897-n for n in sizes),
                keys_with_missing_evaluations=sum(r['missing_evaluations'] > 0 for r in records))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    source_hash = sha(Path(__file__).read_bytes()).hex()
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(ALG) as oq:
        api = compile_native(tmp)
        if args.replay:
            data = json.loads(DATA.read_bytes())
            require(data['source_sha256'] == source_hash, 'receipt source differs')
            validate(api, oq, data['public_fixtures'])
            result = summarize(data['public_fixtures'], data['samples'])
            require(result == data['summary'], 'receipt summary differs')
        else:
            records = fixtures()
            rows = validate(api, oq, records)
            samples = measure(api, oq, rows)
            result = summarize(records, samples)
            data = dict(algorithm=ALG, source_sha256=source_hash, compiler=subprocess.check_output(
                ['g++','--version'], text=True).splitlines()[0], compiler_flags=FLAGS, core=core,
                cpu_model=next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine()),
                python=platform.python_version(), liboqs=str(oqs.oqs_version()), clock='thread_time_ns',
                public_fixtures=records, samples=samples, summary=result,
                scope='Hot signed fixtures on one logical CPU. Timings include Python dispatch, commitment hashing and stock verification. Recovery also includes XOF generation, operand parsing, transforms, division and key packing. No block replay or consensus debit calibration.')
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
                json.dump(data, f, sort_keys=True, indent=2)
                f.write('\n')
                tempname = f.name
            os.replace(tempname, DATA)
    print(json.dumps(dict(status='PASS', replay=args.replay, dataset=str(DATA.relative_to(ROOT)),
                          dataset_sha256=sha(DATA.read_bytes()).hex(), **result), sort_keys=True))


if __name__ == '__main__':
    main()
