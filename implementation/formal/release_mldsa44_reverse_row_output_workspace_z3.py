"""Prove output-buffer lifetimes and independently restore FIPS 204 ML-DSA-44 keys.

Run from the repository root on the Core pod. All seeds are public fixtures.
The two native paths use identical arithmetic and differ only in scratch placement.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
Z4 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z4_z2df_fee_envelope_freeze.py'
MARK = '// release-mldsa44-reverse-row-output-workspace-v1'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
Q = 8380417
U8 = ct.c_uint8
PTR = ct.POINTER(U8)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def proofs():
    results = {}

    def check(name, assumptions, failure, expected=z3.unsat):
        solver = z3.Solver()
        solver.add(*assumptions, failure)
        result = solver.check()
        require(result == expected, f'{name}: {result}')
        results[name] = str(result)

    row, i, j = z3.Ints('row i j')
    row_domain = [row >= 0, row < 4]
    index_domain = [i >= 0, i < 256, j >= 0, j < 3]
    first = 3*i + j
    second_sk = 768 + 3*i + j
    second_pk = 3*(i-160) + j
    check('first_polynomial_fits_sk_prefix', index_domain, z3.Or(first < 0, first >= 768))
    check('accumulator_sk_segment_disjoint', index_domain + [i < 160], z3.Or(second_sk < 768, second_sk >= 1248))
    check('accumulator_pk_segment_fits', index_domain + [i >= 160], z3.Or(second_pk < 0, second_pk >= 288))
    # At entry to descending row r, only rows strictly greater than r are final.
    check('higher_sk_rows_survive_next_transform', row_domain + [i > row, i < 4], 896 + 416*i < 1248)
    check('higher_pk_rows_survive_next_transform', row_domain + [i > row, i < 4], 32 + 320*i < 288)
    # Before serialization all coefficients have moved to sk[0:768].
    check('t0_emission_preserves_live_coefficients', row_domain, 896 + 416*row < 768)
    check('last_sk_write_in_bounds', row_domain, 896 + 416*(row+1) > 2560)
    check('last_pk_write_in_bounds', row_domain, 32 + 320*(row+1) > 1312)
    a = z3.Int('coefficient')
    unpacked = a % 256 + 256*((a/256) % 256) + 65536*((a/65536) % 256)
    check('packed_residue_exact', [a >= 0, a < Q], unpacked != a)
    hi = (a + 4095) / 8192
    low_encoding = 4096 - (a - 8192*hi)
    check('power2round_wire_widths', [a >= 0, a < Q], z3.Or(hi < 0, hi >= 1024, low_encoding < 0, low_encoding >= 8192))
    overhead, change, fee = z3.Ints('overhead change fee')
    envelope = [overhead >= 0, overhead <= 4547, change >= 0, change <= 172, fee >= 0, fee <= 272]
    check('z4_fee_input_envelope', envelope, 395009 + overhead + change + fee > 400000)
    check('z4_endpoint_is_sharp', [overhead == 4547, change == 172, fee == 272], 395010 + overhead + change + fee == 400001, z3.sat)
    return results


CPP = r'''
#include <cstdint>
#include <cstring>
using byte = std::uint8_t;
using word = std::uint32_t;
using wide = std::uint64_t;
constexpr word Q = 8380417;
constexpr word roots[256] = {ROOT_VALUES};
constexpr wide rc[24] = {
  0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
  0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
  0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
inline wide rot(wide v, unsigned n) { return (v << n) | (v >> (64-n)); }
void permute(wide *s) {
  wide c[5];
  for (wide round : rc) {
    for (int x=0;x<5;++x) c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];
    for (int x=0;x<5;++x) {
      wide d=c[(x+4)%5]^rot(c[(x+1)%5],1);
      for (int y=0;y<5;++y) s[5*y+x]^=d;
    }
    int x=1,y=0;
    wide previous=s[1];
    for (int t=0;t<24;++t) {
      int next_y=(2*x+3*y)%5; x=y; y=next_y;
      wide next=s[5*y+x];
      s[5*y+x]=rot(previous,((t+1)*(t+2)/2)%64); previous=next;
    }
    for (int y0=0;y0<25;y0+=5) {
      for (int k=0;k<5;++k) c[k]=s[y0+k];
      for (int k=0;k<5;++k) s[y0+k]=c[k]^((~c[(k+1)%5])&c[(k+2)%5]);
    }
    s[0]^=round;
  }
}
struct Xof {
  wide state[25]{}; int rate, pos=0;
  explicit Xof(int r): rate(r) {}
  void mix(int at, byte b) { state[at/8]^=wide(b)<<(8*(at%8)); }
  void put(byte b) { mix(pos++,b); if (pos==rate) { permute(state); pos=0; } }
  void input(const byte *p,int n) { for (int i=0;i<n;++i) put(p[i]); }
  void finish() { mix(pos,31); mix(rate-1,128); permute(state); pos=0; }
  byte get() {
    if (pos==rate) { permute(state); pos=0; }
    int at=pos++; return byte(state[at/8]>>(8*(at%8)));
  }
  void output(byte *p,int n) { for (int i=0;i<n;++i) p[i]=get(); }
};
struct Poly {
  byte *front,*tail; int split;
  byte *address(int i) const { return i<split ? front+3*i : tail+3*(i-split); }
  word get(int i) const { byte *p=address(i); return p[0]|(word(p[1])<<8)|(word(p[2])<<16); }
  void set(int i,word v) const { byte *p=address(i); p[0]=byte(v); p[1]=byte(v>>8); p[2]=byte(v>>16); }
};
word add(word a,word b) { word s=a+b; return s>=Q ? s-Q : s; }
word sub(word a,word b) { return a>=b ? a-b : a+Q-b; }
word mul(word a,word b) { return word(wide(a)*b%Q); }
void forward(Poly p) {
  int k=0;
  for (int len=128;len;len/=2) for (int start=0;start<256;start+=2*len) {
    word z=roots[++k];
    for (int j=start;j<start+len;++j) {
      word a=p.get(j), b=mul(z,p.get(j+len));
      p.set(j,add(a,b)); p.set(j+len,sub(a,b));
    }
  }
}
void inverse(Poly p) {
  int k=256;
  for (int len=1;len<256;len*=2) for (int start=0;start<256;start+=2*len) {
    word z=Q-roots[--k];
    for (int j=start;j<start+len;++j) {
      word a=p.get(j), b=p.get(j+len);
      p.set(j,add(a,b)); p.set(j+len,mul(z,sub(a,b)));
    }
  }
  for (int j=0;j<256;++j) p.set(j,mul(p.get(j),Q-(Q-1)/256));
}
template<class Emit> void eta(const byte *seed,int nonce,Emit emit) {
  Xof x(136); x.input(seed,64); x.put(byte(nonce)); x.put(byte(nonce>>8)); x.finish();
  int i=0;
  while (i<256) {
    byte b=x.get();
    for (int shift=0;shift<=4 && i<256;shift+=4) {
      int t=(b>>shift)&15;
      if (t<15) emit(i++,2-(t%5));
    }
  }
}
struct Bits {
  byte *dest; word pending=0; int bits=0;
  void put(word value,int width) {
    pending|=value<<bits; bits+=width;
    while (bits>=8) { *dest++=byte(pending); pending>>=8; bits-=8; }
  }
};
void accumulate(Poly acc,Poly secret,const byte *rho,int row,int col) {
  Xof x(168); x.input(rho,32); x.put(byte(col)); x.put(byte(row)); x.finish();
  for (int j=0;j<256;) {
    word a=x.get(); a|=word(x.get())<<8; a|=word(x.get()&127)<<16;
    if (a<Q) { acc.set(j,add(acc.get(j),mul(a,secret.get(j)))); ++j; }
  }
}
// pk and sk are disjoint output buffers. The caller owns the separate optional control buffer.
extern "C" int restore(const byte *seed,byte *pk,int psize,byte *sk,int ssize,byte *work,int wsize) {
  if (!seed || !pk || !sk || psize!=1312 || ssize!=2560 || (work ? wsize!=1536 : wsize!=0)) return 0;
  byte expanded[128];
  { Xof x(136); x.input(seed,32); x.put(4); x.put(4); x.finish(); x.output(expanded,128); }
  Poly secret{work ? work : sk,nullptr,256};
  Poly acc=work ? Poly{work+768,nullptr,256} : Poly{sk+768,pk,160};
  for (int row=3;row>=0;--row) {
    for (int i=0;i<256;++i) acc.set(i,0);
    for (int col=0;col<4;++col) {
      eta(expanded+32,col,[&](int i,int e) { secret.set(i,word(e<0 ? int(Q)+e : e)); });
      forward(secret); accumulate(acc,secret,expanded,row,col);
    }
    inverse(acc);
    eta(expanded+32,4+row,[&](int i,int e) {
      secret.set(i,add(acc.get(i),word(e<0 ? int(Q)+e : e)));
    });
    Bits high{pk+32+320*row}, low{sk+896+416*row};
    for (int i=0;i<256;++i) {
      word a=secret.get(i), h=(a+4095)>>13;
      high.put(h,10); low.put(word(4096+int(h*8192)-int(a)),13);
    }
  }
  std::memcpy(pk,expanded,32); std::memcpy(sk,expanded,32); std::memcpy(sk+32,expanded+96,32);
  { Xof x(136); x.input(pk,1312); x.finish(); x.output(sk+64,64); }
  for (int n=0;n<8;++n) {
    Bits packed{sk+128+96*n};
    eta(expanded+32,n,[&](int,int e) { packed.put(word(2-e),3); });
  }
  return 1;
}
'''


def build(directory):
    roots = ','.join(str(pow(1753, int(f'{i:08b}'[::-1], 2), Q)) for i in range(256))
    source = directory / 'restore.cpp'
    library = directory / 'restore.so'
    source.write_text(CPP.replace('ROOT_VALUES', roots), encoding='utf-8')
    subprocess.run(['g++', '-std=c++17', '-O2', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
    native = ct.CDLL(str(library))
    fn = native.restore
    fn.argtypes = [PTR, PTR, ct.c_int, PTR, ct.c_int, PTR, ct.c_int]
    fn.restype = ct.c_int
    return fn


def stock_key(seed, lib):
    # Confine deterministic RNG substitution to one stock keygen in this single-threaded test process.
    calls = []
    callback_type = ct.CFUNCTYPE(None, PTR, ct.c_size_t)

    @callback_type
    def supply(dest, size):
        calls.append(size)
        ct.memset(dest, 0, size)
        ct.memmove(dest, seed, min(len(seed), size))

    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
    with oqs.Signature('ML-DSA-44') as ctx:
        lib.OQS_randombytes_custom_algorithm(supply)
        try:
            public = ctx.generate_keypair()
            secret = ctx.export_secret_key()
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'restore system RNG')
    require(calls == [32], f'stock keygen randomness pattern {calls}')
    return public, secret


class Guarded:
    def __init__(self, size, offset):
        self.start = 16 + offset
        self.size = size
        self.raw = (U8 * (self.start + size + 16))()
        ct.memset(self.raw, 0xa6, len(self.raw))
        self.ptr = ct.cast(ct.byref(self.raw, self.start), PTR)

    def read(self):
        require(all(x == 0xa6 for x in self.raw[:self.start]), 'leading guard changed')
        require(all(x == 0xa6 for x in self.raw[self.start+self.size:]), 'trailing guard changed')
        return ct.string_at(self.ptr, self.size)


def panel(fn):
    lib = ct.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
    seed_buffers = []
    fixture_hash = hashlib.sha256()
    outputs = [(Guarded(1312, k+1), Guarded(2560, 5-k)) for k in range(2)]
    work = Guarded(1536, 3)
    for index in range(24):
        seed = hashlib.sha256(b'Sitoshi reverse-row seed v1' + bytes([index])).digest()
        buf = (U8 * 32).from_buffer_copy(seed)
        seed_buffers.append(buf)
        reference = stock_key(seed, lib)
        fixture_hash.update(seed + reference[0])
        message = hashlib.sha256(b'Sitoshi test payment digest' + bytes([index])).digest()
        for separate, (pk, sk) in enumerate(outputs):
            scratch = work.ptr if separate else None
            require(fn(buf, pk.ptr, 1312, sk.ptr, 2560, scratch, 1536*separate) == 1, 'native restore')
            public, private = pk.read(), sk.read()
            require((public, private) == reference, f'stock key mismatch at seed {index}, layout {separate}')
            with oqs.Signature('ML-DSA-44', secret_key=private) as signer:
                signature = signer.sign(message)
                require(signer.verify(message, signature, public), 'signed payment')
                require(not signer.verify(message + b'!', signature, public), 'changed payment')
        work.read()
    pk, sk = outputs[0]
    before = pk.read(), sk.read(), work.read()
    for pn, sn, scratch, wn in [(1311,2560,None,0), (1312,2559,None,0), (1312,2560,None,1), (1312,2560,work.ptr,1535)]:
        require(fn(seed_buffers[0],pk.ptr,pn,sk.ptr,sn,scratch,wn) == 0, 'length rejection')
        require((pk.read(),sk.read(),work.read()) == before, 'rejection mutated buffers')
    timings = [[], []]
    for turn in range(10):
        for separate in (turn % 2, 1 - turn % 2):
            pk, sk = outputs[separate]
            scratch = work.ptr if separate else None
            start = time.thread_time_ns()
            for seed in seed_buffers:
                require(fn(seed,pk.ptr,1312,sk.ptr,2560,scratch,1536*separate) == 1, 'timed restore')
            timings[separate].append((time.thread_time_ns()-start)/len(seed_buffers))
            pk.read(); sk.read()
        work.read()
    return {'stock_seeds': 24, 'exact_keypairs': 48, 'signed_payments_verified': 48,
            'changed_payments_rejected': 48, 'length_rejections': 4,
            'seed_and_stock_pk_sha256': fixture_hash.hexdigest(),
            'borrowed_sk_bytes': 1248, 'borrowed_pk_bytes': 288, 'separate_poly_bytes_in_borrowed_path': 0,
            'control_separate_poly_bytes': 1536, 'readonly_root_table_bytes': 1024,
            'thread_ns_per_restore': dict(zip(('borrowed','separate'), timings)),
            'median_thread_ns_per_restore': dict(zip(('borrowed','separate'), map(statistics.median, timings)))}


def releases():
    folder = ROOT / 'specs/releases'
    checked = {}
    for line in (folder/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.strip().split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        require(re.fullmatch(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', name) and name not in checked, 'manifest entry')
        actual = hashlib.sha256((folder/name).read_bytes()).hexdigest()
        require(actual == digest.lower(), f'digest mismatch for {name}')
        checked[name] = actual
    require(set(checked) == {p.name for p in folder.glob('Sitoshi-PQ-BTC-v*.pdf')}, 'manifest coverage')
    require(checked.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'v1.3 archive')
    return checked


def archive(result, temp):
    original_bytes = DRAFT.read_bytes()
    prior = original_bytes.decode('utf-8')
    med = result['panel']['median_thread_ns_per_restore']
    section = f'''\n{MARK}
== ML-DSA-44 seed restore using output-buffer storage

Turn 2449 restored both stock keys with 2,048 bytes of separate polynomial storage. In this independent implementation, the wallet finishes rows 3, 2, 1, then 0. It keeps two polynomials in 1,248 bytes of the unfinished secret key and 288 bytes of the unfinished public key. Before writing each row, it moves all live result coefficients into the first 768 secret-key bytes. The layout proof checks those byte ranges and the lifetime of every completed row.

For 24 public fixture seeds, both memory layouts reproduced every byte of the stock 1,312-byte public key and 2,560-byte secret key. All 48 signatures verified and all 48 changed messages failed verification. On one pinned {platform.machine()} core, median restore time was {med['borrowed']/1000:.2f} µs using output storage and {med['separate']/1000:.2f} µs using a separate 1,536-byte buffer with the same arithmetic. The timing includes the native call and Python dispatch. Each row regenerates four secret polynomials from the seed. These timings compare the two layouts in this implementation.

The output-buffer path requires zero additional polynomial-array bytes. It still uses both output buffers, a 1,024-byte read-only root table, SHAKE state, scalar temporaries and stack. Device peak RAM, physical leakage and secure erasure remain unmeasured. The original SIT-BIP-0002 Z4 replay passed all 35 checks at the 395,009 WU fee-input ceiling. The cross-CPU provenance veto remains open.
'''
    if MARK in prior:
        require(prior.count(MARK) == 1, 'duplicate archive marker')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        handle.write(original_bytes + section.encode('utf-8'))
    try:
        pdf = temp/'draft-check.pdf'
        subprocess.run(['typst','compile','--root',str(ROOT),str(staged),str(pdf)], check=True, cwd=ROOT)
        with pdf.open('rb') as handle:
            require(handle.read(5) == b'%PDF-', 'draft compile')
        require(DRAFT.read_bytes() == original_bytes, 'draft changed during verification')
        os.chmod(staged, DRAFT.stat().st_mode)
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    os.chdir(ROOT)
    formal = proofs()
    frozen = subprocess.run([sys.executable,str(Z4)], cwd=ROOT, text=True, capture_output=True, timeout=240)
    require(frozen.returncode == 0, (frozen.stdout + frozen.stderr)[-2000:])
    line = next((s for s in reversed(frozen.stdout.splitlines()) if s.startswith('PASS:')), '')
    for token in ('Z4_Z2DF_FEE_ENVELOPE_R65_FROZEN','cap=395009','freeze_sha16=535d800c00b75bd4','35/35'):
        require(token in line, f'Z4 receipt missing {token}')
    published = releases()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as dirname:
        temp = Path(dirname)
        result = {'z3': z3.get_version_string(), 'lemmas': formal, 'z4_replay': line,
                  'public_pdfs_verified': len(published), 'v13_sha256': V13,
                  'machine': platform.machine(), 'pinned_cpu': core, 'compiler': subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
                  'panel': panel(build(temp)),
                  'scope': 'Public deterministic fixtures. Source-level polynomial storage and pinned software restore times. No device peak-memory, leakage or cross-CPU qualification.'}
        result['draft'] = archive(result, temp)
        result['status'] = 'PASS'
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
