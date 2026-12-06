"""Check a bounded-stack ML-DSA-44 receiving-key fingerprint against native keygen."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import statistics
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
Q = 8380417
START = '// BEGIN release_mldsa44_streamed_key_fingerprint_z3'
END = '// END release_mldsa44_streamed_key_fingerprint_z3'

C = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>
#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error This SHAKE state byte view requires a little-endian host
#endif
#define Q 8380417u
#define GUARD_CAP 4096
static const uint32_t roots[256] = {ROOT_VALUES};
static const uint64_t rc[24] = {
  0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,
  0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,
  0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,
  0x80000001ULL,0x8000000080008008ULL
};
static const unsigned rotation[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static const unsigned dest[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
static uint64_t rol(uint64_t a, unsigned n) { return (a << n) | (a >> (64-n)); }
static void keccak(uint64_t a[25]) {
  uint64_t col[5];
  for (unsigned round=0; round<24; ++round) {
    for (unsigned x=0; x<5; ++x) col[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
    for (unsigned x=0; x<5; ++x) {
      uint64_t d=col[(x+4)%5]^rol(col[(x+1)%5],1);
      for (unsigned y=0; y<25; y+=5) a[y+x]^=d;
    }
    uint64_t t=a[1];
    for (unsigned j=0; j<24; ++j) {
      uint64_t next=a[dest[j]];
      a[dest[j]]=rol(t,rotation[j]);
      t=next;
    }
    for (unsigned row=0; row<25; row+=5) {
      for (unsigned x=0; x<5; ++x) col[x]=a[row+x];
      for (unsigned x=0; x<5; ++x) a[row+x]=col[x]^((~col[(x+1)%5])&col[(x+2)%5]);
    }
    a[0]^=rc[round];
  }
}
typedef struct { uint64_t a[25]; unsigned rate,pos; } Shake;
static void init(Shake *s,unsigned rate) { memset(s,0,sizeof(*s)); s->rate=rate; }
static void put(Shake *s,uint8_t b) {
  ((uint8_t *)s->a)[s->pos++]^=b;
  if (s->pos==s->rate) { keccak(s->a); s->pos=0; }
}
static void absorb(Shake *s,const uint8_t *p,size_t n) {
  for (size_t i=0; i<n; ++i) put(s,p[i]);
}
static void finish(Shake *s) {
  ((uint8_t *)s->a)[s->pos]^=0x1f;
  ((uint8_t *)s->a)[s->rate-1]^=0x80;
  keccak(s->a); s->pos=0;
}
static uint8_t take(Shake *s) {
  if (s->pos==s->rate) { keccak(s->a); s->pos=0; }
  return ((uint8_t *)s->a)[s->pos++];
}
static uint32_t add(uint32_t a,uint32_t b) { uint32_t t=a+b; return t>=Q?t-Q:t; }
static uint32_t sub(uint32_t a,uint32_t b) { return a>=b?a-b:a+Q-b; }
static uint32_t mul(uint32_t a,uint32_t b) { return (uint64_t)a*b%Q; }
static void ntt(uint32_t *a) {
  unsigned k=0;
  for (unsigned len=128; len; len/=2) {
    for (unsigned i=0; i<256; i+=2*len) {
      uint32_t z=roots[++k];
      for (unsigned j=i; j<i+len; ++j) {
        uint32_t t=mul(z,a[j+len]), v=a[j];
        a[j]=add(v,t); a[j+len]=sub(v,t);
      }
    }
  }
}
static void inverse(uint32_t *a) {
  unsigned k=256;
  for (unsigned len=1; len<256; len*=2) {
    for (unsigned i=0; i<256; i+=2*len) {
      uint32_t z=Q-roots[--k];
      for (unsigned j=i; j<i+len; ++j) {
        uint32_t u=a[j], v=a[j+len];
        a[j]=add(u,v); a[j+len]=mul(z,sub(u,v));
      }
    }
  }
  for (unsigned i=0; i<256; ++i) a[i]=mul(a[i],INV_256);
}
static void small(Shake *x,const uint8_t seed[64],unsigned index,uint32_t *a) {
  init(x,136); absorb(x,seed,64); put(x,index); put(x,0); finish(x);
  unsigned i=0;
  while (i<256) {
    unsigned b=take(x);
    for (unsigned shift=0; shift<=4 && i<256; shift+=4) {
      unsigned t=(b>>shift)&15;
      if (t<15) a[i++]=sub(2,t%5);
    }
  }
}
static uint32_t matrix_coefficient(Shake *x) {
  uint32_t v;
  do {
    v=take(x); v|=(uint32_t)take(x)<<8; v|=(uint32_t)(take(x)&127)<<16;
  } while (v>=Q);
  return v;
}
/* The caller owns the fixture and result. All mutable derivation workspace is local. */
static uint8_t fixture_seed[32], result[64];
static void scan(void) {
  Shake x,h;
  uint8_t rho[32], private_seed[64];
  uint32_t row[256], s[256];
  init(&x,136); absorb(&x,fixture_seed,32); put(&x,4); put(&x,4); finish(&x);
  for (unsigned i=0; i<32; ++i) rho[i]=take(&x);
  for (unsigned i=0; i<64; ++i) private_seed[i]=take(&x);
  init(&h,136); absorb(&h,rho,32);
  for (unsigned r=0; r<4; ++r) {
    memset(row,0,sizeof(row));
    for (unsigned c=0; c<4; ++c) {
      small(&x,private_seed,c,s); ntt(s);
      init(&x,168); absorb(&x,rho,32); put(&x,c); put(&x,r); finish(&x);
      for (unsigned i=0; i<256; ++i) row[i]=add(row[i],mul(matrix_coefficient(&x),s[i]));
    }
    inverse(row); small(&x,private_seed,4+r,s);
    uint32_t bits=0; unsigned occupied=0;
    for (unsigned i=0; i<256; ++i) {
      uint32_t high=(add(row[i],s[i])+4095u)>>13;
      bits|=high<<occupied; occupied+=10;
      while (occupied>=8) { put(&h,(uint8_t)bits); bits>>=8; occupied-=8; }
    }
  }
  finish(&h);
  for (unsigned i=0; i<64; ++i) result[i]=take(&h);
}
static size_t consumed;
static void fixture_rng(uint8_t *out,size_t n) {
  if (n>sizeof(fixture_seed)-consumed) abort();
  memcpy(out,fixture_seed+consumed,n); consumed+=n;
}
static uint64_t cpu_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)) abort();
  return (uint64_t)t.tv_sec*1000000000u+t.tv_nsec;
}
static void hex(const uint8_t *p,size_t n) {
  for (size_t i=0; i<n; ++i) printf("%02x",(unsigned)p[i]);
}
int main(void) {
  if (sysconf(_SC_PAGESIZE)!=GUARD_CAP) { fputs("requires 4096-byte pages\n",stderr); return 1; }
  char *map=mmap(NULL,3*GUARD_CAP,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  if (map==MAP_FAILED || mprotect(map+GUARD_CAP,GUARD_CAP,PROT_READ|PROT_WRITE)) return 2;
  OQS_init();
  OQS_SIG *sig=OQS_SIG_new("ML-DSA-44");
  uint8_t pk[1312],sk[2560];
  if (!sig || sig->length_public_key!=sizeof(pk) || sig->length_secret_key!=sizeof(sk)) return 3;
  OQS_randombytes_custom_algorithm(fixture_rng);
  for (unsigned n=0; n<32; ++n) {
    for (unsigned i=0; i<32; ++i) fixture_seed[i]=(uint8_t)(53*i+29*n+17);
    consumed=0;
    if (OQS_SIG_keypair(sig,pk,sk)!=OQS_SUCCESS || consumed!=32) return 4;
    ucontext_t caller,worker;
    if (getcontext(&worker)) return 5;
    worker.uc_stack.ss_sp=map+GUARD_CAP; worker.uc_stack.ss_size=GUARD_CAP;
    worker.uc_stack.ss_flags=0; worker.uc_link=&caller;
    makecontext(&worker,scan,0);
    uint64_t start=cpu_ns();
    if (swapcontext(&caller,&worker)) return 6;
    uint64_t elapsed=cpu_ns()-start;
    if (memcmp(result,sk+64,64)) { fprintf(stderr,"tr mismatch on fixture %u\n",n); return 7; }
    printf("%u %" PRIu64 " ",n,elapsed); hex(pk,sizeof(pk)); putchar(' '); hex(result,64); putchar('\n');
  }
  OQS_SIG_free(sig); OQS_destroy();
  return munmap(map,3*GUARD_CAP)!=0;
}
'''


def native(directory):
    table = ','.join(str(pow(1753, int(f'{i:08b}'[::-1], 2), Q)) for i in range(256))
    source = directory / 'scan.c'
    binary = directory / 'scan'
    source.write_text(C.replace('ROOT_VALUES', table).replace('INV_256', str(pow(256, -1, Q))))
    flags = ['-loqs', '-pthread']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout) + ['-pthread']
    subprocess.run(['cc', '-std=c11', '-O2', '-fno-stack-clash-protection', '-Wl,-z,now', str(source), '-o', str(binary), *flags], check=True)
    run = subprocess.run([str(binary)], check=True, stdout=subprocess.PIPE, text=True, timeout=90)
    times, seen = [], set()
    for expected, line in enumerate(run.stdout.splitlines()):
        index, ns, pk_hex, tr_hex = line.split()
        pk, tr = bytes.fromhex(pk_hex), bytes.fromhex(tr_hex)
        reference = hashlib.shake_256(pk).digest(64)
        if int(index) != expected or len(pk) != 1312 or tr != reference or tr in seen or int(ns) <= 0:
            raise ValueError(f'independent public-key check failed on fixture {expected}')
        altered = pk[:-1] + bytes([pk[-1] ^ 1])
        if hashlib.shake_256(altered).digest(64) == tr:
            raise ValueError('changed public key matched')
        seen.add(tr)
        times.append(int(ns))
    if len(seen) != 32:
        raise ValueError('incomplete native corpus')
    return dict(fixtures=len(seen), guarded_stack_B=4096, caller_seed_B=32, caller_result_B=64,
                polynomial_buffers_B=2048, constant_root_table_B=1024,
                median_thread_ns=statistics.median(times), total_thread_ns=sum(times))


def proofs():
    results = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.add(*constraints)
        outcome = solver.check()
        if outcome != expected:
            raise RuntimeError(f'{name} returned {outcome}')
        results[name] = str(outcome)

    q = z3.Int('canonical_coefficient')
    high = (q + 4095) / 8192
    check('high_outside_ten_bits', z3.unsat, q >= 0, q < Q, z3.Or(high < 0, high > 1023))
    fields = [z3.BitVec(f'coefficient{i}', 10) for i in range(4)]
    reservoir = z3.BitVecVal(0, 32)
    occupied = 0
    emitted = []
    for field in fields:
        reservoir = reservoir | (z3.ZeroExt(22, field) << occupied)
        occupied += 10
        while occupied >= 8:
            emitted.append(z3.Extract(7, 0, reservoir))
            reservoir = z3.LShR(reservoir, 8)
            occupied -= 8
    if occupied or len(emitted) != 5 or 32 + 4 * (256 // 4) * len(emitted) != 1312:
        raise ValueError('public-key encoding length')
    packed = z3.Concat(*reversed(emitted))
    check('stream_disagrees_with_encoding', z3.unsat, packed != z3.Concat(*reversed(fields)))
    disclosures, refs = z3.Ints('disclosures refs')
    budget = [disclosures >= 1, refs >= 0, disclosures + refs == 1023,
              3973 * disclosures + 3907 * refs <= 4000000]
    check('47_disclosures_in_charge_only_budget', z3.sat, *budget, disclosures == 47)
    check('48_or_more_disclosures_in_charge_only_budget', z3.unsat, *budget, disclosures >= 48)
    return results


def archive(scan):
    section = f'''{START}
= Recognizing a restored ML-DSA-44 receiving key

A wallet with a previously recorded 64-byte ML-DSA public-key fingerprint can compare it with a fresh derivation from its 32-byte algorithm seed. The scanner fed the public matrix seed and each encoded coefficient directly into SHAKE256. Across {scan['fixtures']} deterministic public fixtures, its fingerprint matched both the field in the native liboqs secret key and Python's hash of the native 1,312-byte public key. Changing the final public-key byte changed the reference fingerprint on every fixture.

The Linux host supplied one 4,096-byte writable stack page between two inaccessible pages. The scanner used two 1,024-byte polynomial buffers, a 1,024-byte read-only root table and no heap allocation. The caller supplied 32 bytes of input and 64 bytes of output outside the stack. Median thread time was {scan['median_thread_ns']/1000:.3f} microseconds, including the context switches. Turn 2293 measured full public-key reconstruction under an 8,192-byte guard. The operations return different outputs. This test covers recognition when the wallet already holds the fingerprint. HD derivation, signing, device RAM and leakage require separate evidence.

SIT-BIP-0002 still charges 3,973 WU for disclosure and 3,907 WU for a reference. For 1,023 checks at these prices, 47 disclosures and 976 references consume 3,999,963 WU. Z3 excludes 48 or more disclosures at that count. This bound counts the specified charges alone. A complete block also needs space for its other data. The wallet fingerprint introduces no consensus field.

The Turn 2291 RT-Q3D receipt reported seven cap crossings and a Q5 source error. The link to a live Q5 pricing run remains unverified. The Red-Team veto stays open.
{END}'''
    original = DRAFT.read_bytes()
    doc = original.decode('utf-8')
    if doc.count(START) != doc.count(END) or doc.count(START) > 1:
        raise ValueError('ambiguous archive markers')
    if START in doc:
        if doc.index(START) > doc.index(END):
            raise ValueError('reversed archive markers')
        # A replay can have a different timing. Preserve the first verified receipt.
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(DRAFT), os.devnull], check=True)
        return 'already archived'
    sep = '\r\n' if b'\r\n' in original else '\n'
    payload = original + (sep * 2 + section.replace('\n', sep) + sep).encode()
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        stage = Path(tmp) / 'candidate.typ'
        # Compile next to the source so its relative imports and image paths resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(payload)
            pdf = stage.with_suffix('.pdf')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
            if pdf.read_bytes()[:5] != b'%PDF-' or DRAFT.read_bytes() != original:
                raise RuntimeError('draft changed during build or PDF output missing')
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    if digest != PUBLIC_HASH:
        raise ValueError('public v1.3 digest mismatch')
    formal = proofs()
    with tempfile.TemporaryDirectory() as tmp:
        scan = native(Path(tmp))
    draft = archive(scan) if args.update_draft else 'verification only'
    print(json.dumps(dict(status='PASS', native=scan, z3=z3.get_version_string(), proofs=formal,
                          public_v13_sha256=digest, draft=draft), sort_keys=True))


if __name__ == '__main__':
    main()
