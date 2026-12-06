"""Compare initial SHAKE read lengths inside a complete standalone Falcon verifier.

The C verifier is a research benchmark for fixed-size Falcon-padded-512 public
keys, signatures and 32-byte payment digests. liboqs is the signing and verdict
oracle. All timed paths use the same C backend. Run from the repository root.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks/falcon512_portable_prefix_payment_panel.json'
SCHEDULES = (1, 8, 9, 10)
COUNT = 192
KEYS = 16
ROUNDS = 24
PASSES = 2
STRIDE = 897 + 666 + 32
SEED = 2053

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { N = 512, Q = 12289, RATE = 136, PK = 897, SIG = 666, ROW = PK + SIG + 32 };
static const uint64_t rc[24] = {
  0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
  0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
  0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
};
static uint64_t rot(uint64_t v, unsigned n) { return (v << n) | (v >> (64-n)); }
static void permute(uint64_t a[25]) {
  static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
  static const unsigned shift[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
  for (unsigned round=0; round<24; ++round) {
    uint64_t col[5];
    for (int x=0; x<5; ++x) col[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
    for (int x=0; x<5; ++x) {
      uint64_t d=col[(x+4)%5]^rot(col[(x+1)%5],1);
      for (int i=x; i<25; i+=5) a[i]^=d;
    }
    uint64_t carry=a[1];
    for (int i=0; i<24; ++i) {
      uint64_t next=a[dst[i]];
      a[dst[i]]=rot(carry,shift[i]);
      carry=next;
    }
    for (int y=0; y<25; y+=5) {
      memcpy(col,a+y,sizeof col);
      for (int x=0; x<5; ++x) a[y+x]=col[x]^((~col[(x+1)%5])&col[(x+2)%5]);
    }
    a[0]^=rc[round];
  }
}
static void xor_byte(uint64_t *a, unsigned i, uint8_t v) {
  a[i/8]^=(uint64_t)v << (8*(i%8));
}
/* The oracle calls this same entry point used by the full verifier. */
int challenge(const uint8_t *row, int initial, uint16_t out[N]) {
  if (initial<1 || initial>10) return -1;
  uint64_t state[25]={0};
  for (unsigned i=0; i<40; ++i) xor_byte(state,i,row[PK+1+i]);
  for (unsigned i=0; i<32; ++i) xor_byte(state,40+i,row[PK+SIG+i]);
  xor_byte(state,72,0x1f);
  xor_byte(state,RATE-1,0x80);
  uint8_t buffer[10*RATE];
  int filled=0, blocks=0, batch=initial;
  while (filled<N) {
    for (int b=0; b<batch; ++b) {
      permute(state);
      for (int i=0; i<RATE; ++i) buffer[b*RATE+i]=(uint8_t)(state[i/8]>>(8*(i%8)));
    }
    blocks+=batch;
    for (int i=0; i<batch*RATE && filled<N; i+=2) {
      unsigned w=((unsigned)buffer[i]<<8)|buffer[i+1];
      if (w<5*Q) out[filled++]=(uint16_t)(w%Q);
    }
    batch=1;
  }
  return blocks;
}

static int rev[N], twist[N], untwist[N], tw[2][N];
static int modpow(int base, int exp) {
  int v=1;
  while (exp) {
    if (exp&1) v=v*base%Q;
    base=base*base%Q;
    exp>>=1;
  }
  return v;
}
int setup(void) {
  int psi=0;
  for (int g=2; g<Q; ++g) {
    int r=modpow(g,(Q-1)/(2*N));
    if (modpow(r,N)==Q-1) { psi=r; break; }
  }
  if (!psi) return 0;
  int inv=modpow(psi,Q-2), omega=psi*psi%Q, omega_inv=inv*inv%Q;
  twist[0]=1;
  untwist[0]=modpow(N,Q-2);
  tw[0][0]=tw[1][0]=1;
  for (int i=1; i<N; ++i) {
    rev[i]=(rev[i>>1]>>1)|((i&1)*(N/2));
    twist[i]=twist[i-1]*psi%Q;
    untwist[i]=untwist[i-1]*inv%Q;
    tw[0][i]=tw[0][i-1]*omega%Q;
    tw[1][i]=tw[1][i-1]*omega_inv%Q;
  }
  return 1;
}
static void transform(int a[N], int inverse) {
  for (int i=0; i<N; ++i) if (rev[i]>i) {
    int t=a[i]; a[i]=a[rev[i]]; a[rev[i]]=t;
  }
  for (int len=2; len<=N; len*=2) {
    for (int base=0; base<N; base+=len) {
      for (int j=0; j<len/2; ++j) {
        int u=a[base+j], v=a[base+j+len/2]*tw[inverse][j*(N/len)]%Q;
        a[base+j]=(u+v>=Q)?u+v-Q:u+v;
        a[base+j+len/2]=(u<v)?u-v+Q:u-v;
      }
    }
  }
}
static int bit(const uint8_t *bytes, int pos) { return (bytes[pos/8]>>(7-pos%8))&1; }
static int decode_key(const uint8_t *pk, int h[N]) {
  if (pk[0]!=9) return 0;
  unsigned acc=0, bits=0, next=1;
  for (int i=0; i<N; ++i) {
    while (bits<14) { acc=(acc<<8)|pk[next++]; bits+=8; }
    bits-=14;
    int v=(int)((acc>>bits)&16383u);
    if (v>=Q) return 0;
    h[i]=v*twist[i]%Q;
  }
  return 1;
}
static int decode_signature(const uint8_t *sig, int s[N], int64_t *norm) {
  if (sig[0]!=0x39) return 0;
  int pos=41*8;
  for (int i=0; i<N; ++i) {
    if (pos+8>SIG*8) return 0;
    int neg=bit(sig,pos++), v=0;
    for (int b=0; b<7; ++b) v=2*v+bit(sig,pos++);
    while (pos<SIG*8 && !bit(sig,pos)) {
      ++pos;
      v+=128;
      if (v>2047) return 0;
    }
    if (pos==SIG*8 || (neg && !v)) return 0;
    ++pos;
    *norm+=(int64_t)v*v;
    s[i]=(neg?Q-v:v)*twist[i]%Q;
  }
  while (pos<SIG*8) if (bit(sig,pos++)) return 0;
  return 1;
}
int verify(const uint8_t *row, int initial) {
  int h[N], s[N];
  uint16_t c[N];
  int64_t norm=0;
  if (!decode_key(row,h) || !decode_signature(row+PK,s,&norm)) return 0;
  if (challenge(row,initial,c)<0) return 0;
  transform(h,0); transform(s,0);
  for (int i=0; i<N; ++i) h[i]=h[i]*s[i]%Q;
  transform(h,1);
  for (int i=0; i<N; ++i) {
    int z=(int)c[i]-h[i]*untwist[i]%Q;
    if (z>Q/2) z-=Q;
    if (z<-(Q/2)) z+=Q;
    norm+=(int64_t)z*z;
  }
  return norm<=34034726;
}
int run_batch(const uint8_t *rows, const uint16_t *order, int count, int initial, int passes) {
  int accepted=0;
  for (int p=0; p<passes; ++p)
    for (int i=0; i<count; ++i) accepted+=verify(rows+(size_t)order[i]*ROW,initial);
  return accepted;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def build(directory):
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(cc, 'A C99 compiler is required')
    source = directory / 'verifier.c'
    library = directory / 'verifier.so'
    source.write_text(C_SOURCE, encoding='ascii')
    flags = ['-std=c99', '-O3', '-fPIC', '-shared']
    subprocess.run([cc, *flags, str(source), '-o', str(library)], check=True)
    backend = ct.CDLL(str(library))
    words = ct.POINTER(ct.c_uint16)
    backend.setup.argtypes = []
    backend.verify.argtypes = [ct.c_char_p, ct.c_int]
    backend.challenge.argtypes = [ct.c_char_p, ct.c_int, words]
    backend.run_batch.argtypes = [ct.c_char_p, words, ct.c_int, ct.c_int, ct.c_int]
    require(backend.setup() == 1, 'NTT root setup failed')
    version = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return backend, {'compiler': version, 'flags': flags, 'c_sha256': sha(source.read_bytes()), 'binary_sha256': sha(library.read_bytes())}


def challenge_oracle(row):
    xof = hashlib.shake_256(row[898:938] + row[-32:])
    blocks = 10
    while True:
        stream = xof.digest(136 * blocks)
        coeff = []
        for offset in range(0, len(stream), 2):
            word = int.from_bytes(stream[offset:offset + 2], 'big')
            if word < 61445:
                coeff.append(word % 12289)
                if len(coeff) == 512:
                    return coeff, offset // 136 + 1
        blocks *= 2


def make_fixtures(backend):
    rows, counts = [], {}
    for key_index in range(KEYS):
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            for j in range(COUNT // KEYS):
                message = hashlib.sha256(f'Sitoshi/prefix-panel/{key_index}/{j}'.encode()).digest()
                sig = signer.sign(message)
                require(len(pk) == 897 and len(sig) == 666, 'Unexpected liboqs encoding')
                row = pk + sig + message
                require(signer.verify(message, sig, pk), 'liboqs rejected its signature')
                wrong = message[:-1] + bytes([message[-1] ^ 1])
                require(not signer.verify(wrong, sig, pk), 'liboqs accepted a changed digest')
                oracle, needed = challenge_oracle(row)
                counts[needed] = counts.get(needed, 0) + 1
                for initial in SCHEDULES:
                    out = (ct.c_uint16 * 512)()
                    blocks = backend.challenge(row, initial, out)
                    require(blocks == max(needed, initial) and list(out) == oracle,
                            f'SHAKE mismatch at payment {len(rows)}, prefix {initial}')
                    require(backend.verify(row, initial) == 1, 'C rejected a valid payment')
                    require(backend.verify(pk + sig + wrong, initial) == 0, 'C accepted changed digest')
                rows.append(row)
    require(len(rows) == COUNT, 'Incomplete fixture panel')
    return rows, counts


def measure(backend, rows):
    packed = b''.join(rows)
    rng = random.Random(SEED)
    # Each path occupies each position and follows each other path once per cycle.
    design = [(0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1)]
    results = []
    linear = (ct.c_uint16 * COUNT)(*range(COUNT))
    for initial in SCHEDULES:
        require(backend.run_batch(packed, linear, COUNT, initial, 1) == COUNT, 'Warmup failed')
    for _ in range(ROUNDS // len(design)):
        sequence = design.copy()
        rng.shuffle(sequence)
        for treatment in sequence:
            ids = list(range(COUNT))
            rng.shuffle(ids)
            order = (ct.c_uint16 * COUNT)(*ids)
            paths = [SCHEDULES[i] for i in treatment]
            samples = {}
            for initial in paths:
                start = time.thread_time_ns()
                valid = backend.run_batch(packed, order, COUNT, initial, PASSES)
                elapsed = time.thread_time_ns() - start
                require(valid == COUNT * PASSES and elapsed > 0, 'Timed batch failed')
                samples[initial] = elapsed
            results.append({'order': paths, 'payment_order': ids, 'batch_thread_cpu_ns': samples})
    ratios = {}
    for initial in SCHEDULES:
        paired = [r['batch_thread_cpu_ns'][initial] / r['batch_thread_cpu_ns'][1] for r in results]
        q1, _, q3 = statistics.quantiles(paired, method='inclusive')
        per_check = [r['batch_thread_cpu_ns'][initial] / (COUNT * PASSES) for r in results]
        ratios[initial] = {'median_ns_per_verify': statistics.median(per_check),
                           'median_paired_ratio_to_one_block': statistics.median(paired),
                           'paired_ratio_q1': q1, 'paired_ratio_q3': q3,
                           'rounds_faster_than_one_block': sum(x < 1 for x in paired)}
    return results, ratios


def main():
    require(__debug__, 'Run with normal Python settings')
    allowed = sorted(os.sched_getaffinity(0))
    cpu = int(os.environ.get('SITOSHI_BENCH_CPU', allowed[len(allowed) // 2]))
    require(cpu in allowed, 'Requested CPU is outside process affinity')
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pinning failed')
    with tempfile.TemporaryDirectory() as tmp:
        backend, build_info = build(Path(tmp))
        rows, counts = make_fixtures(backend)
        rounds, ratios = measure(backend, rows)
    data = {'schema': 1, 'algorithm': 'Falcon-padded-512', 'backend': 'standalone scalar C99',
            'scope': 'Stock-format verification of 32-byte payment digests. No FE-1 reconstruction, Bitcoin sighash generation or block-work calibration.',
            'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
            'liboqs_version': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()),
            'build': build_info, 'keys': KEYS, 'payments': COUNT, 'passes_per_batch': PASSES,
            'fixture_encoding': 'hex(public_key[897] || signature[666] || message[32])',
            'public_fixtures': [r.hex() for r in rows], 'adaptive_block_histogram': counts,
            'timing_clock': 'thread_time_ns around one native batch call', 'order_seed': SEED,
            'rounds': rounds, 'summary_by_initial_blocks': ratios}
    encoded = (json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode()
    DEST.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DEST.parent, delete=False) as handle:
        temp = Path(handle.name)
        try:
            handle.write(encoded)
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        require(temp.read_bytes() == encoded, 'Dataset readback mismatch')
        os.replace(temp, DEST)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)), 'sha256': sha(encoded),
                      'cpu': cpu, 'adaptive_block_histogram': counts, 'summary': ratios}, sort_keys=True))


if __name__ == '__main__':
    main()
