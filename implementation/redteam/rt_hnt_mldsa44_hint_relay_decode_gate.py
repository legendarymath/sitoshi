#!/usr/bin/env python3
"""RT-HNT: red-team gate for ML-DSA-44 relay hint codecs.

Targets
  * T2233 rank record (implementation/formal/release_mldsa44_hint_record_capacity_z3.py), <= 51 B
  * T2224 Rice-4 record (implementation/consensus/mldsa44_bounded_rice_hint_relay.py), <= 59 B

Attacks / checks
  1. Differential: an independent native C decoder for each codec must agree with the
     teammates' Python decoders on every live, boundary and fuzzed record.
  2. Canonicality: every accepted record must re-encode to the identical bytes, so a
     peer cannot mint distinct packets for one signature.
  3. liboqs strictness (SUF / witness malleability): non-canonical or altered hint
     fields on real signatures must all be rejected.
  4. Relay CPU amplification: a peer can send the largest valid records with invalid
     signatures, so the receiver decodes before it verifies. Worst-case native decode
     time must stay <= 0.2 x native ML-DSA-44 verify (the 1.2x honest-work rule).
The amplification result is the finding and sets the verdict. Only implementation or
cross-check failures exit non-zero.
"""
import hashlib
import importlib.util
import json
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
REL_PATH = ROOT / 'implementation/formal/release_mldsa44_hint_record_capacity_z3.py'
RICE_PATH = ROOT / 'implementation/consensus/mldsa44_bounded_rice_hint_relay.py'
BUDGET = 0.2
FAIL = []


def gate(name, ok, detail=None):
    if not ok:
        FAIL.append('%s: %s' % (name, str(detail)[:300]))
    return ok


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


rel = load('rt_hnt_rel', REL_PATH)
rice = load('rt_hnt_rice', RICE_PATH)
import oqs  # noqa: E402

cpu = sorted(os.sched_getaffinity(0))[0]
os.sched_setaffinity(0, {cpu})


def rank_dec(rec):
    try:
        return rel.decode(rec)
    except (ValueError, RuntimeError):
        return None


def rice_dec(rec):
    try:
        h, used = rice.rice_decode(rec, 0)
    except ValueError:
        return None
    return h if used == len(rec) else None


# ------------------------------------------------------------ live fixtures
live = []
for i in range(256):
    msg = hashlib.sha256(b'Sitoshi/RT-HNT/v1' + i.to_bytes(2, 'big')).digest()
    with oqs.Signature('ML-DSA-44') as s:
        pk = s.generate_keypair()
        sig = s.sign(msg)
    live.append((pk, msg, sig))

rank_live, rice_live, weights = [], [], []
for pk, msg, sig in live:
    h = sig[-84:]
    a, b = rel.encode(h), rice.rice_encode(h)
    gate('live_rank_roundtrip', rank_dec(a) == h)
    gate('live_rice_roundtrip', rice_dec(b) == h)
    rank_live.append(a)
    rice_live.append(b)
    weights.append(h[83])
gate('rank_le_51', max(map(len, rank_live)) <= 51, max(map(len, rank_live)))
gate('rice_le_59', max(map(len, rice_live)) <= 59, max(map(len, rice_live)))

# ------------------------------------------------- liboqs strictness (SUF)

def mutations(h):
    h = bytes(h)
    ends = list(h[80:84])
    w = ends[3]
    out = {}
    if w < 80:
        m = bytearray(h); m[w] = 1; out['nonzero_padding'] = bytes(m)
    begin = 0
    for poly in range(4):
        e = ends[poly]
        if e - begin >= 2:
            if 'unordered' not in out:
                m = bytearray(h); m[begin], m[begin + 1] = m[begin + 1], m[begin]; out['unordered'] = bytes(m)
            if 'duplicate' not in out:
                m = bytearray(h); m[begin + 1] = m[begin]; out['duplicate'] = bytes(m)
        begin = e
    if ends[1] < 80:
        m = bytearray(h); m[80] = ends[1] + 1; out['ends_decreasing'] = bytes(m)
    m = bytearray(h); m[83] = 81; out['ends_over_omega'] = bytes(m)
    if w > 0:
        m = bytearray(h); m[w - 1] = 0
        for j in range(4):
            if m[80 + j] == w:
                m[80 + j] = w - 1
        out['drop_last_hint'] = bytes(m)
    return out


suf = {'tested': 0, 'rejected': 0, 'accepted': [], 'by_kind': {}}
with oqs.Signature('ML-DSA-44') as ver:
    for idx, (pk, msg, sig) in enumerate(live[:64]):
        gate('suf_control_valid', ver.verify(msg, sig, pk))
        for kind, mh in mutations(sig[-84:]).items():
            try:
                ok = ver.verify(msg, sig[:-84] + mh, pk)
            except Exception:  # noqa: BLE001
                ok = False
            suf['tested'] += 1
            suf['by_kind'][kind] = suf['by_kind'].get(kind, 0) + 1
            if ok:
                suf['accepted'].append((idx, kind))
            else:
                suf['rejected'] += 1
liboqs_strict = not suf['accepted']

# ------------------------------------------------------------ record corpus
rng = random.Random(0x484E54)
ROWS = rel.ROWS
used = sum(r[1] for r in ROWS)
records = []  # (kind, bytes, label)
for r in rank_live:
    records.append(('R', r, 'live'))
for k, (start, tags, width, unit, count) in enumerate(ROWS):
    for rk in sorted({0, count - 1, rng.randrange(count)}):
        records.append(('R', rel.pack_rank(k, rk), 'bound'))
for _ in range(1200):
    k = rng.randrange(len(ROWS))
    start, tags, width, unit, count = ROWS[k]
    ln = max(0, width + rng.choice([0, 0, 0, 0, -1, 1]))
    records.append(('R', bytes([start + rng.randrange(tags)]) + rng.randbytes(ln), 'fuzz'))
for _ in range(300):
    r = bytearray(rng.choice(rank_live))
    bit = rng.randrange(8 * len(r))
    r[bit // 8] ^= 1 << (bit % 8)
    records.append(('R', bytes(r), 'fuzz'))
for tag in range(used, 256):
    records.append(('R', bytes([tag]) + rng.randbytes(rng.randrange(0, 52)), 'fuzz'))

rice_bound = []
for m in range(81):
    pts = list(range(m - 1)) + [1023] if m else []
    rice_bound.append(rice.rice_encode(rice.make_hint(pts)))
for r in rice_live:
    records.append(('Q', r, 'live'))
for r in rice_bound:
    records.append(('Q', r, 'bound'))
base = rice_live + rice_bound
for _ in range(1800):
    r = bytearray(rng.choice(base))
    op = rng.randrange(4)
    if op < 2:
        bit = rng.randrange(8 * len(r)); r[bit // 8] ^= 1 << (bit % 8)
    elif op == 2 and len(r) > 1:
        r = r[:-1]
    else:
        r = r + bytes([rng.randrange(256)])
    records.append(('Q', bytes(r), 'fuzz'))

# Python decode, canonicality
py_out = []
canon_bad = 0
accepted = {'R': 0, 'Q': 0}
for kind, rec, label in records:
    h = rank_dec(rec) if kind == 'R' else rice_dec(rec)
    py_out.append(h)
    if h is not None:
        accepted[kind] += 1
        again = rel.encode(h) if kind == 'R' else rice.rice_encode(h)
        if again != rec:
            canon_bad += 1
gate('canonical_reencode', canon_bad == 0, canon_bad)

# ------------------------------------------------------------ native decoder
C_SRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#define NS 1024
#define WMAX 80
#define LIMBS 7
#define HINT 84
typedef struct { uint64_t l[LIMBS]; } big;
static big *T;
static int RS[WMAX+1], RT[WMAX+1], RW[WMAX+1];
#define CB(n,k) (&T[(size_t)(n)*(WMAX+1)+(k)])
static void badd(big *r, const big *a, const big *b){
  unsigned __int128 c=0;
  for(int i=0;i<LIMBS;i++){ c += (unsigned __int128)a->l[i] + b->l[i]; r->l[i]=(uint64_t)c; c >>= 64; }
  if(c){ fprintf(stderr,"overflow\n"); exit(3); }
}
static int bcmpx(const big *a, const big *b){
  for(int i=LIMBS-1;i>=0;i--) if(a->l[i]!=b->l[i]) return a->l[i]<b->l[i]?-1:1;
  return 0;
}
static void bsub(big *a, const big *b){
  uint64_t br=0;
  for(int i=0;i<LIMBS;i++){ unsigned __int128 t=(unsigned __int128)a->l[i]-b->l[i]-br; a->l[i]=(uint64_t)t; br=((uint64_t)(t>>64))?1:0; }
}
static void build(void){
  T = calloc((size_t)(NS+1)*(WMAX+1), sizeof(big));
  CB(0,0)->l[0]=1;
  for(int n=1;n<=NS;n++){ CB(n,0)->l[0]=1; for(int k=1;k<=WMAX;k++) badd(CB(n,k),CB(n-1,k),CB(n-1,k-1)); }
}
static void make_hint(const uint16_t *p, int w, uint8_t *h){
  memset(h,0,HINT); int cnt[4]={0,0,0,0};
  for(int i=0;i<w;i++){ h[i]=(uint8_t)(p[i]&255); cnt[p[i]>>8]++; }
  int e=0; for(int j=0;j<4;j++){ e+=cnt[j]; h[80+j]=(uint8_t)e; }
}
static int rank_decode(const uint8_t *r, int len, uint8_t *h){
  if(len<1) return -1;
  int tag=r[0];
  for(int w=0;w<=WMAX;w++){
    if(tag>=RS[w] && tag<RS[w]+RT[w]){
      int width=RW[w];
      if(len!=1+width) return -1;
      uint8_t b[LIMBS*8]; memset(b,0,sizeof b);
      for(int j=0;j<width;j++) b[j]=r[len-1-j];
      unsigned carry=(unsigned)(tag-RS[w]);
      for(int j=width;j<LIMBS*8 && carry;j++){ carry+=b[j]; b[j]=(uint8_t)(carry&255); carry>>=8; }
      big rank;
      for(int i=0;i<LIMBS;i++){ uint64_t v=0; for(int j=7;j>=0;j--) v=(v<<8)|b[i*8+j]; rank.l[i]=v; }
      if(bcmpx(&rank,CB(NS,w))>=0) return -1;
      uint16_t pos[WMAX]; int end=NS;
      for(int i=w;i>=1;i--){
        int lo=i-1, hi=end;
        while(hi-lo>1){ int mid=(lo+hi)>>1; if(bcmpx(CB(mid,i),&rank)<=0) lo=mid; else hi=mid; }
        pos[i-1]=(uint16_t)lo; bsub(&rank,CB(lo,i)); end=lo;
      }
      for(int i=0;i<LIMBS;i++) if(rank.l[i]) return -1;
      make_hint(pos,w,h); return 0;
    }
  }
  return -1;
}
static int rice_decode(const uint8_t *d, int len, uint8_t *h){
  if(len<1) return -1;
  int w=d[0]; if(w>WMAX) return -1;
  long bit=8, limit=8L*len; int prev=-1; uint16_t pos[WMAX];
  for(int k=0;k<w;k++){
    int p=prev+1;
    for(;;){
      if(bit>=limit) return -1;
      int m=(d[bit>>3]>>(7-(bit&7)))&1; bit++;
      if(m) break;
      p+=16; if(p>=1024) return -1;
    }
    if(bit+4>limit) return -1;
    int rem=0; for(int j=0;j<4;j++){ rem=(rem<<1)|((d[bit>>3]>>(7-(bit&7)))&1); bit++; }
    prev=p+rem; if(prev>=1024) return -1;
    pos[k]=(uint16_t)prev;
  }
  int pad=(int)((8-(bit&7))&7);
  if(pad && (d[bit>>3] & ((1<<pad)-1))) return -1;
  if((bit+pad)/8 != len) return -1;
  make_hint(pos,w,h); return 0;
}
static double now_ns(void){ struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t); return t.tv_sec*1e9+t.tv_nsec; }
static int cmpd(const void *a, const void *b){ double x=*(const double*)a, y=*(const double*)b; return x<y?-1:(x>y); }
volatile unsigned sink;
int main(int argc, char **argv){
  if(argc<3) return 2;
  FILE *f=fopen(argv[1],"r"); int reps=atoi(argv[2]);
  char tok[16]; int nr;
  if(fscanf(f,"%15s %d",tok,&nr)!=2) return 2;
  for(int w=0;w<nr;w++) if(fscanf(f,"%d %d %d",&RS[w],&RT[w],&RW[w])!=3) return 2;
  build();
  int n; if(fscanf(f,"%15s %d",tok,&n)!=2) return 2;
  static char hex[1024]; char kind[4]; uint8_t rec[512], h[HINT];
  for(int idx=0;idx<n;idx++){
    if(fscanf(f,"%3s %1023s",kind,hex)!=2) return 2;
    int len=(int)strlen(hex)/2;
    for(int j=0;j<len;j++){ unsigned v; sscanf(hex+2*j,"%2x",&v); rec[j]=(uint8_t)v; }
    int (*fn)(const uint8_t*,int,uint8_t*) = kind[0]=='R' ? rank_decode : rice_decode;
    int rc=fn(rec,len,h);
    printf("D %d ",idx);
    if(rc) printf("ERR"); else for(int j=0;j<HINT;j++) printf("%02x",h[j]);
    double s[5];
    for(int r=0;r<5;r++){ double a=now_ns(); for(int q=0;q<reps;q++){ fn(rec,len,h); sink+=h[0]; } s[r]=(now_ns()-a)/reps; }
    qsort(s,5,sizeof(double),cmpd);
    printf(" %.1f\n",s[2]);
  }
  OQS_SIG *sig=OQS_SIG_new("ML-DSA-44"); if(!sig){ fprintf(stderr,"no ML-DSA-44\n"); return 4; }
  uint8_t *pk=malloc(sig->length_public_key), *sk=malloc(sig->length_secret_key);
  uint8_t *sg=malloc(sig->length_signature), *bc=malloc(sig->length_signature), *bz=malloc(sig->length_signature);
  uint8_t msg[32]; for(int j=0;j<32;j++) msg[j]=(uint8_t)(j*7+1);
  size_t sl; OQS_SIG_keypair(sig,pk,sk); OQS_SIG_sign(sig,sg,&sl,msg,32,sk);
  memcpy(bc,sg,sl); bc[0]^=1; memcpy(bz,sg,sl); bz[100]^=1;
  if(OQS_SIG_verify(sig,msg,32,sg,sl,pk)!=OQS_SUCCESS) return 5;
  if(OQS_SIG_verify(sig,msg,32,bc,sl,pk)==OQS_SUCCESS) return 6;
  int vr=reps*4; double sv[5], sb[5], sz[5];
  for(int r=0;r<5;r++){
    double a=now_ns(); for(int q=0;q<vr;q++) sink+=OQS_SIG_verify(sig,msg,32,sg,sl,pk); sv[r]=(now_ns()-a)/vr;
    a=now_ns(); for(int q=0;q<vr;q++) sink+=OQS_SIG_verify(sig,msg,32,bc,sl,pk); sb[r]=(now_ns()-a)/vr;
    a=now_ns(); for(int q=0;q<vr;q++) sink+=OQS_SIG_verify(sig,msg,32,bz,sl,pk); sz[r]=(now_ns()-a)/vr;
  }
  qsort(sv,5,sizeof(double),cmpd); qsort(sb,5,sizeof(double),cmpd); qsort(sz,5,sizeof(double),cmpd);
  printf("V %.1f %.1f %.1f %zu\n",sv[2],sb[2],sz[2],(size_t)(NS+1)*(WMAX+1)*sizeof(big));
  return 0;
}
'''

native = None
with tempfile.TemporaryDirectory() as td:
    td = Path(td)
    (td / 'hnt.c').write_text(C_SRC)
    lines = ['ROWS %d' % len(ROWS)] + ['%d %d %d' % (r[0], r[1], r[2]) for r in ROWS]
    lines.append('REC %d' % len(records))
    lines += ['%s %s' % (k, rec.hex()) for k, rec, _ in records]
    (td / 'in.txt').write_text('\n'.join(lines) + '\n')
    built, berr = False, ''
    for cc in ('gcc', 'cc'):
        if not shutil.which(cc):
            continue
        p = subprocess.run([cc, '-O2', '-std=gnu99', str(td / 'hnt.c'), '-o', str(td / 'hnt'),
                            '-I/usr/local/include', '-L/usr/local/lib', '-loqs', '-lcrypto', '-lm', '-lpthread'],
                           capture_output=True, text=True)
        if p.returncode == 0:
            built = True
            break
        berr = p.stderr[-400:]
    gate('native_build', built, berr)
    if built:
        env = dict(os.environ)
        env['LD_LIBRARY_PATH'] = '/usr/local/lib:' + env.get('LD_LIBRARY_PATH', '')
        p = subprocess.run([str(td / 'hnt'), str(td / 'in.txt'), '40'], capture_output=True, text=True,
                           env=env, timeout=600)
        gate('native_run', p.returncode == 0, (p.returncode, p.stderr[-300:]))
        if p.returncode == 0:
            native = {'D': {}, 'V': None}
            for ln in p.stdout.splitlines():
                parts = ln.split()
                if parts and parts[0] == 'D':
                    native['D'][int(parts[1])] = (parts[2], float(parts[3]))
                elif parts and parts[0] == 'V':
                    native['V'] = [float(parts[1]), float(parts[2]), float(parts[3]), int(parts[4])]

if native is None or native['V'] is None or len(native['D']) != len(records):
    gate('native_output', False, 'missing native output')
    print(json.dumps({'rule': 'RT-HNT', 'failures': FAIL, 'verdict': 'RTHNT_GATE_FAILED'}, indent=1))
    print('FAIL: RT-HNT | ' + ' ; '.join(FAIL))
    sys.exit(1)

mismatch = 0
for i, (kind, rec, label) in enumerate(records):
    expect = py_out[i].hex() if py_out[i] is not None else 'ERR'
    if native['D'][i][0] != expect:
        mismatch += 1
gate('differential_c_vs_python', mismatch == 0, mismatch)

v_valid, v_bad_ctilde, v_bad_z, table_B = native['V']


def weight_of(i):
    return py_out[i][83] if py_out[i] is not None else None


def stats(kind, pred=lambda i: True):
    ns = [native['D'][i][1] for i, r in enumerate(records) if r[0] == kind and pred(i)]
    if not ns:
        return None
    ns.sort()
    return {'n': len(ns), 'median_ns': round(statistics.median(ns), 1),
            'p99_ns': round(ns[min(len(ns) - 1, int(0.99 * len(ns)))], 1), 'max_ns': round(ns[-1], 1)}


rank_all = stats('R')
rank_heavy = stats('R', lambda i: weight_of(i) is not None and weight_of(i) >= 72)
rank_live_s = stats('R', lambda i: records[i][2] == 'live')
rice_all = stats('Q')
rice_live_s = stats('Q', lambda i: records[i][2] == 'live')
rank_buckets = {}
for lo in (0, 20, 40, 60):
    s = stats('R', lambda i, lo=lo: weight_of(i) is not None and lo <= weight_of(i) < lo + 20 + (1 if lo == 60 else 0))
    rank_buckets['%d-%d' % (lo, lo + 19 + (1 if lo == 60 else 0))] = s

rank_worst = rank_heavy['median_ns'] if rank_heavy else rank_all['max_ns']
rank_ratio = rank_worst / v_valid
rank_max_ratio = rank_all['max_ns'] / v_valid
rice_ratio = rice_all['max_ns'] / v_valid
rank_cheap_reject_amp = (rank_worst + v_bad_z) / v_bad_z

# ---------------------------------------------------- Python reference cost

def py_time(fn, arg, reps):
    xs = []
    for _ in range(5):
        t = time.thread_time_ns()
        for _ in range(reps):
            fn(arg)
        xs.append((time.thread_time_ns() - t) / reps)
    return statistics.median(xs)


heavy_rank = rel.pack_rank(80, ROWS[80][4] - 1)
heavy_rice = rice_bound[80]
py_rank_ns = py_time(rank_dec, heavy_rank, 10)
py_rice_ns = py_time(rice_dec, heavy_rice, 200)
pk0, msg0, sig0 = live[0]
with oqs.Signature('ML-DSA-44') as ver:
    py_verify_ns = py_time(lambda s: ver.verify(msg0, s, pk0), sig0, 200)

# ------------------------------------------------------- byte trade-off
saved = [b - a for a, b in zip(map(len, rank_live), map(len, rice_live))]
mean_rank_B = statistics.mean(map(len, rank_live))
mean_rice_B = statistics.mean(map(len, rice_live))
extra_ns_live = rank_live_s['median_ns'] - rice_live_s['median_ns']

# DEFLATE malleability note (T2224 'deflate' mode)
blob = b''.join(s[-84:] for _, _, s in live[:16])
d9, d0 = zlib.compress(blob, 9), zlib.compress(blob, 0)
deflate_same = rice.decode_hints(d9, 16, 'deflate') == rice.decode_hints(d0, 16, 'deflate')
deflate_noncanonical = deflate_same and d9 != d0

if not liboqs_strict:
    verdict = 'RTHNT_LIBOQS_ACCEPTS_NONCANONICAL_HINT'
elif rank_ratio <= BUDGET and rice_ratio <= BUDGET:
    verdict = 'RTHNT_BOTH_CODECS_CANONICAL_WITHIN_BUDGET'
elif rice_ratio <= BUDGET:
    verdict = 'RTHNT_RANK_DECODE_OVER_BUDGET_KEEP_RICE'
else:
    verdict = 'RTHNT_BOTH_CODECS_OVER_BUDGET'
if FAIL:
    verdict = 'RTHNT_GATE_FAILED'

report = {
    'rule': 'RT-HNT',
    'targets': {'rank': 'T2233 release_mldsa44_hint_record_capacity_z3 (<=51 B)', 'rice': 'T2224 mldsa44_bounded_rice_hint_relay (<=59 B)'},
    'pinned_cpu': cpu,
    'corpus': {'records': len(records), 'accepted': accepted, 'differential_mismatches': mismatch,
               'canonical_reencode_violations': canon_bad},
    'liboqs_hint_strictness': {'tested': suf['tested'], 'rejected': suf['rejected'], 'by_kind': suf['by_kind'],
                               'accepted_mutations': suf['accepted'][:10]},
    'native_ns': {'verify_valid': v_valid, 'verify_bad_ctilde': v_bad_ctilde, 'verify_bad_z': v_bad_z,
                  'rank_all': rank_all, 'rank_weight_ge_72': rank_heavy, 'rank_live': rank_live_s,
                  'rank_by_weight': rank_buckets, 'rice_all': rice_all, 'rice_live': rice_live_s,
                  'rank_table_bytes': table_B},
    'ratios_to_valid_verify': {'rank_worst_class': round(rank_ratio, 4), 'rank_max': round(rank_max_ratio, 4),
                               'rice_max': round(rice_ratio, 4), 'budget': BUDGET,
                               'rank_amp_over_cheapest_reject': round(rank_cheap_reject_amp, 3)},
    'python_reference_ns': {'rank_w80': py_rank_ns, 'rice_w80': py_rice_ns, 'verify': py_verify_ns,
                            'rank_over_verify': round(py_rank_ns / py_verify_ns, 2)},
    'bytes_live_256': {'rank_mean_B': round(mean_rank_B, 3), 'rice_mean_B': round(mean_rice_B, 3),
                       'rank_saving_mean_B': round(statistics.mean(saved), 3), 'rank_saving_max_B': max(saved),
                       'weight_min_median_max': [min(weights), statistics.median(weights), max(weights)],
                       'extra_native_decode_ns_live_median': round(extra_ns_live, 1)},
    'deflate_mode_noncanonical': deflate_noncanonical,
    'required_rule_pins': [
        'HNT1 relay hint records are decoded to the canonical 84-byte FIPS 204 field; tx identity is hashed over decoded bytes, never packet bytes',
        'HNT2 a relay hint codec is admissible only if worst-case native decode <= 0.2x ML-DSA-44 verify on the slowest supported core',
        'HNT3 the Python rank decoder is a reference oracle only and never sits on the relay path',
        'HNT4 DEFLATE packets are non-canonical; if kept, per-peer accounting must charge decoded bytes',
    ],
    'failures': FAIL,
    'verdict': verdict,
    'scope': 'Native C decoders and liboqs ML-DSA-44 verify on one pinned host core; Python oracles from teammates loaded unchanged. Relay-layer only: 0 consensus bytes, witness weight and frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: RT-HNT | ' + ' ; '.join(FAIL))
    sys.exit(1)
print('PASS: RT-HNT | %s | verify %.0f ns | rank w>=72 %.0f ns (%.3fx) max %.0f ns | rice max %.0f ns (%.4fx) | rank saves %.2f B/sig mean, %d max | liboqs rejected %d/%d mutations | py rank %.0fx verify | table %d B' % (
    verdict, v_valid, rank_worst, rank_ratio, rank_all['max_ns'], rice_all['max_ns'], rice_ratio,
    statistics.mean(saved), max(saved), suf['rejected'], suf['tested'], py_rank_ns / py_verify_ns, table_B))
