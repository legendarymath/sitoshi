#!/usr/bin/env python3
"""SIT-BIP-0002 R6.5-H1: one canonical relay codec for the ML-DSA-44 hint field.

Resolves RT-HNT (Turn 2245). RT-HNT measured the combinatorial-rank hint codec
(T2233, at most 51 B) at 0.437x a native ML-DSA-44 verify for heavy records, over
the 0.2x relay budget, and the Rice-4 codec (T2224, at most 59 B) at 0.0278x.
H1 makes Rice-4 the only relay hint codec, removes the rank codec and DEFLATE
mode from the relay path, and pins rules H1.1-H1.5. Relay-layer only.

Gate
  A. Z3: for every weight m in 1..80 the unary quotient total is at most
     (1024-m)//16, so a record is at most 1 + ceil((5m + (1024-m)//16)/8) B; max 59.
  B. Canonicality: 81 boundary + 20,000 random hint sets round-trip; every
     accepted record in a 40,000-record fuzz corpus re-encodes byte-identically.
  C. liboqs interop: 128 fresh ML-DSA-44 signatures relayed as one Rice-4 packet
     restore byte-identically, verify, and reject a wrong payment digest.
  D. A native C decoder written here matches the T2224 Python decoder on every
     record; worst-case decode is at most 0.2x native ML-DSA-44 verify, pinned core.
Exit 0 only if every check passes.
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
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RICE_PATH = ROOT / 'implementation/consensus/mldsa44_bounded_rice_hint_relay.py'
BUDGET = 0.2
NL = chr(10)
FAIL = []

RULES = [
    'H1.1 A relay hint record is Rice-4: weight byte m (m <= 80), then for each FIPS 204 hint position p (global index 0..1023, ascending) the gap g = p - prev - 1 = 16q + r is sent as q zero bits, one 1 bit, and r in 4 bits MSB-first; the record is zero-padded to a byte. Nonzero padding, trailing bytes, m > 80 or any position >= 1024 make the record invalid.',
    'H1.2 Receivers decode every record to the canonical 84-byte FIPS 204 hint field before hashing or weighing; txid, wtxid and witness weight are computed over decoded bytes only, never packet bytes (RT-HNT HNT1).',
    'H1.3 Exactly one encoding per hint: decode(x) = h implies encode(h) = x. The combinatorial-rank codec (T2233) and DEFLATE mode (T2224) are not relay codecs (RT-HNT HNT2-HNT4); the Python rank decoder stays a reference oracle only.',
    'H1.4 Worst-case record is 59 B; worst-case native decode must be at most 0.2x native ML-DSA-44 verify on the slowest supported core.',
    'H1.5 Relay-only: 0 consensus bytes; frozen v1.2 charges (ML-DSA-44 3,907 WU) unchanged.',
]


def gate(name, ok, detail=''):
    if not ok:
        FAIL.append('%s: %s' % (name, str(detail)[:240]))
    return ok


spec = importlib.util.spec_from_file_location('h1_rice', RICE_PATH)
rice = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rice)
rice_sha = hashlib.sha256(RICE_PATH.read_bytes()).hexdigest()

cpu = sorted(os.sched_getaffinity(0))[0]
os.sched_setaffinity(0, {cpu})


def py_dec(rec):
    try:
        h, used = rice.rice_decode(rec, 0)
    except ValueError:
        return None
    return h if used == len(rec) else None


# ---------------------------------------------------------------- A. Z3 bound
import z3  # noqa: E402

z3_unsat = 0
for m in range(1, 81):
    q = [z3.Int('q%d' % i) for i in range(m)]
    r = [z3.Int('r%d' % i) for i in range(m)]
    s = z3.Solver()
    for i in range(m):
        s.add(q[i] >= 0, r[i] >= 0, r[i] <= 15)
    s.add(z3.Sum([16 * q[i] + r[i] for i in range(m)]) <= 1024 - m)
    s.add(z3.Sum(q) > (1024 - m) // 16)
    if s.check() == z3.unsat:
        z3_unsat += 1
gate('z3_quotient_bound_all_m', z3_unsat == 80, z3_unsat)
qc = [z3.Int('c%d' % i) for i in range(80)]
sc = z3.Solver()
for v in qc:
    sc.add(v >= 0)
sc.add(z3.Sum(qc) > (1024 - 80) // 16)
control_sat = sc.check() == z3.sat
gate('z3_control_without_gap_sum_is_sat', control_sat)

bound_bytes = [1] + [1 + (5 * m + (1024 - m) // 16 + 7) // 8 for m in range(1, 81)]
max_bound = max(bound_bytes)
gate('analytic_max_59', max_bound == 59, max_bound)
maxima = rice.self_test()
gate('attained_bound_matches_analytic', maxima == bound_bytes, (maxima[:4], bound_bytes[:4]))

# ------------------------------------------------------- B1. round trips
rng = random.Random(0x4831)
boundary = [rice.rice_encode(rice.make_hint(list(range(m - 1)) + [1023] if m else [])) for m in range(81)]
rand_recs = []
rt_bad = 0
for _ in range(20000):
    m = rng.randint(0, 80)
    pts = sorted(rng.sample(range(1024), m))
    h = rice.make_hint(pts)
    e = rice.rice_encode(h)
    if py_dec(e) != h or len(e) > bound_bytes[m]:
        rt_bad += 1
    rand_recs.append(e)
gate('random_roundtrip_and_bound', rt_bad == 0, rt_bad)

# ------------------------------------------------------- C. liboqs interop
import oqs  # noqa: E402

live = []
for i in range(128):
    msg = hashlib.sha256(b'Sitoshi/H1/relay/v1' + i.to_bytes(2, 'big')).digest()
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(msg)
    live.append((pk, msg, sig))
sigs = [s for _, _, s in live]
wire = rice.packet(sigs, 'rice4')
raw = rice.packet(sigs, 'raw')
back = rice.unpack(wire)
gate('relay_restores_signatures', back == sigs)
with oqs.Signature('ML-DSA-44') as ver:
    all_ok = all(ver.verify(m, s, p) for (p, m, _), s in zip(live, back))
    wrong = ver.verify(live[1][1], back[0], live[0][0])
gate('liboqs_verifies_restored', all_ok)
gate('liboqs_rejects_wrong_digest', not wrong)
id_orig = hashlib.sha256(b''.join(sigs)).hexdigest()
id_back = hashlib.sha256(b''.join(back)).hexdigest()
gate('identity_over_decoded_bytes', id_orig == id_back)
live_recs = [rice.rice_encode(s[-84:]) for s in sigs]
live_lens = [len(x) for x in live_recs]
gate('live_le_59', max(live_lens) <= 59, max(live_lens))

# ------------------------------------------------------- B2. fuzz canonicality
base = boundary + rand_recs[:2000] + live_recs
corpus = []
while len(corpus) < 40000:
    op = rng.randrange(5)
    r = bytearray(rng.choice(base))
    if op < 2:
        bit = rng.randrange(8 * len(r))
        r[bit // 8] ^= 1 << (7 - bit % 8)
    elif op == 2:
        if len(r) > 1:
            r = r[:-1]
    elif op == 3:
        r = r + bytes([rng.randrange(256)])
    else:
        r = bytearray([rng.randrange(96)]) + rng.randbytes(rng.randrange(0, 60))
    corpus.append(bytes(r))
accepted = 0
noncanon = 0
for rec in corpus:
    h = py_dec(rec)
    if h is not None:
        accepted += 1
        if rice.rice_encode(h) != rec:
            noncanon += 1
gate('fuzz_accepted_reencode_identical', noncanon == 0, noncanon)
gate('fuzz_exercises_both_paths', 0 < accepted < len(corpus), accepted)

# ------------------------------------------------------- D. native decoder
late = bytearray(boundary[80])
late[-1] |= 1
late = bytes(late)
gate('late_failure_record_rejected_by_python', py_dec(late) is None)
native_set = boundary + live_recs + [late] + rand_recs[:200] + corpus[:3000]

C_SRC = '''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
static int rice_decode(const uint8_t *d, int len, uint8_t *h){
  if(len<1) return -1;
  int w=d[0]; if(w>80) return -1;
  long bit=8, lim=8L*len; int prev=-1; int cnt[4]={0,0,0,0};
  memset(h,0,84);
  for(int k=0;k<w;k++){
    int q=0;
    for(;;){
      if(bit>=lim) return -1;
      int b=(d[bit>>3]>>(7-(bit&7)))&1; bit++;
      if(b) break;
      q++; if(prev+1+16*q>=1024) return -1;
    }
    if(bit+4>lim) return -1;
    int r=0; for(int j=0;j<4;j++){ r=(r<<1)|((d[bit>>3]>>(7-(bit&7)))&1); bit++; }
    int p=prev+1+16*q+r; if(p>=1024) return -1;
    h[k]=(uint8_t)(p&255); cnt[p>>8]++; prev=p;
  }
  int pad=(int)((8-(bit&7))&7);
  if(pad && (d[bit>>3]&((1<<pad)-1))) return -1;
  if((bit+pad)/8!=len) return -1;
  int e=0; for(int j=0;j<4;j++){ e+=cnt[j]; h[80+j]=(uint8_t)e; }
  return 0;
}
static double now_ns(void){ struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t); return t.tv_sec*1e9+t.tv_nsec; }
static int cmpd(const void *a, const void *b){ double x=*(const double*)a, y=*(const double*)b; return x<y?-1:(x>y); }
volatile unsigned sink;
int main(int argc, char **argv){
  if(argc<3) return 2;
  FILE *f=fopen(argv[1],"r"); if(!f) return 2;
  int reps=atoi(argv[2]); int n;
  if(fscanf(f,"%d",&n)!=1) return 2;
  static char hex[600]; uint8_t rec[300], h[84];
  for(int idx=0;idx<n;idx++){
    if(fscanf(f,"%599s",hex)!=1) return 2;
    int len=(int)strlen(hex)/2;
    for(int j=0;j<len;j++){ unsigned v; sscanf(hex+2*j,"%2x",&v); rec[j]=(uint8_t)v; }
    int rc=rice_decode(rec,len,h);
    printf("D %d ",idx);
    if(rc) printf("ERR"); else for(int j=0;j<84;j++) printf("%02x",h[j]);
    double s[5];
    for(int r=0;r<5;r++){ double a=now_ns(); for(int q=0;q<reps;q++){ sink+=(unsigned)rice_decode(rec,len,h); sink+=h[0]; } s[r]=(now_ns()-a)/reps; }
    qsort(s,5,sizeof(double),cmpd);
    printf(" %.1f",s[2]); putchar(10);
  }
  OQS_SIG *sig=OQS_SIG_new("ML-DSA-44"); if(!sig) return 4;
  uint8_t *pk=malloc(sig->length_public_key), *sk=malloc(sig->length_secret_key);
  uint8_t *sg=malloc(sig->length_signature), *bz=malloc(sig->length_signature);
  uint8_t msg[32]; for(int j=0;j<32;j++) msg[j]=(uint8_t)(j*5+3);
  size_t sl; OQS_SIG_keypair(sig,pk,sk); OQS_SIG_sign(sig,sg,&sl,msg,32,sk);
  memcpy(bz,sg,sl); bz[100]^=1;
  if(OQS_SIG_verify(sig,msg,32,sg,sl,pk)!=OQS_SUCCESS) return 5;
  if(OQS_SIG_verify(sig,msg,32,bz,sl,pk)==OQS_SUCCESS) return 6;
  int vr=2000; double sv[5], sz[5];
  for(int r=0;r<5;r++){
    double a=now_ns(); for(int q=0;q<vr;q++) sink+=OQS_SIG_verify(sig,msg,32,sg,sl,pk); sv[r]=(now_ns()-a)/vr;
    a=now_ns(); for(int q=0;q<vr;q++) sink+=OQS_SIG_verify(sig,msg,32,bz,sl,pk); sz[r]=(now_ns()-a)/vr;
  }
  qsort(sv,5,sizeof(double),cmpd); qsort(sz,5,sizeof(double),cmpd);
  printf("V %.1f %.1f",sv[2],sz[2]); putchar(10);
  return 0;
}
'''

native = None
with tempfile.TemporaryDirectory() as td:
    td = Path(td)
    (td / 'h1.c').write_text(C_SRC)
    lines = [str(len(native_set))] + [rec.hex() for rec in native_set]
    (td / 'in.txt').write_text(NL.join(lines) + NL)
    built, berr = False, 'no C compiler'
    for cc in ('gcc', 'cc'):
        if not shutil.which(cc):
            continue
        p = subprocess.run([cc, '-O2', '-std=gnu99', str(td / 'h1.c'), '-o', str(td / 'h1'),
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
        p = subprocess.run([str(td / 'h1'), str(td / 'in.txt'), '400'], capture_output=True, text=True,
                           env=env, timeout=900)
        gate('native_run', p.returncode == 0, (p.returncode, p.stderr[-300:]))
        if p.returncode == 0:
            native = {'D': {}, 'V': None}
            for ln in p.stdout.splitlines():
                parts = ln.split()
                if parts and parts[0] == 'D':
                    native['D'][int(parts[1])] = (parts[2], float(parts[3]))
                elif parts and parts[0] == 'V':
                    native['V'] = (float(parts[1]), float(parts[2]))

if native is None or native['V'] is None or len(native['D']) != len(native_set):
    gate('native_output', False, 'missing native output')
    print(json.dumps({'rule': 'SIT-BIP-0002 R6.5-H1', 'failures': FAIL, 'verdict': 'SIT0002_H1_GATE_FAILED'}, indent=1))
    print('FAIL: SIT-BIP-0002 R6.5-H1 | ' + ' ; '.join(FAIL))
    sys.exit(1)

mismatch = 0
for i, rec in enumerate(native_set):
    h = py_dec(rec)
    expect = h.hex() if h is not None else 'ERR'
    if native['D'][i][0] != expect:
        mismatch += 1
gate('differential_c_vs_t2224_python', mismatch == 0, mismatch)

v_valid, v_bad_z = native['V']
all_ns = [native['D'][i][1] for i in range(len(native_set))]
valid_ns = [native['D'][i][1] for i in range(len(native_set)) if native['D'][i][0] != 'ERR']
boundary_ns = [native['D'][i][1] for i in range(81)]
late_ns = native['D'][81 + len(live_recs)][1]
decode_max = max(all_ns)
ratio_max = decode_max / v_valid
ratio_vs_cheap_reject = (decode_max + v_bad_z) / v_bad_z
gate('worst_decode_within_0p2_verify', ratio_max <= BUDGET, round(ratio_max, 4))

verdict = 'SIT0002_H1_RICE4_SOLE_RELAY_HINT_CODEC' if not FAIL else 'SIT0002_H1_GATE_FAILED'
report = {
    'rule': 'SIT-BIP-0002 R6.5-H1',
    'resolves': 'RT-HNT (T2245) RTHNT_RANK_DECODE_OVER_BUDGET_KEEP_RICE',
    'rules': RULES,
    'rice_source': {'path': str(RICE_PATH.relative_to(ROOT)), 'sha256': rice_sha},
    'pinned_cpu': cpu,
    'z3': {'version': z3.get_version_string(), 'quotient_bound_unsat_weights': z3_unsat, 'control_sat': control_sat},
    'record_bound_B': {'max': max_bound, 'by_weight_sample': {m: bound_bytes[m] for m in (0, 1, 8, 40, 64, 80)}},
    'roundtrip': {'random_sets': 20000, 'failures': rt_bad},
    'fuzz': {'records': len(corpus), 'accepted': accepted, 'noncanonical': noncanon},
    'liboqs': {'signatures': len(sigs), 'restored_identical': back == sigs, 'verified': all_ok,
               'wrong_digest_accepted': wrong, 'packet_raw_B': len(raw), 'packet_rice4_B': len(wire),
               'saved_B': len(raw) - len(wire), 'live_record_mean_B': round(statistics.mean(live_lens), 3),
               'live_record_max_B': max(live_lens), 'saving_vs_84B_mean': round(84 - statistics.mean(live_lens), 3)},
    'native_ns': {'verify_valid': v_valid, 'verify_bad_z': v_bad_z, 'decode_max': decode_max,
                  'decode_median_valid': round(statistics.median(valid_ns), 1),
                  'decode_max_boundary': max(boundary_ns), 'decode_late_failure': late_ns,
                  'records': len(native_set), 'differential_mismatches': mismatch},
    'ratios': {'decode_max_over_verify': round(ratio_max, 4), 'budget': BUDGET,
               'amp_over_cheapest_reject': round(ratio_vs_cheap_reject, 4)},
    'disposition': {'rice4_T2224': 'SOLE relay hint codec', 'rank_T2233': 'archived research; reference oracle only',
                    'deflate_T2224': 'removed from relay (non-canonical, HNT4)', 'consensus_bytes': 0,
                    'frozen_v12_table': 'unchanged (ML-DSA-44 3,907 WU)'},
    'failures': FAIL,
    'verdict': verdict,
    'scope': 'Relay-layer codec only. Native C decoder and liboqs ML-DSA-44 verify on one pinned host core; T2224 Python decoder loaded unchanged. Packet sizes exclude keys, digests and network framing. No Core acceptance test.',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: SIT-BIP-0002 R6.5-H1 | ' + ' ; '.join(FAIL))
    sys.exit(1)
print('PASS: SIT-BIP-0002 R6.5-H1 | %s | z3 %d/80 unsat | max record %d B | fuzz %d accepted, %d noncanonical | 128 sigs packet %d -> %d B | decode max %.0f ns = %.4fx verify %.0f ns | C/Py mismatches %d' % (
    verdict, z3_unsat, max_bound, accepted, noncanon, len(raw), len(wire), decode_max, ratio_max, v_valid, mismatch))
