"""Check generated NTT roots in the public arithmetic of a stock ML-DSA-44 payment.

Run without arguments for a fresh receipt. --archive also appends the first
passing receipt to the working specification after a successful Typst build.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 8380417
N = 256
GEN = 1753
PIN = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
I = ct.c_int32
B = ct.c_uint8


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def schedule_proof():
    def reference_reverse(x):
        return z3.Concat(*[z3.Extract(k, k, x) for k in range(8)])

    def native_reverse(x):
        x = ((x & 85) << 1) | (z3.LShR(x, 1) & 85)
        x = ((x & 51) << 2) | (z3.LShR(x, 2) & 51)
        return (x << 4) | z3.LShR(x, 4)

    require(pow(GEN, 256, Q) == Q - 1 and pow(GEN, 512, Q) == 1, 'root order')
    j = z3.BitVec('j', 8)
    results = []
    for s in range(8):
        m = 1 << s
        g = z3.LShR(native_reverse(j), 8 - s)
        exp = z3.BV2Int(reference_reverse(m + g))
        inverse_exp = z3.BV2Int(reference_reverse(m + (m - 1 - g)))
        expected = (2 * z3.BV2Int(j) + 1) * (1 << (7 - s))
        reconstructed = z3.LShR(native_reverse(g), 8 - s)
        solver = z3.Solver()
        solver.add(z3.ULT(j, m), z3.Or(z3.UGE(g, m), reconstructed != j,
                                      exp != expected, exp + inverse_exp != 256))
        verdict = solver.check()
        require(verdict == z3.unsat, f'root schedule stage {s}: {verdict}')
        results.append(str(verdict))
    return results


C_SOURCE = r'''
#include <stdint.h>
#include <string.h>
#define Q 8380417
#define N 256
ROOT_DECLARATION
static inline int mul(int a, int b) { return (int)((int64_t)a*b % Q); }
static inline int add(int a, int b) { int v=a+b; return v>=Q ? v-Q : v; }
static inline int sub(int a, int b) { int v=a-b; return v<0 ? v+Q : v; }
static unsigned reverse8(unsigned x) {
    x=((x&85u)<<1)|((x>>1)&85u);
    x=((x&51u)<<2)|((x>>2)&51u);
    return ((x<<4)&255u)|(x>>4);
}
static void transform(int a[N], int inverse) {
    for (int stage=0; stage<8; ++stage) {
        int s=inverse ? 7-stage : stage;
        int m=1<<s, span=128>>s;
#if !LOOKUP
        int root=1753;
        for (int i=s; i<7; ++i) root=mul(root,root);
        int stride=mul(root,root);
#endif
        for (int j=0; j<m; ++j) {
#if LOOKUP
            int g=j;
            int w=inverse ? Q-table[2*m-1-g] : table[m+g];
#else
            int g=(int)(reverse8((unsigned)j)>>(8-s));
            if (inverse) g=m-1-g;
            int w=inverse ? Q-root : root;
            if (j+1<m) root=mul(root,stride);
#endif
            int start=2*g*span;
            for (int i=start; i<start+span; ++i) {
                int x=a[i], y=a[i+span];
                if (inverse) {
                    a[i]=add(x,y);
                    a[i+span]=mul(sub(x,y),w);
                } else {
                    int t=mul(w,y);
                    a[i]=add(x,t);
                    a[i+span]=sub(x,t);
                }
            }
        }
    }
    if (inverse) for (int i=0; i<N; ++i) a[i]=mul(a[i],Q-(Q-1)/256);
}
/* All inputs are public. Matrix entries already use the NTT representation. */
void recover_high(const int32_t *matrix, const int32_t *z, const int32_t *t1,
                  const int32_t *challenge, const uint8_t *hint, uint8_t *out) {
    int zh[4*N], ch[N], row[N];
    memcpy(zh,z,sizeof zh);
    memcpy(ch,challenge,sizeof ch);
    for (int k=0; k<4; ++k) transform(zh+k*N,0);
    transform(ch,0);
    for (int r=0; r<4; ++r) {
        for (int i=0; i<N; ++i) row[i]=t1[r*N+i]<<13;
        transform(row,0);
        for (int i=0; i<N; ++i) {
            int64_t sum=0;
            for (int k=0; k<4; ++k)
                sum+=(int64_t)matrix[(4*r+k)*N+i]*zh[k*N+i];
            row[i]=sub((int)(sum%Q),mul(ch[i],row[i]));
        }
        transform(row,1);
        for (int i=0; i<N; ++i) {
            const int gamma=(Q-1)/88;
            int v=row[i], high=(v+gamma-1)/(2*gamma);
            int low=v-high*(2*gamma);
            if (high==44) { high=0; low=v-Q; }
            if (hint[r*N+i]) high=(high+(low>0 ? 1 : 43))%44;
            out[r*N+i]=(uint8_t)high;
        }
    }
}
'''


def build(directory, lookup):
    name = 'lookup' if lookup else 'generated'
    src = directory / (name + '.c')
    obj = directory / (name + '.so')
    roots = [pow(GEN, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
    decl = 'static const int table[256]={' + ','.join(map(str, roots)) + '};' if lookup else ''
    src.write_text(C_SOURCE.replace('ROOT_DECLARATION', decl))
    subprocess.run(['cc', '-std=c11', '-O3', '-shared', '-fPIC', '-DLOOKUP=' + str(int(lookup)), str(src), '-o', str(obj)], check=True)
    lib = ct.CDLL(str(obj))
    fn = lib.recover_high
    fn.argtypes = [ct.POINTER(I)] * 4 + [ct.POINTER(B)] * 2
    fn.restype = None
    sizes = subprocess.check_output(['size', '-A', str(obj)], text=True)
    sections = {m[1]: int(m[2]) for m in re.finditer(r'^\s*(\.\S+)\s+(\d+)\s+\d+', sizes, re.M)}
    require('.text' in sections, 'ELF section receipt')
    return fn, {k: sections.get(k, 0) for k in ('.text', '.rodata')}


def unpack(buf, bits, count):
    require(len(buf)*8 == bits*count, 'packed field length')
    value = int.from_bytes(buf, 'little')
    return [(value >> (bits*i)) & ((1 << bits)-1) for i in range(count)]


def matrix_from_seed(rho):
    values = []
    for row in range(4):
        for col in range(4):
            xof = hashlib.shake_128(rho + bytes([col, row]))
            length = 840
            while True:
                raw = xof.digest(length)
                poly = [int.from_bytes(raw[i:i+3], 'little') & 0x7fffff for i in range(0, length, 3)]
                valid = [v for v in poly if v < Q]
                if len(valid) >= N:
                    values.extend(valid[:N])
                    break
                length *= 2
    return (I*len(values))(*values)


def ball(seed):
    xof = hashlib.shake_256(seed)
    raw = xof.digest(136)
    signs = int.from_bytes(raw[:8], 'little')
    offset = 8
    c = [0]*N
    for i in range(N-39, N):
        while True:
            if offset == len(raw):
                raw = xof.digest(2*len(raw))
            b = raw[offset]
            offset += 1
            if b <= i:
                break
        c[i] = c[b]
        c[b] = Q-1 if signs & 1 else 1
        signs >>= 1
    return (I*N)(*c)


def fixture(pk, sig):
    require(len(pk) == 1312 and len(sig) == 2420, 'stock encoding lengths')
    z = [(1 << 17)-v for v in unpack(sig[32:2336], 18, 1024)]
    require(all(abs(v) < (1 << 17)-78 for v in z), 'response norm')
    hints = [0]*1024
    last = 0
    for row, end in enumerate(sig[-4:]):
        require(last <= end <= 80, 'hint boundary')
        positions = list(sig[2336+last:2336+end])
        require(positions == sorted(set(positions)), 'hint order')
        for pos in positions:
            hints[256*row+pos] = 1
        last = end
    require(not any(sig[2336+last:2416]), 'hint padding')
    return (matrix_from_seed(pk[:32]), (I*1024)(*[v % Q for v in z]),
            (I*1024)(*unpack(pk[32:], 10, 1024)), ball(sig[:32]), (B*1024)(*hints))


def challenge_matches(pk, message, sig, high):
    tr = hashlib.shake_256(pk).digest(64)
    mu = hashlib.shake_256(tr + bytes(2) + message).digest(64)
    packed = bytearray()
    for i in range(0, len(high), 4):
        a, b, c, d = high[i:i+4]
        packed.extend((a | b<<6 | c<<12 | d<<18).to_bytes(3, 'little'))
    return hashlib.shake_256(mu + packed).digest(32) == sig[:32]


def payment_panel(functions):
    cases = []
    corpus = hashlib.sha256()
    for i in range(24):
        msg = hashlib.sha256(b'Sitoshi public payment fixture' + i.to_bytes(4, 'little')).digest()
        changed = bytes([msg[0]^1]) + msg[1:]
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk) and not signer.verify(changed, sig, pk), 'stock controls')
        args = fixture(pk, sig)
        outputs = []
        for fn in functions:
            out = (B*1024)()
            fn(*args, out)
            require(challenge_matches(pk, msg, sig, out), 'stock challenge reconstruction')
            require(not challenge_matches(pk, changed, sig, out), 'changed payment accepted')
            outputs.append(bytes(out))
        require(outputs[0] == outputs[1], 'reconstructed high bits differ')
        corpus.update(pk + sig + msg + outputs[0])
        cases.append((*args, (B*1024)()))
    raw = [[], []]
    for r in range(12):
        for mode in (r % 2, 1-r % 2):
            fn = functions[mode]
            start = time.thread_time_ns()
            for _ in range(4):
                for args in cases:
                    fn(*args)
            raw[mode].append((time.thread_time_ns()-start)/(4*len(cases)))
    delta = [b-a for a, b in zip(*raw)]
    return {'stock_valid': 24, 'stock_changed_rejected': 24, 'kernel_challenge_matches': 48,
            'kernel_changed_rejected': 48, 'corpus_sha256': corpus.hexdigest(),
            'order': ['lookup', 'generated'], 'raw_ns_per_payment_kernel': raw,
            'medians_ns': list(map(statistics.median, raw)), 'paired_generated_extra_ns': statistics.median(delta),
            'generated_faster_pairs': sum(d < 0 for d in delta)}


def original_replay():
    script = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z4_z2df_fee_envelope_freeze.py'
    for args in ([], ['--self-test']):
        proc = subprocess.run([sys.executable, str(script), *args], cwd=ROOT, text=True, capture_output=True, timeout=150)
        for line in proc.stdout.splitlines():
            if proc.returncode == 0 and line.startswith('PASS:') and all(x in line for x in ('Z4_Z2DF_FEE_ENVELOPE_R65_FROZEN', 'cap=395009', '35/35')):
                return line
    raise RuntimeError('Z4 replay missing or failed: ' + (proc.stdout + proc.stderr)[-1200:])


def verify_archive():
    folder = ROOT / 'specs/releases'
    manifest = (folder/'SHA256SUMS.txt').read_text()
    seen = {}
    for line in manifest.splitlines():
        if not line.strip():
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        require(name and digest and name[0] not in seen, 'checksum manifest entry')
        seen[name[0]] = hashlib.sha256((folder/name[0]).read_bytes()).hexdigest()
        require(seen[name[0]] == digest[0].lower(), name[0])
    require(set(seen) == {p.name for p in folder.glob('*.pdf')}, 'manifest coverage')
    require(seen.get('Sitoshi-PQ-BTC-v1.3.pdf') == PIN, 'public v1.3 digest')
    return len(seen)


def archive(panel, sections):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    source = draft.read_bytes()
    marker = '// release-generated-roots-payment-v1'
    if marker.encode() in source:
        return 'existing entry retained'
    a, b = panel['medians_ns']
    text = f'''\n\n{marker}
== ML-DSA-44 payment verification with generated transform roots

A verifier can visit the independent butterfly groups of each stage in bit-reversed order. Their root exponents then form an arithmetic progression. Starting from 1753, the implementation generates successive roots with modular multiplication. Eight Z3 queries excluded a missing inverse mapping, an out-of-range group or a wrong exponent in the modeled schedules.

Two native kernels reconstructed identical high bits on 24 fresh liboqs payments. Each reproduced all 24 signed challenges and rejected all 24 changed messages. The lookup implementation declared 1,024 bytes of root entries. The generated implementation declared none. Compiled read-only data occupied {sections[0]['.rodata']} and {sections[1]['.rodata']} bytes, respectively, in the two shared objects.

The median thread times were {a/1000:.2f} microseconds with lookup and {b/1000:.2f} microseconds with generated roots. The generated kernel was faster in {panel['generated_faster_pairs']} of 12 paired rounds. Each call includes 13 transforms, the matrix product, hint application and native dispatch. Matrix expansion, signature parsing and challenge hashing were outside the timed interval. These are software verifier measurements on one pinned core.

The original SIT-BIP-0002 Z4 rule passed its 35 checks at 395,009 WU. Native arm64, Apple Silicon and riscv64 evidence remains outstanding under the Z5 release gate.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        candidate = Path(tmp)/'candidate.typ'
        # Keep relative imports and assets anchored to the draft directory.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
            f.write(source + text.encode())
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'check.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == source, 'archival draft changed during compile')
            os.chmod(candidate, draft.stat().st_mode & 0o777)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    lemmas = schedule_proof()
    original = original_replay()
    count = verify_archive()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        funcs, sections = zip(*(build(Path(tmp), mode) for mode in (True, False)))
        panel = payment_panel(funcs)
    result = {'status': 'PASS', 'stage_queries': lemmas, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'machine': os.uname().machine, 'pinned_cpu': cpu, 'z3': z3.get_version_string(),
              'elf_section_bytes_lookup_then_generated': sections, 'panel': panel, 'original_replay': original,
              'public_pdfs_verified': count, 'v13_sha256': PIN,
              'scope': 'Public synthetic payments. Warm arithmetic kernel with expanded matrix and unpacked inputs. Signed fixtures and timing vary per run.'}
    result['draft'] = archive(panel, sections) if args.archive else 'verification only'
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
