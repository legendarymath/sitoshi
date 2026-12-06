"""Compare two exact public BIP-86 terminal-opening checks. Run from any directory."""
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sr1h_bip86_batch_opening_inversion.json'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
TAG = hashlib.sha256(b'TapTweak').digest()

NATIVE = r'''
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <algorithm>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
void ok(int value) { if (value != 1) throw std::runtime_error("OpenSSL failure"); }
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
struct State {
    EC_GROUP *group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    BN_CTX *ctx = BN_CTX_new();
    BIGNUM *p = BN_new(), *order = BN_new();
    unsigned char prefix[64];
    State() {
        if (!group || !ctx || !p || !order) throw std::bad_alloc();
        ok(EC_GROUP_get_curve_GFp(group, p, nullptr, nullptr, ctx));
        ok(EC_GROUP_get_order(group, order, ctx));
        SHA256(reinterpret_cast<const unsigned char*>("TapTweak"), 8, prefix);
        std::memcpy(prefix + 32, prefix, 32);
    }
    ~State() { BN_free(order); BN_free(p); BN_CTX_free(ctx); EC_GROUP_free(group); }
    Point point() {
        Point out(EC_POINT_new(group), EC_POINT_free);
        if (!out) throw std::bad_alloc();
        return out;
    }
    void mul(BIGNUM *r, const BIGNUM *a, const BIGNUM *b) { ok(BN_mod_mul(r,a,b,p,ctx)); }
    void sqr(BIGNUM *r, const BIGNUM *a) { ok(BN_mod_sqr(r,a,p,ctx)); }
    void add(BIGNUM *r, const BIGNUM *a, const BIGNUM *b) { ok(BN_mod_add(r,a,b,p,ctx)); }
    void sub(BIGNUM *r, const BIGNUM *a, const BIGNUM *b) { ok(BN_mod_sub(r,a,b,p,ctx)); }
};
struct Frame {
    BN_CTX *ctx;
    explicit Frame(BN_CTX *c): ctx(c) { BN_CTX_start(ctx); }
    ~Frame() { BN_CTX_end(ctx); }
    BIGNUM *take() { BIGNUM *r = BN_CTX_get(ctx); if (!r) throw std::bad_alloc(); return r; }
};
struct Row {
    BIGNUM *x, *q, *t, *X, *Y, *Z, *den, *before;
    explicit Row(Frame &f): x(f.take()), q(f.take()), t(f.take()), X(f.take()),
        Y(f.take()), Z(f.take()), den(f.take()), before(f.take()) {}
};
bool direct(State &s, const Row &r, const EC_POINT *tpoint) {
    Frame frame(s.ctx);
    BIGNUM *out_x = frame.take();
    auto internal = s.point();
    if (!EC_POINT_set_compressed_coordinates_GFp(s.group,internal.get(),r.x,0,s.ctx)) return false;
    ok(EC_POINT_add(s.group,internal.get(),internal.get(),tpoint,s.ctx));
    if (EC_POINT_is_at_infinity(s.group,internal.get())) return false;
    ok(EC_POINT_get_affine_coordinates_GFp(s.group,internal.get(),out_x,nullptr,s.ctx));
    return BN_cmp(out_x,r.q) == 0;
}
int run(State &s, bool batch, const unsigned char *records, unsigned n,
        const unsigned char *test_tweaks, unsigned *inversions) {
    if (n == 0 || n > 1024) return -1;
    Frame f(s.ctx);
    std::vector<Row> rows;
    rows.reserve(n);
    for (unsigned i=0; i<n; ++i) rows.emplace_back(f);
    BIGNUM *acc=f.take(), *zinv=f.take(), *z3=f.take(), *inv2v=f.take();
    BIGNUM *u=f.take(), *v=f.take(), *rhs=f.take(), *y=f.take();
    BIGNUM *a=f.take(), *b=f.take(), *seven=f.take();
    ok(BN_one(acc)); ok(BN_set_word(seven,7));
    auto tp = s.point();
    unsigned char tagged[96], digest[32];
    std::memcpy(tagged,s.prefix,64);
    std::vector<unsigned> ordinary;
    ordinary.reserve(n);
    *inversions=0;
    for (unsigned i=0; i<n; ++i) {
        Row &r=rows[i];
        const unsigned char *wire=records+64*i;
        std::memcpy(tagged+64,wire,32);
        SHA256(tagged,sizeof(tagged),digest);
        const unsigned char *t=test_tweaks ? test_tweaks+32*i : digest;
        if (!BN_bin2bn(wire,32,r.x) || !BN_bin2bn(wire+32,32,r.q) || !BN_bin2bn(t,32,r.t)) throw std::bad_alloc();
        if (BN_cmp(r.x,s.p)>=0 || BN_cmp(r.q,s.p)>=0 || BN_cmp(r.t,s.order)>=0) return 0;
        ok(EC_POINT_mul(s.group,tp.get(),r.t,nullptr,nullptr,s.ctx));
        if (!batch || BN_is_zero(r.t)) {
            if (!direct(s,r,tp.get())) return 0;
            continue;
        }
        ok(EC_POINT_get_Jprojective_coordinates_GFp(s.group,tp.get(),r.X,r.Y,r.Z,s.ctx));
        // Equal affine x requires the ordinary doubling or infinity rule.
        s.sqr(a,r.Z); s.mul(a,a,r.x);
        if (BN_cmp(a,r.X)==0) {
            if (!direct(s,r,tp.get())) return 0;
            continue;
        }
        s.add(a,r.Y,r.Y); s.mul(r.den,a,r.Z);
        if (BN_is_zero(r.den)) throw std::runtime_error("nonzero tweak has zero denominator");
        if (!BN_copy(r.before,acc)) throw std::bad_alloc();
        s.mul(acc,acc,r.den);
        ordinary.push_back(i);
    }
    if (ordinary.empty()) return 1;
    if (!BN_mod_inverse(a,acc,s.p,s.ctx) || !BN_copy(acc,a)) throw std::runtime_error("batch inverse");
    ++*inversions;
    for (auto it=ordinary.rbegin(); it!=ordinary.rend(); ++it) {
        Row &r=rows[*it];
        s.mul(b,acc,r.before); s.mul(acc,acc,r.den);  // b = 1/(2YZ)
        s.add(a,r.Y,r.Y); s.mul(zinv,b,a);
        s.sqr(a,zinv); s.mul(u,r.X,a); s.mul(a,a,zinv); s.mul(v,r.Y,a);
        s.sqr(z3,r.Z); s.mul(z3,z3,r.Z); s.mul(inv2v,b,r.Z); s.mul(inv2v,inv2v,z3);
        // For T=(u,v), q=x(P+T) fixes 2vy = x^3+7+v^2-(q+x+u)(x-u)^2.
        s.sqr(rhs,r.x); s.mul(rhs,rhs,r.x); s.add(rhs,rhs,seven);
        s.sub(a,r.x,u); s.sqr(a,a); s.add(b,r.q,r.x); s.add(b,b,u); s.mul(a,a,b);
        s.sqr(y,v); s.add(y,y,rhs); s.sub(y,y,a); s.mul(y,y,inv2v);
        if (BN_is_odd(y)) return 0;
        s.sqr(a,y);
        if (BN_cmp(a,rhs)!=0) return 0;
    }
    return 1;
}
}
extern "C" const char *library_version() { return OpenSSL_version(OPENSSL_VERSION); }
extern "C" int check(unsigned mode, const unsigned char *records, unsigned count,
                      const unsigned char *test_tweaks, unsigned *inversions) {
    try {
        static thread_local State state;
        return run(state,mode!=0,records,count,test_tweaks,inversions);
    } catch (...) { return -1; }
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def enc(value):
    return value.to_bytes(32, 'big')


def add(left, right):
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u and (y + v) % P == 0:
        return None
    num, den = (3*x*x, 2*y) if left == right else (v-y, u-x)
    slope = num * pow(den, -1, P) % P
    out = (slope*slope - x - u) % P
    return out, (slope*(x-out)-y) % P


def base_table():
    table = [G]
    for _ in range(255):
        table.append(add(table[-1], table[-1]))
    return table


def point(table, scalar):
    result = None
    for i in range(scalar.bit_length()):
        if (scalar >> i) & 1:
            result = add(result, table[i])
    return result


def fixtures(table, count):
    records, opposite = [], []
    coverage = set()
    for i in range(count):
        secret = int.from_bytes(hashlib.sha256(b'Sitoshi public opening control v1' + enc(i)).digest(), 'big')
        require(0 < secret < N, 'fixture scalar')
        x, y = point(table, secret)
        internal = N-secret if y & 1 else secret
        key = enc(x)
        tweak = int.from_bytes(hashlib.sha256(TAG + TAG + key).digest(), 'big')
        require(0 < tweak < N and tweak not in (internal, N-internal), 'fixture exceptional tweak')
        output = point(table, (internal+tweak) % N)
        wrong = point(table, (tweak-internal) % N)
        require(output[0] != wrong[0], 'ambiguous fixture')
        records.append(key + enc(output[0]))
        opposite.append(key + enc(wrong[0]))
        coverage.add((y & 1, output[1] & 1))
    require(len(coverage) == 4, 'both source and output parities required')
    return records, opposite


def bind(path):
    lib = ctypes.CDLL(str(path))
    lib.check.argtypes = [ctypes.c_uint, ctypes.c_char_p, ctypes.c_uint, ctypes.c_char_p,
                          ctypes.POINTER(ctypes.c_uint)]
    lib.check.restype = ctypes.c_int
    lib.library_version.restype = ctypes.c_char_p
    return lib


def checked(lib, mode, payload, tweaks=None, expected=True):
    require(len(payload) % 64 == 0, 'fixture framing')
    count = len(payload) // 64
    require(tweaks is None or len(tweaks) == 32*count, 'fixture tweak framing')
    inversions = ctypes.c_uint()
    result = lib.check(mode, payload, count, tweaks, ctypes.byref(inversions))
    require(result == int(expected), f'mode {mode} returned {result}, expected {expected}')
    return inversions.value


def controls(lib, table, records, opposite):
    cases = 0
    def both(payload, expected, tweaks=None):
        nonlocal cases
        for mode in (0, 1):
            checked(lib, mode, payload, tweaks, expected)
        cases += 1
    for bad in opposite:
        both(bad, False)
    for pos in range(len(records)):
        group = list(records)
        group[pos] = opposite[pos]
        both(b''.join(group), False)
    xg = enc(G[0])
    doubled = enc(point(table, 2)[0])
    both(xg+xg, True, enc(0))
    both(xg+doubled, True, enc(1))
    both(xg+doubled, False, enc(N-1))
    both(xg+xg, False, enc(N))
    both(enc(P)+xg, False)
    both(xg+enc(P), False)
    require(pow(7, (P-1)//2, P) == P-1, 'zero must be an invalid internal x')
    both(enc(0)+enc(0), False, enc(0))
    both(enc(0)+xg, False, enc(1))
    mixed = xg+xg + records[0] + xg+doubled
    tweaks = enc(0) + hashlib.sha256(TAG+TAG+records[0][:32]).digest() + enc(1)
    both(mixed, True, tweaks)
    require(checked(lib, 1, mixed, tweaks) == 1, 'mixed exceptional batch')
    return cases


def measure(lib, records, n):
    wire = b''.join(records[:n])
    require(checked(lib, 1, wire) == 1, 'ordinary panel inversion count')
    checked(lib, 0, wire)
    repetitions = max(1, 32//n)
    samples = [[], []]
    for trial in range(12):
        for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
            start = time.process_time_ns()
            for _ in range(repetitions):
                checked(lib, mode, wire)
            samples[mode].append(time.process_time_ns()-start)
    ratios = [batch/direct for direct, batch in zip(*samples)]
    return {'inputs': n, 'opening_payload_bytes': 32*n, 'sweeps_per_sample': repetitions,
            'direct_cpu_ns': samples[0], 'batch_cpu_ns': samples[1],
            'median_direct_ns_per_sweep': statistics.median(samples[0])/repetitions,
            'median_batch_ns_per_sweep': statistics.median(samples[1])/repetitions,
            'median_paired_batch_over_direct': statistics.median(ratios),
            'batch_faster_pairs': sum(r < 1 for r in ratios)}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'CPU affinity')
    table = base_table()
    records, opposite = fixtures(table, 64)
    flags = ['-std=c++11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder)/'check.cpp'
        shared = Path(folder)/'check.so'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(source), '-o', str(shared), '-lcrypto'], check=True)
        lib = bind(shared)
        checked_controls = controls(lib, table, records, opposite)
        panels = [measure(lib, records, n) for n in (1, 4, 16, 64)]
        version = lib.library_version().decode()
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'scope': 'Public opening-to-script x-coordinate check on synthetic BIP-86 keys. Both paths hash the opening, compute the fixed-base tweak point and check every input. The single explicit inversion counts only the ordinary-row batch after tweak multiplication. OpenSSL internal operations are outside that count. No private proof, funded transaction, consensus debit or worst-case CPU bound is measured.',
              'controls_passed_by_both': checked_controls, 'distinct_private_oracle_outputs': len(records),
              'corpus_sha256': hashlib.sha256(b''.join(records)).hexdigest(),
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'linked_openssl': version, 'compiler': subprocess.check_output(['g++','--version'], text=True).splitlines()[0],
              'compiler_flags': flags, 'python': platform.python_version(), 'machine': platform.machine(),
              'pinned_cpu': core, 'clock': 'process_time_ns, includes Python-to-native call', 'panels': panels}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    encoded = (json.dumps(report, indent=2, sort_keys=True)+'\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        temporary = Path(out.name)
        try:
            out.write(encoded)
        except BaseException:
            out.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, DATA)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': DATA.relative_to(ROOT).as_posix(),
                      'sha256': hashlib.sha256(encoded).hexdigest(), 'controls': checked_controls,
                      'median_batch_over_direct_by_input_count': {r['inputs']: r['median_paired_batch_over_direct'] for r in panels}}))


if __name__ == '__main__':
    main()
