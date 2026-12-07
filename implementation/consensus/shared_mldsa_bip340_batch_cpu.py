"""Measure two verification schedules for the SIT-BIP-0103 authorization relation.

Synthetic funded-outpoint identifiers and payment digests. No node, proof system,
consensus sighash implementation, or change to deployed Bitcoin rules is involved.
The native library receives exactly the same public rows in both schedules.
"""
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import platform
import ssl
import statistics
import subprocess
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'shared_mldsa_bip340_batch_cpu.json'
PANELS = (1, 16, 64, 256, 1024)
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

NATIVE = r'''
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/rand.h>
#include <openssl/sha.h>
#include <array>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>

using Byte = unsigned char;
using Num = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
using Group = std::unique_ptr<EC_GROUP, decltype(&EC_GROUP_free)>;
using Context = std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)>;
static void need(bool ok) { if (!ok) throw std::runtime_error("OpenSSL failure"); }
static Num num() { Num v(BN_new(), BN_free); need(bool(v)); return v; }
static Num read_num(const Byte* p, int n) {
    Num v(BN_bin2bn(p, n, nullptr), BN_free); need(bool(v)); return v;
}
struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1), EC_GROUP_free};
    Context ctx{BN_CTX_new(), BN_CTX_free};
    Num order = num(), field = num();
    std::array<Byte,32> tag{};
    Curve() {
        need(group && ctx);
        need(EC_GROUP_get_order(group.get(), order.get(), ctx.get()));
        need(EC_GROUP_get_curve_GFp(group.get(), field.get(), nullptr, nullptr, ctx.get()));
        const char label[] = "BIP0340/challenge";
        need(SHA256(reinterpret_cast<const Byte*>(label), sizeof(label)-1, tag.data()) != nullptr);
    }
    Point point() const {
        Point p(EC_POINT_new(group.get()), EC_POINT_free); need(bool(p)); return p;
    }
    bool lift(EC_POINT* out, const BIGNUM* x) {
        return BN_cmp(x, field.get()) < 0 &&
            EC_POINT_set_compressed_coordinates_GFp(group.get(), out, x, 0, ctx.get()) == 1;
    }
    Num challenge(const Byte* row) {
        std::array<Byte,160> data{};
        std::memcpy(data.data(), tag.data(), 32);
        std::memcpy(data.data()+32, tag.data(), 32);
        std::memcpy(data.data()+64, row+32, 32);  // R.x
        std::memcpy(data.data()+96, row, 32);     // P.x
        std::memcpy(data.data()+128, row+96, 32); // message
        std::array<Byte,32> digest{};
        need(SHA256(data.data(), data.size(), digest.data()) != nullptr);
        auto e = read_num(digest.data(), 32);
        need(BN_nnmod(e.get(), e.get(), order.get(), ctx.get()));
        return e;
    }
};
// All calls in this benchmark execute sequentially on the same pinned thread.
static Curve& curve() { static thread_local Curve c; return c; }
extern "C" const char* native_version() { return OpenSSL_version(OPENSSL_VERSION); }
extern "C" int fixture_point(const Byte* secret, Byte* compressed) {
    try {
        auto& c = curve(); auto d = read_num(secret, 32); auto p = c.point();
        if (BN_is_zero(d.get()) || BN_cmp(d.get(), c.order.get()) >= 0) return 0;
        need(EC_POINT_mul(c.group.get(), p.get(), d.get(), nullptr, nullptr, c.ctx.get()));
        return EC_POINT_point2oct(c.group.get(), p.get(), POINT_CONVERSION_COMPRESSED,
                                  compressed, 33, c.ctx.get()) == 33;
    } catch (...) { return -1; }
}
static bool individual(Curve& c, const Byte* rows, size_t count) {
    auto p = c.point(), result = c.point();
    auto x = num(), y = num(), zero = num(), minus_e = num();
    for (size_t i = 0; i < count; ++i) {
        const Byte* row = rows + i*128;
        auto px = read_num(row,32), r = read_num(row+32,32), s = read_num(row+64,32);
        if (!c.lift(p.get(),px.get()) || BN_cmp(r.get(),c.field.get()) >= 0 ||
            BN_cmp(s.get(),c.order.get()) >= 0) return false;
        auto e = c.challenge(row);
        need(BN_mod_sub(minus_e.get(),zero.get(),e.get(),c.order.get(),c.ctx.get()));
        need(EC_POINT_mul(c.group.get(),result.get(),s.get(),p.get(),minus_e.get(),c.ctx.get()));
        if (EC_POINT_is_at_infinity(c.group.get(),result.get())) return false;
        need(EC_POINT_get_affine_coordinates_GFp(c.group.get(),result.get(),x.get(),y.get(),c.ctx.get()));
        if (BN_is_odd(y.get()) || BN_cmp(x.get(),r.get()) != 0) return false;
    }
    return true;
}
static Num coefficient(size_t i) {
    if (i == 0) { auto a = num(); need(BN_one(a.get())); return a; }
    std::array<Byte,16> bytes{};
    for (;;) {
        need(RAND_bytes(bytes.data(),bytes.size()) == 1);
        auto a = read_num(bytes.data(),bytes.size());
        if (!BN_is_zero(a.get())) return a;
    }
}
static bool batch(Curve& c, const Byte* rows, size_t count) {
    std::vector<Point> points; std::vector<Num> scalars;
    std::vector<const EC_POINT*> pp; std::vector<const BIGNUM*> kk;
    points.reserve(2*count); scalars.reserve(2*count);
    pp.reserve(2*count); kk.reserve(2*count);
    auto g = num(), product = num(), zero = num();
    for (size_t i = 0; i < count; ++i) {
        const Byte* row = rows+i*128;
        auto px = read_num(row,32), rx = read_num(row+32,32), s = read_num(row+64,32);
        auto p = c.point(), r = c.point();
        if (BN_cmp(s.get(),c.order.get()) >= 0 || !c.lift(p.get(),px.get()) || !c.lift(r.get(),rx.get())) return false;
        auto a = coefficient(i), e = c.challenge(row), neg_ae = num(), neg_a = num();
        need(BN_mod_mul(product.get(),a.get(),s.get(),c.order.get(),c.ctx.get()));
        need(BN_mod_add(g.get(),g.get(),product.get(),c.order.get(),c.ctx.get()));
        need(BN_mod_mul(product.get(),a.get(),e.get(),c.order.get(),c.ctx.get()));
        need(BN_mod_sub(neg_ae.get(),zero.get(),product.get(),c.order.get(),c.ctx.get()));
        need(BN_mod_sub(neg_a.get(),zero.get(),a.get(),c.order.get(),c.ctx.get()));
        points.push_back(std::move(p)); points.push_back(std::move(r));
        scalars.push_back(std::move(neg_ae)); scalars.push_back(std::move(neg_a));
    }
    for (const auto& p : points) pp.push_back(p.get());
    for (const auto& k : scalars) kk.push_back(k.get());
    auto sum = c.point();
    need(EC_POINTs_mul(c.group.get(),sum.get(),g.get(),pp.size(),pp.data(),kk.data(),c.ctx.get()));
    return EC_POINT_is_at_infinity(c.group.get(),sum.get()) == 1;
}
extern "C" int schnorr_verify(int use_batch, const Byte* rows, size_t count) {
    try {
        if (!rows || count == 0 || count > 1024) return 0;
        auto& c = curve();
        return use_batch ? batch(c,rows,count) : individual(c,rows,count);
    } catch (...) { return -1; }
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def h(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    tag = h(label.encode('ascii'))
    return h(tag + tag + data)


def word(value):
    return value.to_bytes(32, 'big')


def load_native(work):
    source = work / 'schnorr.cpp'
    library = work / 'schnorr.so'
    source.write_text(NATIVE)
    cmd = ['g++', '-std=c++17', '-O2', '-fPIC', '-shared', str(source), '-lcrypto', '-o', str(library)]
    subprocess.run(cmd, check=True)
    lib = C.CDLL(str(library))
    lib.fixture_point.argtypes = [C.c_char_p, C.c_void_p]
    lib.fixture_point.restype = C.c_int
    lib.schnorr_verify.argtypes = [C.c_int, C.c_char_p, C.c_size_t]
    lib.schnorr_verify.restype = C.c_int
    lib.native_version.restype = C.c_char_p
    return lib


def even_scalar(lib, raw):
    out = C.create_string_buffer(33)
    require(lib.fixture_point(word(raw), out) == 1, 'fixture point')
    enc = out.raw
    require(enc[0] in (2, 3), 'point prefix')
    return (raw if enc[0] == 2 else N - raw), enc[1:]


def fixture_scalar(label, data):
    return 1 + int.from_bytes(tagged(label, data), 'big') % (N - 1)


def signed_panel(lib, count, shared_key):
    indices = [i.to_bytes(4, 'little') for i in range(count)]
    keys = [even_scalar(lib, fixture_scalar('Sitoshi/fixture-key', i)) for i in indices]
    ids = [tagged('Sitoshi/fixture-txid', i) + bytes(4) for i in indices]
    require(len({p for _, p in keys}) == count, 'distinct deposit keys')
    output = (10000 * count).to_bytes(8, 'little') + b'\x22\x51\x20' + h(b'fixture destination')
    records = b''.join(prev + pk for prev, (_, pk) in zip(ids, keys))
    payment = tagged('Sitoshi/0103-bench-payment', len(keys).to_bytes(4, 'little') + h(shared_key) + records + output)
    rows = bytearray()
    for i, (d, pk) in zip(indices, keys):
        msg = tagged('Sitoshi/0103-bench-input', payment + i)
        k, rx = even_scalar(lib, fixture_scalar('Sitoshi/fixture-nonce', word(d) + msg))
        e = int.from_bytes(tagged('BIP0340/challenge', rx + pk + msg), 'big') % N
        rows.extend(pk + rx + word((k + e*d) % N) + msg)
    return payment, bytes(rows)


def check_rows(lib, rows, count, expected):
    for mode in (0, 1):
        require(lib.schnorr_verify(mode, rows, count) == int(expected), f'Schnorr control {count}/{mode}/{expected}')


def run_panel(lib, verifier, signer, shared_key, count):
    payment, rows = signed_panel(lib, count, shared_key)
    sig = signer.sign(payment)
    require(len(sig) == 2420 and len(shared_key) == 1312, 'ML-DSA-44 profile')
    require(len(rows) == 128 * count, 'Schnorr row size')
    check_rows(lib, rows, count, True)
    changed = bytearray(rows)
    changed[-1] ^= 1
    check_rows(lib, bytes(changed), count, False)
    check_rows(lib, rows[:64] + word(N) + rows[96:], count, False)
    require(verifier.verify(payment, sig, shared_key), 'shared authorization')
    require(not verifier.verify(h(payment), sig, shared_key), 'changed shared payment accepted')
    changed_sig = bytearray(sig)
    changed_sig[0] ^= 1
    require(not verifier.verify(payment, bytes(changed_sig), shared_key), 'changed shared signature accepted')

    def measure(mode):
        start = time.thread_time_ns()
        secp_ok = lib.schnorr_verify(mode, rows, count)
        pq_ok = verifier.verify(payment, sig, shared_key)
        elapsed = time.thread_time_ns() - start
        require(secp_ok == 1 and pq_ok and elapsed > 0, 'timed verification failed')
        return elapsed

    samples = []
    for j in range(8):
        # ABBA first-position schedule balances both order and linear timing drift.
        order = (0, 1) if j % 4 in (0, 3) else (1, 0)
        times = {mode: measure(mode) for mode in order}
        samples.append({'first': ['individual', 'batch'][order[0]], 'individual_ns': times[0], 'batch_ns': times[1]})
    ratios = [p['batch_ns'] / p['individual_ns'] for p in samples]
    return {'deposits': count, 'schnorr_signature_B': 64*count, 'shared_signature_B': len(sig),
            'fixture_sha256': h(rows).hex(), 'payment_digest': payment.hex(),
            'paired_samples': samples, 'median_batch_over_individual': statistics.median(ratios),
            'median_cpu_ms': {k: statistics.median(p[k+'_ns'] for p in samples)/1e6 for k in ('individual', 'batch')},
            'batch_faster_pairs': sum(r < 1 for r in ratios)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity')
    with tempfile.TemporaryDirectory() as tmp:
        lib = load_native(Path(tmp))
        with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
            pk = signer.generate_keypair()
            panels = [run_panel(lib, verifier, signer, pk, n) for n in PANELS]
        native_version = lib.native_version().decode()
    winners = [p['deposits'] for p in panels if p['batch_faster_pairs'] >= 7]
    report = {'schema': 1, 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa',
              'machine': platform.machine(), 'cpu': cpu, 'clock': 'thread_time_ns',
              'cpu_model': next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.processor()),
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'native_openssl': native_version, 'python_openssl': ssl.OPENSSL_VERSION,
              'liboqs': oqs.oqs_version(), 'implementation_sha256': h(Path(__file__).read_bytes()).hex(),
              'batch_coefficients': 'first 1, then independent fresh uniform nonzero 128-bit integers; RNG included in CPU',
              'panels': panels, 'first_tested_size_batch_faster_in_at_least_7_of_8': min(winners, default=None),
              'scope': 'Warm valid-payment authorization kernels. Synthetic prehashed payments. Excludes signing, sighash construction, script execution and block connection. Randomized batch checking is experimental.'}
    require([p['deposits'] for p in panels] == list(PANELS), 'panel coverage')
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False) as f:
        tmp_path = Path(f.name)
        json.dump(report, f, indent=2, allow_nan=False)
        f.write('\n')
    try:
        require(json.loads(tmp_path.read_text()) == report, 'dataset round trip')
        os.replace(tmp_path, DEST)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'verified', 'dataset': str(DEST.relative_to(ROOT)),
                      'sha256': h(DEST.read_bytes()).hex(), 'panels': [
                          {k: p[k] for k in ('deposits', 'median_cpu_ms', 'median_batch_over_individual', 'batch_faster_pairs')} for p in panels]}))


if __name__ == '__main__':
    main()
