"""Measure SIT-BIP-0103-style deposit checks and alternative PQ authorizations.

Run from the repository root with the pod's liboqs Python environment.
Only ephemeral synthetic signing keys are used. The native loop times verification
of precomputed 32-byte intents, including public-key parsing. It excludes keygen,
signing, transaction hashing, script dispatch, and block connection.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile


SIZES = [1, 16, 32, 64, 96, 128, 256, 512, 1024]
PATHS = ['schnorr', 'per_falcon', 'schnorr_per_falcon', 'schnorr_shared_falcon',
         'schnorr_shared_ml', 'schnorr_shared_sq']
ROUNDS = 10
DEST = Path('benchmarks/pq_shared_sweep_with_deposit_checks.json')

NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#ifdef USE_SECP
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
#endif
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iostream>
#include <memory>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Hash = std::array<Byte,32>;
using Sig = std::array<Byte,64>;
using Bytes = std::vector<Byte>;
void check(bool v, const char* why) { if (!v) throw std::runtime_error(why); }
using Big = std::unique_ptr<BIGNUM, decltype(&BN_clear_free)>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
Big big() { Big b(BN_new(), BN_clear_free); check(bool(b), "BN allocation"); return b; }

struct Curve {
    std::unique_ptr<EC_GROUP, decltype(&EC_GROUP_free)> group{EC_GROUP_new_by_curve_name(NID_secp256k1), EC_GROUP_free};
    std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)> ctx{BN_CTX_new(), BN_CTX_free};
    Big order = big();
    Hash challenge_tag{};
#ifdef USE_SECP
    std::unique_ptr<secp256k1_context, decltype(&secp256k1_context_destroy)> secp{secp256k1_context_create(SECP256K1_CONTEXT_VERIFY), secp256k1_context_destroy};
#endif
    Curve() {
        check(group && ctx && EC_GROUP_get_order(group.get(), order.get(), ctx.get()), "secp256k1 parameters");
#ifdef USE_SECP
        check(bool(secp), "libsecp256k1 context");
#endif
        const std::string tag = "BIP0340/challenge";
        SHA256(reinterpret_cast<const Byte*>(tag.data()), tag.size(), challenge_tag.data());
    }
    Point point() const {
        Point p(EC_POINT_new(group.get()), EC_POINT_free); check(bool(p), "point allocation"); return p;
    }
    Big scalar() const {
        auto k = big();
        do { check(BN_rand_range(k.get(), order.get()) == 1, "fixture RNG"); } while (BN_is_zero(k.get()));
        return k;
    }
    Hash even_x(BIGNUM* k) const {
        auto p = point(); std::array<Byte,33> enc{};
        check(EC_POINT_mul(group.get(), p.get(), k, nullptr, nullptr, ctx.get()) == 1, "fixture multiply");
        check(EC_POINT_point2oct(group.get(), p.get(), POINT_CONVERSION_COMPRESSED, enc.data(), enc.size(), ctx.get()) == enc.size(), "fixture point encoding");
        if (enc[0] == 3) check(BN_sub(k, order.get(), k) == 1, "even-Y normalization");
        Hash x{}; std::copy(enc.begin()+1, enc.end(), x.begin()); return x;
    }
    Big challenge(const Byte* r, const Hash& pk, const Hash& msg) const {
        SHA256_CTX h; Hash out{};
        SHA256_Init(&h); SHA256_Update(&h, challenge_tag.data(), 32); SHA256_Update(&h, challenge_tag.data(), 32);
        SHA256_Update(&h, r, 32); SHA256_Update(&h, pk.data(), 32); SHA256_Update(&h, msg.data(), 32); SHA256_Final(out.data(), &h);
        auto e = big(); check(BN_bin2bn(out.data(), 32, e.get()) != nullptr, "challenge integer"); return e;
    }
    Sig sign_fixture(const BIGNUM* d, const Hash& pk, const Hash& msg) const {
        // Fresh random nonce for disposable benchmark keys. Signing is outside timing.
        auto k = scalar(); Hash r = even_x(k.get()); auto e = challenge(r.data(), pk, msg); auto s = big();
        check(BN_mod_mul(s.get(), e.get(), d, order.get(), ctx.get()) && BN_mod_add(s.get(), s.get(), k.get(), order.get(), ctx.get()), "fixture signature");
        Sig sig{}; std::copy(r.begin(), r.end(), sig.begin()); check(BN_bn2binpad(s.get(), sig.data()+32, 32) == 32, "signature scalar"); return sig;
    }
    bool verify(const Hash& pk, const Hash& msg, const Sig& sig) const {
#ifdef USE_SECP
        secp256k1_xonly_pubkey parsed;
        return secp256k1_xonly_pubkey_parse(secp.get(), &parsed, pk.data()) && secp256k1_schnorrsig_verify(secp.get(), sig.data(), msg.data(), 32, &parsed);
#else
        std::array<Byte,33> enc{}; enc[0] = 2; std::copy(pk.begin(), pk.end(), enc.begin()+1);
        auto p = point(); auto r = point(); auto s = big(); auto e = challenge(sig.data(), pk, msg);
        check(BN_bin2bn(sig.data()+32, 32, s.get()) != nullptr, "verify scalar");
        if (BN_cmp(s.get(), order.get()) >= 0 || !EC_POINT_oct2point(group.get(), p.get(), enc.data(), enc.size(), ctx.get())) return false;
        check(BN_mod_sub(e.get(), order.get(), e.get(), order.get(), ctx.get()) == 1, "negate challenge");
        check(EC_POINT_mul(group.get(), r.get(), s.get(), p.get(), e.get(), ctx.get()) == 1, "verify multiply");
        const auto len = EC_POINT_point2oct(group.get(), r.get(), POINT_CONVERSION_COMPRESSED, enc.data(), enc.size(), ctx.get());
        return len == 33 && enc[0] == 2 && std::equal(enc.begin()+1, enc.end(), sig.begin());
#endif
    }
};

template<size_t N> std::array<Byte,N> hex(const std::string& s) {
    check(s.size() == 2*N, "vector length"); std::array<Byte,N> out{};
    for (size_t i=0; i<N; ++i) out[i] = static_cast<Byte>(std::stoul(s.substr(i*2, 2), nullptr, 16));
    return out;
}
struct Key { Bytes pk, sk; };
struct Scheme {
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg;
    explicit Scheme(const char* name): alg(OQS_SIG_new(name), OQS_SIG_free) { check(bool(alg), name); }
    Key key() const {
        Key k{Bytes(alg->length_public_key), Bytes(alg->length_secret_key)};
        check(OQS_SIG_keypair(alg.get(), k.pk.data(), k.sk.data()) == OQS_SUCCESS, "OQS keypair"); return k;
    }
    Bytes sign(const Key& k, const Hash& msg) const {
        Bytes sig(alg->length_signature); size_t len = sig.size();
        check(OQS_SIG_sign(alg.get(), sig.data(), &len, msg.data(), msg.size(), k.sk.data()) == OQS_SUCCESS && len > 0 && len <= sig.size(), "OQS sign"); sig.resize(len); return sig;
    }
    bool verify(const Key& k, const Hash& msg, const Bytes& sig) const {
        return OQS_SIG_verify(alg.get(), msg.data(), msg.size(), sig.data(), sig.size(), k.pk.data()) == OQS_SUCCESS;
    }
};
struct Deposit { Big secret; Hash pk; Key falcon; Hash msg{}; Sig schnorr{}; Bytes pq; };
void put32(SHA256_CTX& h, unsigned x) {
    const Byte b[4] = {Byte(x>>24), Byte(x>>16), Byte(x>>8), Byte(x)}; SHA256_Update(&h, b, 4);
}
Hash intent(const std::vector<Deposit>& rows, int n, const std::array<Key,3>& shared) {
    SHA256_CTX h; SHA256_Init(&h); const std::string tag = "Sitoshi/bench/sweep-intent/v1";
    SHA256_Update(&h, tag.data(), tag.size()); put32(h,n);
    for (const auto& k : shared) { put32(h,k.pk.size()); SHA256_Update(&h,k.pk.data(),k.pk.size()); }
    for (int i=0; i<n; ++i) { put32(h,i); SHA256_Update(&h,rows[i].pk.data(),32); SHA256_Update(&h,rows[i].falcon.pk.data(),rows[i].falcon.pk.size()); }
    Hash out{}; SHA256_Final(out.data(),&h); return out;
}
Hash deposit_message(const Hash& root, int i) {
    SHA256_CTX h; SHA256_Init(&h); const std::string tag = "Sitoshi/bench/deposit/v1";
    SHA256_Update(&h,tag.data(),tag.size()); SHA256_Update(&h,root.data(),32); put32(h,i);
    Hash out{}; SHA256_Final(out.data(),&h); return out;
}
uint64_t cpu_ns() {
    timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000ULL + t.tv_nsec;
}
int run() {
    Curve curve;
    const auto vector_pk = hex<32>("F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9");
    const auto vector_sig = hex<64>("E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0");
    Hash vector_msg{}; check(curve.verify(vector_pk,vector_msg,vector_sig), "BIP340 published vector 0");
    vector_msg[0] ^= 1; check(!curve.verify(vector_pk,vector_msg,vector_sig), "BIP340 vector mutation");
    Scheme fa("Falcon-padded-512"), ml("ML-DSA-44"), sq("SQIsign-p324-3");
    const std::array<const Scheme*,3> schemes{&fa,&ml,&sq}; std::array<Key,3> shared{fa.key(),ml.key(),sq.key()};
    std::vector<Deposit> rows; std::set<Hash> seen_pk; std::set<Bytes> seen_fa{shared[0].pk};
    for (int i=0; i<1024; ++i) {
        auto d = curve.scalar(); Hash pk = curve.even_x(d.get()); Key k = fa.key();
        check(seen_pk.insert(pk).second && seen_fa.insert(k.pk).second, "duplicate fixture key");
        rows.push_back({std::move(d),pk,std::move(k),{},{},{}});
    }
    std::mt19937 rng(2177);
    for (int n : {1,16,32,64,96,128,256,512,1024}) {
        Hash root = intent(rows,n,shared); std::array<Bytes,3> auth;
        for (int a=0; a<3; ++a) auth[a] = schemes[a]->sign(shared[a],root);
        for (int i=0; i<n; ++i) {
            auto& r = rows[i]; r.msg = deposit_message(root,i); r.schnorr = curve.sign_fixture(r.secret.get(),r.pk,r.msg); r.pq = fa.sign(r.falcon,r.msg);
        }
        auto verify = [&](int path) {
            for (int i=0; i<n; ++i) {
                const auto& r = rows[i];
                if (path != 1 && !curve.verify(r.pk,r.msg,r.schnorr)) return false;
                if ((path == 1 || path == 2) && !fa.verify(r.falcon,r.msg,r.pq)) return false;
            }
            return path < 3 || schemes[path-3]->verify(shared[path-3],root,auth[path-3]);
        };
        for (int p=0; p<6; ++p) check(verify(p), "valid sweep warmup");
        // Exercise each path end to end. A check skipped by a path must have no effect on it.
        rows[n-1].schnorr[0] ^= 1;
        for (int p=0; p<6; ++p) check(verify(p) == (p==1), "deposit Schnorr routing");
        rows[n-1].schnorr[0] ^= 1; rows[n-1].pq[0] ^= 1;
        for (int p=0; p<6; ++p) check(verify(p) == (p!=1 && p!=2), "deposit Falcon routing");
        rows[n-1].pq[0] ^= 1; root[0] ^= 1;
        for (int p=0; p<6; ++p) check(verify(p) == (p<3), "shared intent routing");
        root[0] ^= 1;
        std::array<int,6> order{0,1,2,3,4,5};
        for (int round=0; round<10; ++round) {
            if (round%2 == 0) std::shuffle(order.begin(),order.end(),rng); else std::reverse(order.begin(),order.end());
            for (int p : order) {
                const auto start = cpu_ns(); const bool ok = verify(p); const auto end = cpu_ns();
                check(ok && end>start, "timed verification");
                std::cout << n << ' ' << round << ' ' << p << ' ' << end-start << '\n';
            }
        }
    }
    return 0;
}
int main() { try { return run(); } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; } }
'''


def pkg_flags(name):
    import shlex
    if not shutil.which('pkg-config'):
        return []
    result = subprocess.run(['pkg-config', '--cflags', '--libs', name], capture_output=True, text=True)
    return shlex.split(result.stdout) if result.returncode == 0 else []


def native_run(tmp):
    import oqs
    # Use the very same shared library loaded by the pod's existing Python binding.
    maps = [line.split(maxsplit=5) for line in Path('/proc/self/maps').read_text().splitlines()]
    libs = {Path(m[5]) for m in maps if len(m) == 6 and Path(m[5]).name.startswith('liboqs.so')}
    if len(libs) != 1:
        raise RuntimeError(f'Expected one loaded liboqs, found {libs}')
    lib = libs.pop()
    src, exe = tmp / 'panel.cpp', tmp / 'panel'
    src.write_text(NATIVE, encoding='utf-8')
    includes = [f'-I{lib.parent.parent / "include"}', '-I/usr/local/include',
                '-I/workspace/sitoshi/liboqs/build/include']
    includes.extend(x for x in pkg_flags('liboqs') if x.startswith('-I'))
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ is required')
    base = [compiler, '-O2', '-std=c++17', '-Wno-deprecated-declarations', *includes,
            str(src), str(lib), f'-Wl,-rpath,{lib.parent}', '-lcrypto', '-o', str(exe)]
    secp_flags = pkg_flags('libsecp256k1') or ['-lsecp256k1']
    attempt = subprocess.run(base + ['-DUSE_SECP', *secp_flags], capture_output=True, text=True)
    backend = 'libsecp256k1'
    if attempt.returncode:
        backend = 'OpenSSL EC_POINT_mul BIP340 reference'
        subprocess.run(base, check=True)
    samples = subprocess.run([str(exe)], capture_output=True, text=True)
    if samples.returncode:
        raise RuntimeError(f'Native panel failed ({samples.returncode}): {samples.stderr[-2000:]}')
    return samples.stdout, {'schnorr_backend': backend, 'secp_build_diagnostic': attempt.stderr[-1500:] if attempt.returncode else None,
                            'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                            'liboqs': str(lib), 'liboqs_sha256': hashlib.sha256(lib.read_bytes()).hexdigest(),
                            'liboqs_version': str(oqs.oqs_version()) if callable(getattr(oqs, 'oqs_version', None)) else None}


def summarize(stdout):
    samples = {n: [[] for _ in range(ROUNDS)] for n in SIZES}
    for line in stdout.splitlines():
        n, r, p, ns = map(int, line.split())
        if n not in samples or not 0 <= r < ROUNDS or not 0 <= p < len(PATHS) or ns <= 0:
            raise ValueError(f'Invalid native sample {line}')
        samples[n][r].append((PATHS[p], ns))
    comparisons = ['per_falcon', 'schnorr_per_falcon', 'schnorr_shared_falcon', 'schnorr_shared_ml']
    first = dict.fromkeys(comparisons)
    rows = []
    for n, rounds in samples.items():
        for r, sequence in enumerate(rounds):
            if sorted(p for p, _ in sequence) != sorted(PATHS):
                raise ValueError(f'Incomplete or duplicate sample at n={n}, round={r}')
            if r % 2 and [p for p, _ in sequence] != [p for p, _ in reversed(rounds[r-1])]:
                raise ValueError('Timing orders are not counterbalanced')
        by_round = [dict(seq) for seq in rounds]
        stats = {}
        for base in comparisons:
            delta = [entry[base] - entry['schnorr_shared_sq'] for entry in by_round]
            wins = sum(d > 0 for d in delta)
            stats[base] = {'sq_faster_pairs': wins, 'median_paired_ns_saved_by_sq': statistics.median(delta),
                           'median_paired_sq_over_baseline': statistics.median(entry['schnorr_shared_sq'] / entry[base] for entry in by_round)}
            if wins >= 9 and first[base] is None:
                first[base] = n
        rows.append({'deposits': n, 'ordered_rounds_path_and_cpu_ns': rounds,
                     'median_cpu_ns': {p: statistics.median(entry[p] for entry in by_round) for p in PATHS},
                     'shared_sq_comparisons': stats})
    return rows, first


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as work:
        stdout, environment = native_run(Path(work))
    rows, first = summarize(stdout)
    dataset = {'status': 'PASS', 'benchmark': 'SIT-BIP-0103 shared sweep verification',
               'scope': 'One pinned host thread, synthetic ordered sweep and deposit digests, all public keys parsed inside verification. Block validation, fee policy and Bitcoin sighash construction are outside the timed region.',
               'clock': 'CLOCK_THREAD_CPUTIME_ID', 'cpu_id': cpu, 'machine': platform.machine(),
               'cpu_model': next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), None),
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), **environment,
               'controls': ['BIP340 vector 0 and changed message', 'last deposit Schnorr signature', 'last deposit Falcon signature', 'changed shared intent'],
               'first_tested_size_sq_faster_in_9_of_10': first, 'rows': rows}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        pending = Path(f.name)
        try:
            json.dump(dataset, f, indent=2, allow_nan=False); f.write('\n'); f.flush(); os.fsync(f.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        payload = pending.read_bytes()
        if json.loads(payload)['first_tested_size_sq_faster_in_9_of_10'] != first:
            raise ValueError('Dataset readback failed')
        os.replace(pending, DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'backend': environment['schnorr_backend'], 'first_tested_size': first,
                      'observed_cpu_samples': sum(len(seq) for row in rows for seq in row['ordered_rounds_path_and_cpu_ns'])}))


if __name__ == '__main__':
    main()
