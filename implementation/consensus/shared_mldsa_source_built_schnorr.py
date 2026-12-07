"""Measure two native BIP340 verification paths with one shared ML-DSA-44 check.

Run from the repository root with the RunPod oqs Python interpreter. Set
SITOSHI_SECP256K1_SRC to an unpacked upstream source tree for an offline run.
The default dataset is written atomically after all controls and panels pass.
"""
import argparse
import ctypes as ct
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import shutil
import ssl
import statistics
import subprocess
import tarfile
import tempfile
import time
import urllib.request

import oqs


WIDTHS = (1, 2, 4, 8, 16, 64, 256, 1024)
SOURCE_URL = 'https://codeload.github.com/bitcoin-core/secp256k1/tar.gz/refs/tags/v0.6.0'
DEFAULT_OUTPUT = Path('benchmarks/sit_bip_0103_native_schnorr_cpu.json')

# A row is exactly x-only key[32] || message[32] || BIP340 signature[64].
# Both timed entry points take the same contiguous buffer in one FFI call.
NATIVE = r'''
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <vector>
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>

using Byte = unsigned char;
using BN = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
static void need(bool ok) {
    if (!ok) { std::fputs("Native benchmark operation failed\n", stderr); std::abort(); }
}
static BN number() { BN v(BN_new(), BN_free); need(bool(v)); return v; }
struct Context {
    secp256k1_context* secp = secp256k1_context_create(SECP256K1_CONTEXT_SIGN | SECP256K1_CONTEXT_VERIFY);
    EC_GROUP* group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    BN_CTX* tmp = BN_CTX_new();
    BN order = number(), prime = number();
    std::array<Byte, 32> tag{};
    Context() {
        need(secp && group && tmp);
        need(EC_GROUP_get_order(group, order.get(), tmp));
        need(EC_GROUP_get_curve(group, prime.get(), nullptr, nullptr, tmp));
        const char* label = "BIP0340/challenge";
        need(SHA256(reinterpret_cast<const Byte*>(label), std::strlen(label), tag.data()));
    }
    ~Context() { BN_CTX_free(tmp); EC_GROUP_free(group); secp256k1_context_destroy(secp); }
};
static Context& ctx() { static Context v; return v; }
static Point point() { Point v(EC_POINT_new(ctx().group), EC_POINT_free); need(bool(v)); return v; }
static void read32(BIGNUM* dst, const Byte* src) { need(BN_bin2bn(src, 32, dst) == dst); }
static bool lift(EC_POINT* out, const Byte* wire, BIGNUM* x) {
    auto& c = ctx();
    read32(x, wire);
    return BN_cmp(x, c.prime.get()) < 0 && EC_POINT_set_compressed_coordinates(c.group, out, x, 0, c.tmp) == 1;
}
extern "C" const char* crypto_version() { return OpenSSL_version(OPENSSL_VERSION); }
extern "C" int make_key(const Byte* secret, Byte* pub) {
    secp256k1_keypair kp;
    secp256k1_xonly_pubkey x;
    auto* s = ctx().secp;
    return secp256k1_keypair_create(s, &kp, secret) && secp256k1_keypair_xonly_pub(s, &x, nullptr, &kp) && secp256k1_xonly_pubkey_serialize(s, pub, &x);
}
extern "C" int sign_fixture(const Byte* secret, const Byte* message, Byte* sig) {
    secp256k1_keypair kp;
    auto* s = ctx().secp;
    return secp256k1_keypair_create(s, &kp, secret) && secp256k1_schnorrsig_sign32(s, sig, message, &kp, nullptr);
}
extern "C" int individual(const Byte* rows, size_t n) {
    if (!n) return 0;
    for (size_t i = 0; i < n; ++i) {
        const Byte* row = rows + 128*i;
        secp256k1_xonly_pubkey key;
        if (!secp256k1_xonly_pubkey_parse(ctx().secp, &key, row) || !secp256k1_schnorrsig_verify(ctx().secp, row+64, row+32, 32, &key)) return 0;
    }
    return 1;
}
extern "C" int batch(const Byte* rows, size_t n) {
    if (!n) return 0;
    auto& c = ctx();
    BN total = number(), s = number(), x = number(), e = number(), term = number();
    std::vector<Point> owned_points;
    std::vector<BN> owned_scalars;
    std::vector<const EC_POINT*> points;
    std::vector<const BIGNUM*> scalars;
    owned_points.reserve(2*n); owned_scalars.reserve(2*n);
    points.reserve(2*n); scalars.reserve(2*n);
    std::array<Byte, 160> challenge{};
    std::memcpy(challenge.data(), c.tag.data(), 32);
    std::memcpy(challenge.data()+32, c.tag.data(), 32);
    for (size_t i = 0; i < n; ++i) {
        const Byte* row = rows + 128*i;
        Point r = point(), p = point();
        if (!lift(r.get(), row+64, x.get()) || !lift(p.get(), row, x.get())) return 0;
        read32(s.get(), row+96);
        if (BN_cmp(s.get(), c.order.get()) >= 0) return 0;
        std::memcpy(challenge.data()+64, row+64, 32);
        std::memcpy(challenge.data()+96, row, 64);
        Byte digest[32];
        need(SHA256(challenge.data(), challenge.size(), digest));
        read32(e.get(), digest);
        BN a = number(), ae = number();
        if (i == 0) need(BN_one(a.get()));
        else do { need(BN_rand_range(a.get(), c.order.get())); } while (BN_is_zero(a.get()));
        need(BN_mod_mul(term.get(), a.get(), s.get(), c.order.get(), c.tmp));
        need(BN_mod_add(total.get(), total.get(), term.get(), c.order.get(), c.tmp));
        need(BN_mod_mul(ae.get(), a.get(), e.get(), c.order.get(), c.tmp));
        points.push_back(r.get()); points.push_back(p.get());
        scalars.push_back(a.get()); scalars.push_back(ae.get());
        owned_points.push_back(std::move(r)); owned_points.push_back(std::move(p));
        owned_scalars.push_back(std::move(a)); owned_scalars.push_back(std::move(ae));
    }
    // -sum(a*s)*G + sum(a*R + a*e*P) must be the identity.
    need(BN_mod_sub(total.get(), c.order.get(), total.get(), c.order.get(), c.tmp));
    Point result = point();
    need(EC_POINTs_mul(c.group, result.get(), total.get(), points.size(), points.data(), scalars.data(), c.tmp));
    return EC_POINT_is_at_infinity(c.group, result.get());
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def source_tree(tmp):
    explicit = os.environ.get('SITOSHI_SECP256K1_SRC')
    candidates = [Path(explicit)] if explicit else [
        Path('/workspace/sitoshi/tools/secp256k1'), Path('/workspace/sitoshi/tools/bitcoin/src/secp256k1'),
        Path('/workspace/sitoshi/bitcoin/src/secp256k1'), Path('/workspace/bitcoin/src/secp256k1'),
        Path('/usr/src/secp256k1')]
    for root in candidates:
        if (root / 'src/precomputed_ecmult_gen.c').is_file() and (root / 'include/secp256k1_schnorrsig.h').is_file():
            return root.resolve(), {'source': str(root.resolve())}
    require(not explicit, 'SITOSHI_SECP256K1_SRC must name a complete upstream source tree')
    with urllib.request.urlopen(SOURCE_URL, timeout=25) as reply:
        archive = reply.read(16 * 1024 * 1024 + 1)
    require(len(archive) <= 16 * 1024 * 1024, 'Unexpected source archive size')
    with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
        tar.extractall(tmp, filter='data')
    return tmp / 'secp256k1-0.6.0', {'source': SOURCE_URL, 'archive_sha256': digest(archive).hex()}


def build(tmp):
    root, provenance = source_tree(tmp)
    units = ['secp256k1.c', 'precomputed_ecmult.c', 'precomputed_ecmult_gen.c']
    source_hash = hashlib.sha256()
    for folder in ('src', 'include'):
        for path in sorted((root / folder).rglob('*')):
            if path.is_file() and path.suffix in ('.c', '.h'):
                source_hash.update(path.relative_to(root).as_posix().encode() + b'\x00' + digest(path.read_bytes()))
    cc, cxx = shutil.which('cc') or shutil.which('gcc'), shutil.which('c++') or shutil.which('g++')
    require(cc and cxx, 'A C compiler and a C++17 compiler are required')
    flags = ['-O2', '-fPIC', '-DENABLE_MODULE_EXTRAKEYS=1', '-DENABLE_MODULE_SCHNORRSIG=1', '-I' + str(root / 'include'), '-I' + str(root / 'src')]
    objects = []
    for unit in units:
        obj = str(tmp / (unit + '.o'))
        subprocess.run([cc, '-std=c99', *flags, '-c', str(root / 'src' / unit), '-o', obj], check=True)
        objects.append(obj)
    wrapper = tmp / 'comparison.cpp'
    wrapper.write_text(NATIVE, encoding='utf-8')
    binary = tmp / 'comparison.so'
    # Bind the vendored secp symbols locally even if Python has loaded another copy.
    link_flags = ['-std=c++17', '-O2', '-fPIC', '-shared', '-Wno-deprecated-declarations', '-Wl,-Bsymbolic-functions']
    subprocess.run([cxx, *link_flags, '-I' + str(root / 'include'), str(wrapper), *objects, '-lcrypto', '-o', str(binary)], check=True)
    lib = ct.CDLL(str(binary))
    for name in ('batch', 'individual'):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = [ct.c_char_p, ct.c_size_t], ct.c_int
    for name, count in [('make_key', 1), ('sign_fixture', 2)]:
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = [ct.c_char_p] * count + [ct.POINTER(ct.c_char)], ct.c_int
    lib.crypto_version.argtypes, lib.crypto_version.restype = [], ct.c_char_p
    provenance.update(tree_sha256=source_hash.hexdigest(), wrapper_sha256=digest(NATIVE.encode()).hex(),
                      binary_sha256=digest(binary.read_bytes()).hex(), c_flags=flags, link_flags=link_flags,
                      compilers=[subprocess.check_output([exe, '--version'], text=True).splitlines()[0] for exe in (cc, cxx)],
                      openssl=lib.crypto_version().decode())
    return lib, provenance


def public_key(lib, secret):
    out = ct.create_string_buffer(32)
    require(lib.make_key(secret, out) == 1, 'Fixture public-key derivation failed')
    return out.raw


def signature(lib, secret, message):
    out = ct.create_string_buffer(64)
    require(lib.sign_fixture(secret, message, out) == 1, 'Fixture signing failed')
    return out.raw


def controls(lib):
    # BIP340 vector 0 public key and independently published signature, msg = 0.
    pub = bytes.fromhex('F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9')
    sig = bytes.fromhex('E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215' '25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0')
    require(public_key(lib, (3).to_bytes(32, 'big')) == pub, 'BIP340 public key mismatch')
    row = pub + bytes(32) + sig
    for fn in (lib.individual, lib.batch):
        require(fn(row, 1) == 1, 'BIP340 vector 0 failed')
        require(fn(row[:96] + b'\xff'*32, 1) == 0, 'Out-of-range signature scalar accepted')
        require(fn(b'\xff'*32 + row[32:], 1) == 0, 'Out-of-range public x accepted')
        require(fn(row[:64] + b'\xff'*32 + row[96:], 1) == 0, 'Out-of-range nonce x accepted')


def panel(lib, signer, verifier, pq_key, keys, n):
    selected = keys[:n]
    # Public, synthetic sweep fixture. Bind the ordered deposit identifiers, keys,
    # width, shared public key and output commitment into one payment digest.
    deposits = b''.join(outpoint + key for _, outpoint, key in selected)
    payment = digest(b'Sitoshi/0103/bench/payment/v1' + n.to_bytes(4, 'little') + pq_key + deposits + digest(b'fixture payout'))
    pq_sig = signer.sign(payment)
    require(len(pq_key) == 1312 and len(pq_sig) == 2420, 'Unexpected ML-DSA-44 encoding')
    rows = bytearray()
    for i, (secret, _, pub) in enumerate(selected):
        message = digest(b'Sitoshi/0103/bench/deposit/v1' + payment + i.to_bytes(4, 'little'))
        rows.extend(pub + message + signature(lib, secret, message))
    wire = bytes(rows)
    require(len(wire) == 128*n, 'Invalid native row fixture')
    # Mutate the message of the last deposit while retaining its original signature.
    rows[-96] ^= 1
    changed = bytes(rows)
    for fn in (lib.individual, lib.batch):
        require(fn(wire, n) == 1 and fn(changed, n) == 0, 'Deposit authorization control failed')
    require(verifier.verify(payment, pq_sig, pq_key), 'Shared authorization control failed')
    require(not verifier.verify(digest(payment), pq_sig, pq_key), 'Shared authorization accepted changed payment')

    samples = []
    for repeat in range(8):
        order = ('individual', 'batch') if repeat % 2 == 0 else ('batch', 'individual')
        times = {}
        for name in order:
            fn = getattr(lib, name)
            start = time.thread_time_ns()
            ok_schnorr = fn(wire, n)
            ok_pq = verifier.verify(payment, pq_sig, pq_key)
            times[name] = time.thread_time_ns() - start
            require(ok_schnorr == 1 and ok_pq and times[name] > 0, 'Timed verification failed')
        samples.append({'first': order[0], **times})
    savings = [row['individual'] - row['batch'] for row in samples]
    return {'deposits': n, 'signed_fixture_sha256': digest(wire + payment + pq_key + pq_sig).hex(),
            'thread_cpu_ns': samples, 'median_ns': {k: statistics.median(row[k] for row in samples) for k in ('individual', 'batch')},
            'median_paired_batch_saving_ns': statistics.median(savings), 'batch_faster_pairs': sum(v > 0 for v in savings)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-0103-') as stage:
        lib, provenance = build(Path(stage))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'Failed to pin benchmark thread')
        controls(lib)
        keys = []
        for i in range(max(WIDTHS)):
            index = i.to_bytes(4, 'little')
            secret = digest(b'Sitoshi/public benchmark secret/v1' + index)
            keys.append((secret, digest(b'fixture funding tx' + index) + bytes(4), public_key(lib, secret)))
        with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
            pq_key = signer.generate_keypair()
            panels = [panel(lib, signer, verifier, pq_key, keys, n) for n in WIDTHS]
    wins = [p['deposits'] for p in panels if p['median_paired_batch_saving_ns'] > 0]
    cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    dataset = {'schema': 1, 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa', 'build': provenance,
               'host': {'cpu': cpu, 'model': cpu_model, 'platform': platform.platform(), 'python': platform.python_version(),
                        'liboqs': oqs.oqs_version(), 'python_ssl': ssl.OPENSSL_VERSION}, 'panels': panels,
               'widths_with_positive_median_paired_batch_saving': wins,
               'scope': 'Warm one-thread verification on synthetic payment digests. Both paths parse every Schnorr key and verify one shared ML-DSA signature. OpenSSL batch timing includes fresh coefficient generation. Sighash construction, Core block connection and consensus activation are outside the timer.'}
    require(len(panels) == 8 and all(len(p['thread_cpu_ns']) == 8 for p in panels), 'Incomplete dataset')
    encoded = (json.dumps(dataset, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=args.output.parent, delete=False) as staged:
        name = Path(staged.name)
        try:
            staged.write(encoded)
            staged.flush()
            os.fsync(staged.fileno())
        except BaseException:
            staged.close()
            name.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(name.read_bytes()) == dataset, 'Dataset round trip failed')
        os.replace(name, args.output)
    finally:
        name.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(args.output), 'sha256': digest(encoded).hex(), 'widths_with_batch_saving': wins,
                      'panels': [{k: v for k, v in p.items() if k not in ('thread_cpu_ns', 'signed_fixture_sha256')} for p in panels]}))


if __name__ == '__main__':
    main()
