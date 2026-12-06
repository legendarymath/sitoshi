"""Measure two successive SIT-BIP-0103 verification workloads on one Linux CPU."""
import json
import os
import platform
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SECP_REV = '0cdc758a56360bf58a851fe91085a327ec97685a'
DEST = ROOT / 'benchmarks' / 'sweep_replacement_parsed_keys.json'

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#include <time.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>

using Byte = unsigned char;
using Bytes = std::vector<Byte>;
using Word = std::array<Byte, 32>;
constexpr size_t N = 64, OWNERS = 7;
using Context = const secp256k1_context*;
void need(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
uint64_t cpu_ns() {
    timespec t{};
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}
Word hash(const Bytes& bytes) {
    Word out{};
    need(SHA256(bytes.data(), bytes.size(), out.data()) != nullptr, "SHA256");
    return out;
}
struct DepositKey { secp256k1_keypair pair; Word wire; };
struct Owner { Bytes pk, sk; };
struct Input { Word wire, digest; std::array<Byte,64> sig; };
struct Payment {
    std::array<Input,N> inputs;
    std::array<Word,OWNERS> owner_digest;
    std::array<Bytes,OWNERS> owner_sig;
};
struct Entry { Word wire; secp256k1_xonly_pubkey parsed; };
using Index = std::array<Entry,N>;
using Owners = std::array<Owner,OWNERS>;
using Keys = std::array<DepositKey,2*N>;

void make_keys(Context ctx, const OQS_SIG* alg, Keys& keys, Owners& owners) {
    for (auto& k : keys) {
        Word secret{};
        do { OQS_randombytes(secret.data(), secret.size()); }
        while (!secp256k1_ec_seckey_verify(ctx, secret.data()));
        need(secp256k1_keypair_create(ctx, &k.pair, secret.data()), "keypair");
        secp256k1_xonly_pubkey pub;
        need(secp256k1_keypair_xonly_pub(ctx, &pub, nullptr, &k.pair), "extract key");
        need(secp256k1_xonly_pubkey_serialize(ctx, k.wire.data(), &pub), "encode key");
        OQS_MEM_cleanse(secret.data(), secret.size());
    }
    for (auto& o : owners) {
        o.pk.resize(alg->length_public_key);
        o.sk.resize(alg->length_secret_key);
        need(OQS_SIG_keypair(alg, o.pk.data(), o.sk.data()) == OQS_SUCCESS, "PQ keypair");
    }
}

Word authorization(const Word& payment, Byte role, Byte index) {
    Bytes bytes(payment.begin(), payment.end());
    bytes.push_back(role);
    bytes.push_back(index);
    return hash(bytes);
}
Payment make_payment(Context ctx, const OQS_SIG* alg, const Owners& owners,
                     const Keys& keys, size_t overlap, bool replacement) {
    Payment p{};
    const std::string domain = "Sitoshi/0103/replacement-benchmark/v1";
    Bytes bytes(domain.begin(), domain.end());
    // A changed output commitment also changes the digest at full input overlap.
    bytes.push_back(replacement ? 2 : 1);
    for (const auto& o : owners) bytes.insert(bytes.end(), o.pk.begin(), o.pk.end());
    std::array<size_t,N> selected{};
    for (size_t i = 0; i < N; ++i) {
        // Reverse the retained ordering so a successful lookup cannot rely on position.
        selected[i] = !replacement ? i : (i < overlap ? overlap - 1 - i : N + i);
        auto& wire = p.inputs[i].wire;
        wire = keys[selected[i]].wire;
        bytes.insert(bytes.end(), wire.begin(), wire.end());
        bytes.push_back(static_cast<Byte>(selected[i] % OWNERS));
    }
    Word payment = hash(bytes);
    for (size_t i = 0; i < N; ++i) {
        auto& input = p.inputs[i];
        input.digest = authorization(payment, 0, static_cast<Byte>(i));
        need(secp256k1_schnorrsig_sign32(ctx, input.sig.data(), input.digest.data(),
             &keys[selected[i]].pair, nullptr), "Schnorr sign");
    }
    for (size_t i = 0; i < OWNERS; ++i) {
        auto& sig = p.owner_sig[i];
        p.owner_digest[i] = authorization(payment, 1, static_cast<Byte>(i));
        sig.resize(alg->length_signature);
        size_t len = 0;
        need(OQS_SIG_sign(alg, sig.data(), &len, p.owner_digest[i].data(), 32,
                          owners[i].sk.data()) == OQS_SUCCESS, "PQ sign");
        sig.resize(len);
    }
    return p;
}

// The caller supplies private staging space for a new index and publishes it only
// after this function accepts. Parsed objects live within this libsecp process.
bool verify(Context ctx, const OQS_SIG* alg, const Owners& owners, const Payment& p,
            const Index* prior, Index* staging, size_t& hits) {
    hits = 0;
    for (size_t i = 0; i < N; ++i) {
        const auto& in = p.inputs[i];
        secp256k1_xonly_pubkey decoded;
        const secp256k1_xonly_pubkey* pub = nullptr;
        if (prior) {
            const auto it = std::lower_bound(prior->begin(), prior->end(), in.wire,
                [](const Entry& e, const Word& wire) { return e.wire < wire; });
            if (it != prior->end() && it->wire == in.wire) {
                pub = &it->parsed;
                ++hits;
            }
        }
        if (!pub) {
            if (!secp256k1_xonly_pubkey_parse(ctx, &decoded, in.wire.data())) return false;
            pub = &decoded;
        }
        if (!secp256k1_schnorrsig_verify(ctx, in.sig.data(), in.digest.data(), 32, pub)) return false;
        if (staging) (*staging)[i] = Entry{in.wire, *pub};
    }
    for (size_t i = 0; i < OWNERS; ++i) {
        const auto& sig = p.owner_sig[i];
        if (OQS_SIG_verify(alg, p.owner_digest[i].data(), 32, sig.data(), sig.size(),
                           owners[i].pk.data()) != OQS_SUCCESS) return false;
    }
    if (staging) std::sort(staging->begin(), staging->end(),
                          [](const Entry& a, const Entry& b) { return a.wire < b.wire; });
    return true;
}
struct Times { uint64_t first, next; };
Times run(Context ctx, const OQS_SIG* alg, const Owners& owners, const Payment& first,
          const Payment& next, bool use_index, size_t overlap) {
    Index staging;
    size_t first_hits = 0, next_hits = 0;
    uint64_t start = cpu_ns();
    bool accepted = verify(ctx, alg, owners, first, nullptr, use_index ? &staging : nullptr, first_hits);
    uint64_t middle = cpu_ns();
    need(accepted, "predecessor verification");
    accepted = verify(ctx, alg, owners, next, use_index ? &staging : nullptr, nullptr, next_hits);
    uint64_t end = cpu_ns();
    need(accepted && first_hits == 0 && next_hits == (use_index ? overlap : 0), "lookup or verification");
    need(start < middle && middle < end, "nonpositive measurement");
    return {middle - start, end - middle};
}
void controls(Context ctx, const OQS_SIG* alg, const Owners& owners, const Payment& first,
              const Payment& next, size_t overlap) {
    Index index;
    size_t hits = 0;
    need(verify(ctx, alg, owners, first, nullptr, &index, hits), "control predecessor");
    for (const Index* previous : std::array<const Index*,2>{nullptr, &index}) {
        Payment edited = next;
        const size_t original = overlap ? overlap - 1 : 0;
        edited.inputs[0].sig = first.inputs[original].sig;
        need(edited.inputs[0].digest != first.inputs[original].digest, "unchanged input digest");
        need(!verify(ctx, alg, owners, edited, previous, nullptr, hits), "stale deposit signature accepted");
        edited = next;
        edited.owner_sig.back() = first.owner_sig.back();
        need(!verify(ctx, alg, owners, edited, previous, nullptr, hits), "stale owner signature accepted");
        edited = next;
        edited.inputs.back().wire.fill(0xff);
        need(!verify(ctx, alg, owners, edited, previous, nullptr, hits), "invalid x-only key accepted");
    }
}
int main() try {
    std::unique_ptr<secp256k1_context,decltype(&secp256k1_context_destroy)> ctx(
        secp256k1_context_create(SECP256K1_CONTEXT_NONE), &secp256k1_context_destroy);
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), &OQS_SIG_free);
    need(ctx && alg, "missing crypto backend");
    std::cout << "meta " << sizeof(Index) << ' ' << OQS_version() << '\n';
    const std::array<size_t,3> overlaps{0,32,64};
    for (int panel = 0; panel < 4; ++panel) {
        Keys keys;
        Owners owners;
        make_keys(ctx.get(), alg.get(), keys, owners);
        auto first = make_payment(ctx.get(), alg.get(), owners, keys, N, false);
        for (size_t j = 0; j < overlaps.size(); ++j) {
            size_t overlap = overlaps[(j + panel) % overlaps.size()];
            auto next = make_payment(ctx.get(), alg.get(), owners, keys, overlap, true);
            controls(ctx.get(), alg.get(), owners, first, next, overlap);
            for (int trial = -1; trial < 6; ++trial) {
                Times t[2];
                int initial = (trial + 1 + panel + int(j)) % 2;
                for (int n = 0; n < 2; ++n) {
                    int arm = (initial + n) % 2;
                    t[arm] = run(ctx.get(), alg.get(), owners, first, next, arm == 1, overlap);
                }
                if (trial >= 0) std::cout << "row " << panel << ' ' << overlap << ' ' << trial << ' '
                    << initial << ' ' << t[0].first << ' ' << t[0].next << ' '
                    << t[1].first << ' ' << t[1].next << '\n';
            }
        }
        for (auto& k : keys) OQS_MEM_cleanse(&k.pair, sizeof(k.pair));
        for (auto& o : owners) OQS_MEM_cleanse(o.sk.data(), o.sk.size());
    }
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
'''


def command(*args, **kwargs):
    return subprocess.run(list(map(str, args)), check=True, text=True, **kwargs)


def build(work):
    source = work / 'secp256k1'
    command('git', 'init', '-q', source)
    command('git', '-C', source, 'fetch', '-q', '--depth=1',
            'https://github.com/bitcoin-core/secp256k1.git', SECP_REV)
    command('git', '-C', source, 'checkout', '-q', '--detach', 'FETCH_HEAD')
    if command('git', '-C', source, 'rev-parse', 'HEAD', capture_output=True).stdout.strip() != SECP_REV:
        raise RuntimeError('unexpected libsecp256k1 revision')
    flags = ['-O2', '-std=c99', '-D_GNU_SOURCE', '-DENABLE_MODULE_EXTRAKEYS=1',
             '-DENABLE_MODULE_SCHNORRSIG=1', '-DECMULT_WINDOW_SIZE=15',
             '-DCOMB_BLOCKS=43', '-DCOMB_TEETH=6', '-I', source, '-I', source / 'include']
    objects = []
    for stem in ('secp256k1', 'precomputed_ecmult', 'precomputed_ecmult_gen'):
        obj = work / (stem + '.o')
        command('cc', *flags, '-c', source / 'src' / (stem + '.c'), '-o', obj)
        objects.append(obj)
    cpp = work / 'replay.cpp'
    cpp.write_text(NATIVE, encoding='utf-8')
    lib = next((p for d in ('/usr/local/lib', '/usr/local/lib64')
                for p in sorted(Path(d).glob('liboqs.so*')) if p.is_file()), None)
    binary = work / 'replay'
    link = [str(lib), '-Wl,-rpath,' + str(lib.parent)] if lib else ['-loqs']
    command('g++', '-O2', '-std=c++17', '-I', source / 'include', '-I/usr/local/include',
            cpp, *objects, *link, '-lcrypto', '-pthread', '-o', binary)
    return binary


def main():
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[0]
    with tempfile.TemporaryDirectory(prefix='sweep-replacement-') as tmp:
        binary = build(Path(tmp))
        os.sched_setaffinity(0, {cpu})
        try:
            output = command(binary, capture_output=True).stdout
        except subprocess.CalledProcessError as exc:
            raise RuntimeError(exc.stderr.strip() or 'native verification failed') from exc
        finally:
            os.sched_setaffinity(0, allowed)
    fields = ('panel', 'overlap', 'trial', 'indexed_first_in_pair', 'stock_first_ns',
              'stock_next_ns', 'indexed_first_ns', 'indexed_next_ns')
    lines = output.splitlines()
    marker, index_bytes, oqs_version = lines[0].split()
    if marker != 'meta' or int(index_bytes) <= 0:
        raise ValueError('missing native metadata')
    rows = []
    for line in lines[1:]:
        mark, *values = line.split()
        if mark != 'row' or len(values) != len(fields):
            raise ValueError('malformed timing record')
        rows.append(dict(zip(fields, map(int, values))))
    expected = {(p, k, t) for p in range(4) for k in (0, 32, 64) for t in range(6)}
    actual = {(r['panel'], r['overlap'], r['trial']) for r in rows}
    if actual != expected or len(rows) != len(expected):
        raise ValueError('incomplete timing panel')
    summary = {}
    for overlap in (0, 32, 64):
        panel = [r for r in rows if r['overlap'] == overlap]
        if any(sum(r['indexed_first_in_pair'] for r in panel if r['panel'] == p) != 3 for p in range(4)):
            raise ValueError('unbalanced timing order')
        ratios = [(r['indexed_first_ns'] + r['indexed_next_ns']) /
                  (r['stock_first_ns'] + r['stock_next_ns']) for r in panel]
        summary[str(overlap)] = {
            'median_two_sweep_paired_cpu_ratio': statistics.median(ratios),
            'median_replacement_only_paired_cpu_ratio': statistics.median(
                r['indexed_next_ns'] / r['stock_next_ns'] for r in panel),
            'median_first_sweep_increment_ns': statistics.median(
                r['indexed_first_ns'] - r['stock_first_ns'] for r in panel),
            'two_sweep_pairs_with_lower_indexed_cpu': sum(x < 1 for x in ratios),
            'pairs': len(panel)}
    cpuinfo = Path('/proc/cpuinfo').read_text()
    result = {'status': 'PASS', 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa',
              'secp256k1_revision': SECP_REV, 'liboqs_runtime': oqs_version,
              'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
              'cpu_model': next((s.partition(':')[2].strip() for s in cpuinfo.splitlines()
                                 if s.startswith('model name')), platform.machine()),
              'cc': command('cc', '--version', capture_output=True).stdout.splitlines()[0],
              'cxx': command('g++', '--version', capture_output=True).stdout.splitlines()[0],
              'optimization': '-O2', 'clock': 'CLOCK_THREAD_CPUTIME_ID',
              'deposits_per_sweep': 64, 'owners_per_sweep': 7, 'index_bytes': int(index_bytes),
              'controls': ['changed payment rejects predecessor deposit signature',
                           'changed payment rejects predecessor owner signature',
                           'out-of-field deposit key rejected on both paths'],
              'scope': 'Warm single-core native verification of precomputed benchmark digests. The index holds only the preceding sweep and is built inside first-sweep timing. Zero overlap is a lookup-miss control. The fixture omits Core mempool policy, Bitcoin sighash construction, UTXO reads and any persistent cache. Trials reuse signed fixtures within each independent key set.',
              'summary_by_overlap': summary, 'raw_pairs': rows}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, prefix='.replacement-',
                                     encoding='utf-8', delete=False) as out:
        temp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DEST)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)),
                      'index_bytes': int(index_bytes), 'summary_by_overlap': summary}))


if __name__ == '__main__':
    main()
