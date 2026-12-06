"""Run a native, paired first-use replay for an experimental SIT-BIP-0002 ML-DSA row.

The committed row would select one wire grammar. This harness implements the
signature field only. Stock liboqs signs and verifies the original FIPS encoding.
"""
import json
import os
import platform
import subprocess
import tempfile
from pathlib import Path


NATIVE = r'''
#include <oqs/oqs.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

using Byte = uint8_t;
constexpr size_t prefix = 2336, omega = 80, k = 4;
constexpr size_t stock_size = prefix + omega + k;
constexpr size_t boundary = prefix + omega;
using Stock = std::array<Byte, stock_size>;
using Wire = std::vector<Byte>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

// Wire = unchanged prefix || occupied positions || first three cumulative ends.
// The witness item's length supplies end[3]. Positions restart at each polynomial.
bool expand(const Wire& wire, Stock& raw) {
    constexpr size_t minimum = prefix + k - 1;
    if (wire.size() < minimum || wire.size() > minimum + omega) return false;
    const size_t count = wire.size() - minimum;
    const Byte* positions = wire.data() + prefix;
    const Byte* ends = positions + count;
    size_t start = 0;
    for (size_t poly = 0; poly < k; ++poly) {
        const size_t end = poly + 1 == k ? count : ends[poly];
        if (end < start || end > count) return false;
        for (size_t j = start + 1; j < end; ++j) {
            if (positions[j - 1] >= positions[j]) return false;
        }
        start = end;
    }
    std::memcpy(raw.data(), wire.data(), prefix + count);
    std::memset(raw.data() + prefix + count, 0, omega - count);
    std::memcpy(raw.data() + boundary, ends, k - 1);
    raw.back() = static_cast<Byte>(count);
    return true;
}

bool pack(const Stock& raw, Wire& wire) {
    const size_t count = raw.back();
    if (count > omega) return false;
    Wire candidate(raw.begin(), raw.begin() + prefix + count);
    candidate.insert(candidate.end(), raw.begin() + boundary, raw.end() - 1);
    Stock check;
    if (!expand(candidate, check) || check != raw) return false;
    wire.swap(candidate);
    return true;
}

void codec_tests() {
    Wire wire;
    Stock rebuilt;
    for (size_t count = 0; count <= omega; ++count) {
        for (size_t active = 0; active < k; ++active) {
            Stock raw{};
            for (size_t j = 0; j < count; ++j) raw[prefix + j] = 256 - count + j;
            for (size_t p = active; p < k; ++p) raw[boundary + p] = count;
            require(pack(raw, wire) && expand(wire, rebuilt) && rebuilt == raw, "boundary round trip");
            require(wire.size() == prefix + count + 3, "wire length");
        }
    }
    Stock raw{};
    raw[prefix] = raw[prefix + 1] = 7;
    raw[boundary] = 1;
    raw[boundary + 1] = raw[boundary + 2] = raw.back() = 2;
    require(pack(raw, wire), "equal positions in distinct polynomials");
    auto bad = wire;
    bad[bad.size() - 3] = 2;
    require(!expand(bad, rebuilt), "duplicate position accepted");
    bad[prefix + 1] = 6;
    require(!expand(bad, rebuilt), "descending positions accepted");
    bad = wire;
    bad[bad.size() - 2] = 0;
    require(!expand(bad, rebuilt), "decreasing ends accepted");
    bad = wire;
    bad.back() = 3;
    require(!expand(bad, rebuilt), "end beyond count accepted");
    require(!expand(Wire(prefix + 2), rebuilt), "short field accepted");
    require(!expand(Wire(prefix + omega + 4), rebuilt), "oversized field accepted");
    raw[prefix + 2] = 1;
    require(!pack(raw, wire), "nonzero stock padding accepted");
}

struct Payment {
    std::array<Byte, 1312> pk;
    std::array<Byte, 32> digest;
    Stock signature;
    Wire wire;
};

bool verifies(const OQS_SIG* alg, const Payment& p, const Stock& signature) {
    return OQS_SIG_verify(alg, p.digest.data(), p.digest.size(), signature.data(),
                          signature.size(), p.pk.data()) == OQS_SUCCESS;
}

std::vector<Payment> make_panel(const OQS_SIG* alg) {
    std::vector<Payment> panel(512);
    std::vector<Byte> secret(alg->length_secret_key);
    for (auto& p : panel) {
        OQS_randombytes(p.digest.data(), p.digest.size());
        require(OQS_SIG_keypair(alg, p.pk.data(), secret.data()) == OQS_SUCCESS, "key generation");
        size_t length = 0;
        require(OQS_SIG_sign(alg, p.signature.data(), &length, p.digest.data(), p.digest.size(),
                             secret.data()) == OQS_SUCCESS && length == stock_size, "stock signing");
        require(pack(p.signature, p.wire), "stock signature did not round trip");
        Stock rebuilt;
        require(expand(p.wire, rebuilt) && verifies(alg, p, rebuilt), "rebuilt signature failed");
        p.digest[0] ^= 1;
        require(!verifies(alg, p, rebuilt), "changed digest accepted");
        p.digest[0] ^= 1;
    }
    OQS_MEM_cleanse(secret.data(), secret.size());
    return panel;
}

uint64_t thread_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}

uint64_t timed(const OQS_SIG* alg, const std::vector<Payment>& panel, bool candidate,
               size_t offset) {
    Stock rebuilt;
    size_t index = offset;
    const auto start = thread_ns();
    for (size_t i = 0; i < panel.size(); ++i) {
        const auto& p = panel[index];
        const Stock* signature = &p.signature;
        if (candidate) {
            require(expand(p.wire, rebuilt), "timed expansion");
            signature = &rebuilt;
        }
        require(verifies(alg, p, *signature), "timed verify");
        if (++index == panel.size()) index = 0;
    }
    return thread_ns() - start;
}

int main() {
    try {
        codec_tests();
        OQS_init();
        std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
        require(alg && alg->length_public_key == 1312 && alg->length_signature == stock_size,
                "expected ML-DSA-44 ABI");
        std::cout << "{\"liboqs\":\"" << OQS_version() << "\",\"cohorts\":[";
        for (size_t cohort = 0; cohort < 2; ++cohort) {
            const auto panel = make_panel(alg.get());
            timed(alg.get(), panel, false, 0);
            timed(alg.get(), panel, true, 0);
            if (cohort) std::cout << ',';
            std::cout << "{\"wire_bytes\":[";
            for (size_t i = 0; i < panel.size(); ++i) {
                if (i) std::cout << ',';
                std::cout << panel[i].wire.size();
            }
            std::cout << "],\"paired_stock_candidate_thread_ns\":[";
            for (size_t round = 0; round < 16; ++round) {
                uint64_t stock, candidate;
                const size_t offset = (round * 37) % panel.size();
                if ((round + cohort) % 2 == 0) {
                    stock = timed(alg.get(), panel, false, offset);
                    candidate = timed(alg.get(), panel, true, offset);
                } else {
                    candidate = timed(alg.get(), panel, true, offset);
                    stock = timed(alg.get(), panel, false, offset);
                }
                if (round) std::cout << ',';
                std::cout << '[' << stock << ',' << candidate << ']';
            }
            std::cout << "]}";
        }
        std::cout << "]}\n";
        alg.reset();
        OQS_destroy();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
'''


def price_cohort(cohort):
    sizes = cohort['wire_bytes']
    pairs = cohort['paired_stock_candidate_thread_ns']
    if len(sizes) != 512 or any(not 2339 <= n <= 2419 for n in sizes):
        raise ValueError('unexpected wire corpus')
    if len(pairs) != 16 or any(min(a, b) <= 0 for a, b in pairs):
        raise ValueError('incomplete timing panel')
    # Both signature lengths have a three-byte CompactSize prefix. Witness
    # bytes therefore subtract one-for-one from the Turn 1572 input fixture.
    raw = [3973 - (2420 - n) for n in sizes]
    floors = [(3256 * b + a - 1) // a for a, b in pairs]
    wire_saved = sum(2420 - n for n in sizes)
    charged_saved = [sum(3973 - max(w, floor) for w in raw) for floor in floors]
    if any(s > wire_saved for s in charged_saved):
        raise ValueError('charged saving exceeds serialized saving')
    cohort['experimental_floor_WU_by_pair'] = floors
    cohort['panel_first_use_charged_WU_saved_by_pair'] = charged_saved
    return {'payments': len(sizes), 'witness_bytes_saved': wire_saved,
            'per_signature_bytes_saved_range': [2420 - max(sizes), 2420 - min(sizes)],
            'pairs_preserving_all_wire_savings': sum(s == wire_saved for s in charged_saved),
            'panel_charged_WU_saved_range': [min(charged_saved), max(charged_saved)]}


def main():
    root = Path(__file__).resolve().parents[2]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    flags = ['-std=c++17', '-O3']
    link_flags = ['-loqs', '-pthread']
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'replay.cpp'
        binary = Path(tmp) / 'replay'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(source), *link_flags, '-o', str(binary)], check=True)
        report = json.loads(subprocess.check_output([str(binary)], text=True))
    if len(report['cohorts']) != 2:
        raise ValueError('missing independent cohort')
    summaries = [price_cohort(c) for c in report['cohorts']]
    report.update(status='PASS', summary=summaries, pinned_cpu=cpu,
                  machine=platform.machine(), kernel=platform.release(),
                  compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                  compiler_flags=flags, linker_flags=link_flags, stock_signature_bytes=2420,
                  stock_first_use_fixture_WU=3973, stock_floor_WU=3256,
                  scope='Native thread CPU for signature verification including candidate expansion and canonical hint checks. Warm single-core replay on random 32-byte payment digests. Key commitments, transaction parsing and signing are outside the timer. First-use pricing applies the Turn 1572 fixture and floor to each measured pair. Samples do not bound worst-case block CPU.')
    target = root / 'benchmarks' / 'mldsa44_unpadded_first_use_replay.json'
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=target.parent, delete=False, encoding='utf-8') as out:
        staging = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            staging.unlink(missing_ok=True)
            raise
    try:
        os.replace(staging, target)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(target.relative_to(root)), 'cohorts': summaries}))


if __name__ == '__main__':
    main()
