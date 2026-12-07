"""Measure two native verification queues on identical first-disclosure fixtures."""
import csv
import hashlib
import io
import json
import os
import platform
import shlex
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_parallel_first_spend_queue.json'
ROUNDS = 12
NATIVE = r'''
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Suite = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr int count = 256;
constexpr int rounds = 12;
constexpr int mayo = 0;
constexpr int shake = 1;
const char* names[] = {"MAYO-2", "QRUOV-1q31L3-shake"};

void require(bool ok, const char* message) {
    if (!ok) { std::cerr << message << '\n'; std::exit(1); }
}
Suite make_suite(int index) {
    Suite suite(OQS_SIG_new(names[index]), OQS_SIG_free);
    require(bool(suite), names[index]);
    return suite;
}
void pin(int cpu) {
    require(cpu >= 0 && cpu < CPU_SETSIZE, "CPU outside affinity mask representation");
    cpu_set_t mask;
    CPU_ZERO(&mask);
    CPU_SET(cpu, &mask);
    require(pthread_setaffinity_np(pthread_self(), sizeof(mask), &mask) == 0, "pin failed");
}
uint64_t now(clockid_t clock) {
    timespec t{};
    require(clock_gettime(clock, &t) == 0, "clock_gettime failed");
    return uint64_t(t.tv_sec) * 1000000000ULL + uint64_t(t.tv_nsec);
}
struct Payment {
    int kind;
    std::array<uint8_t, 32> digest{};
    Bytes pk, sig;
};
bool verify(const OQS_SIG* suite, const Payment& payment, const uint8_t* digest) {
    return OQS_SIG_verify(suite, digest, payment.digest.size(), payment.sig.data(),
                          payment.sig.size(), payment.pk.data()) == OQS_SUCCESS;
}
void field(std::ofstream& out, const uint8_t* data, size_t length) {
    require(length <= UINT32_MAX, "corpus field too large");
    for (int shift = 0; shift < 32; shift += 8) out.put(char((length >> shift) & 255));
    out.write(reinterpret_cast<const char*>(data), length);
}
std::vector<Payment> make_corpus(const char* path) {
    std::ofstream out(path, std::ios::binary);
    require(bool(out), "open public corpus");
    std::array<Suite, 2> suites{make_suite(mayo), make_suite(shake)};
    std::vector<Payment> payments;
    for (int i = 0; i < count; ++i) {
        Payment p{};
        p.kind = i % 4 == 0 ? shake : mayo;
        const auto* suite = suites[p.kind].get();
        OQS_randombytes(p.digest.data(), p.digest.size());
        p.digest[0] = static_cast<uint8_t>(i);
        p.pk.resize(suite->length_public_key);
        p.sig.resize(suite->length_signature);
        Bytes secret(suite->length_secret_key);
        size_t size = 0;
        require(OQS_SIG_keypair(suite, p.pk.data(), secret.data()) == OQS_SUCCESS, "keygen");
        require(OQS_SIG_sign(suite, p.sig.data(), &size, p.digest.data(), p.digest.size(),
                             secret.data()) == OQS_SUCCESS, "sign");
        OQS_MEM_cleanse(secret.data(), secret.size());
        require(size > 0 && size <= p.sig.size(), "signature length");
        p.sig.resize(size);
        require(verify(suite, p, p.digest.data()), "positive control");
        auto changed = p.digest;
        changed.back() ^= 1;
        require(!verify(suite, p, changed.data()), "changed digest accepted");
        out.put(char(p.kind));
        field(out, p.digest.data(), p.digest.size());
        field(out, p.pk.data(), p.pk.size());
        field(out, p.sig.data(), p.sig.size());
        payments.push_back(std::move(p));
    }
    out.close();
    require(bool(out), "write public corpus");
    return payments;
}
struct Sample { uint64_t elapsed, cpu; };
Sample run(const std::vector<Payment>& jobs, const std::vector<int>& layout,
           const std::array<int, 4>& cpus, int width, bool prioritize, bool controls) {
    std::mutex lock;
    std::condition_variable cv;
    int ready = 0, finished = 0;
    bool start = false;
    std::atomic<int> cursor{0};
    std::vector<int> order(count);
    std::array<uint8_t, count> verdict;
    verdict.fill(2);
    std::vector<std::thread> threads;
    for (int w = 0; w < width; ++w) {
        threads.emplace_back([&, w] {
            pin(cpus[w]);
            std::array<Suite, 2> suites{make_suite(mayo), make_suite(shake)};
            for (int i : {0, 1}) {
                const auto& p = jobs[i];
                require(verify(suites[p.kind].get(), p, p.digest.data()), "worker warmup");
            }
            {
                std::unique_lock<std::mutex> guard(lock);
                ++ready;
                cv.notify_all();
                cv.wait(guard, [&] { return start; });
            }
            for (;;) {
                int slot = cursor.fetch_add(1, std::memory_order_relaxed);
                if (slot >= count) break;
                int id = order[slot];
                const auto& p = jobs[id];
                if (controls && id % 11 == 0) {
                    auto changed = p.digest;
                    changed.back() ^= 1;
                    verdict[id] = verify(suites[p.kind].get(), p, changed.data());
                } else {
                    verdict[id] = verify(suites[p.kind].get(), p, p.digest.data());
                }
            }
            std::lock_guard<std::mutex> guard(lock);
            ++finished;
            cv.notify_all();
        });
    }
    std::unique_lock<std::mutex> guard(lock);
    cv.wait(guard, [&] { return ready == width; });
    auto cpu0 = now(CLOCK_PROCESS_CPUTIME_ID);
    auto wall0 = now(CLOCK_MONOTONIC_RAW);
    std::copy(layout.begin(), layout.end(), order.begin());
    if (prioritize) {
        std::stable_partition(order.begin(), order.end(), [&](int id) { return jobs[id].kind == shake; });
    }
    start = true;
    cv.notify_all();
    cv.wait(guard, [&] { return finished == width; });
    Sample sample{now(CLOCK_MONOTONIC_RAW) - wall0, now(CLOCK_PROCESS_CPUTIME_ID) - cpu0};
    guard.unlock();
    for (auto& thread : threads) thread.join();
    for (int id = 0; id < count; ++id) {
        require(verdict[id] == uint8_t(!(controls && id % 11 == 0)), "verdict at wrong input");
    }
    return sample;
}
int main(int argc, char** argv) {
    require(argc == 7, "usage: worker public-corpus coordinator cpu0 cpu1 cpu2 cpu3");
    pin(std::stoi(argv[2]));
    std::array<int, 4> cpus{};
    for (int i = 0; i < 4; ++i) cpus[i] = std::stoi(argv[i + 3]);
    OQS_init();
    auto jobs = make_corpus(argv[1]);
    std::array<std::vector<int>, 2> layouts;
    layouts[0].resize(count);
    std::iota(layouts[0].begin(), layouts[0].end(), 0);
    layouts[1] = layouts[0];
    std::stable_partition(layouts[1].begin(), layouts[1].end(), [&](int id) { return jobs[id].kind == mayo; });
    std::cout << OQS_version() << '\n' << "round,layout,workers,policy,elapsed_ns,process_cpu_ns\n";
    for (int r = -1; r < rounds; ++r) {
        for (int k = 0; k < 6; ++k) {
            int cell = (k + r + 1) % 6;
            int layout = cell / 3, width = 1 << (cell % 3);
            for (int arm = 0; arm < 2; ++arm) {
                bool first_expensive = (arm + r + 1 + cell) % 2 != 0;
                auto s = run(jobs, layouts[layout], cpus, width, first_expensive, r < 0);
                if (r >= 0) std::cout << r << ',' << (layout ? "mayo_then_qruov" : "interleaved")
                    << ',' << width << ',' << (first_expensive ? "qruov_first" : "input_order")
                    << ',' << s.elapsed << ',' << s.cpu << '\n';
            }
        }
    }
    OQS_destroy();
}
'''


def physical_cores():
    packages = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        topology = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
        package = int((topology / 'physical_package_id').read_text())
        core = int((topology / 'core_id').read_text())
        packages.setdefault(package, {}).setdefault(core, cpu)
    for package, cores in sorted(packages.items()):
        if len(cores) >= 5:
            selected = list(cores.items())[:5]
            return package, dict(selected), [cpu for _, cpu in selected]
    raise RuntimeError('Five allowed physical cores in one socket are required, including the coordinator')


def summarize(rows):
    indexed = {(x['round'], x['layout'], x['workers'], x['policy']): x for x in rows}
    if len(rows) != ROUNDS * 12 or len(indexed) != len(rows):
        raise ValueError('Incomplete or duplicated timing rows')
    result = []
    for layout in ('interleaved', 'mayo_then_qruov'):
        for workers in (1, 2, 4):
            pairs = [(indexed[r, layout, workers, 'input_order'], indexed[r, layout, workers, 'qruov_first']) for r in range(ROUNDS)]
            cell = {'layout': layout, 'workers': workers, 'rounds': len(pairs)}
            for metric in ('elapsed_ns', 'process_cpu_ns'):
                savings = [a[metric] - b[metric] for a, b in pairs]
                cell[metric] = {
                    'input_order_median': statistics.median(a[metric] for a, _ in pairs),
                    'qruov_first_median': statistics.median(b[metric] for _, b in pairs),
                    'median_paired_saving': statistics.median(savings),
                    'pairs_with_positive_saving': sum(value > 0 for value in savings),
                }
            result.append(cell)
    return result


def main():
    package, cores, cpus = physical_cores()
    compiler = shlex.split(os.environ.get('CXX') or 'c++')
    try:
        flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True, stderr=subprocess.DEVNULL))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-I/usr/local/include', '-L/usr/local/lib', '-loqs']
    build = ['-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror', '-pthread']
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source, executable, corpus = (directory / name for name in ('worker.cpp', 'worker', 'public.bin'))
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run([*compiler, *build, str(source), '-o', str(executable), *flags], check=True)
        proc = subprocess.run([str(executable), str(corpus), *map(str, cpus)], check=True, stdout=subprocess.PIPE, text=True, timeout=240)
        library, table = proc.stdout.split('\n', 1)
        if not library.strip():
            raise ValueError('Missing native library version')
        corpus_hash = hashlib.sha256(corpus.read_bytes()).hexdigest()
    rows = list(csv.DictReader(io.StringIO(table)))
    for row in rows:
        for field in ('round', 'workers', 'elapsed_ns', 'process_cpu_ns'):
            row[field] = int(row[field])
        if min(row['elapsed_ns'], row['process_cpu_ns']) <= 0:
            raise ValueError('Invalid timer reading')
    summary = summarize(rows)
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    receipt = {
        'status': 'PASS', 'proposal': 'sit-bip-0002-committed-key-pq-tapleaf',
        'comparison': 'F9 first-disclosure charge order versus input order on a shared atomic work queue',
        'first_disclosure_WU': {'QRUOV-1q31L3-shake': 40861, 'MAYO-2': 3171},
        'corpus_counts': {'QRUOV-1q31L3-shake': 64, 'MAYO-2': 192},
        'corpus_sha256': corpus_hash, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'liboqs': library, 'compiler': subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0],
        'flags': build + flags, 'kernel': platform.release(), 'machine': platform.machine(), 'cpu_model': cpu_model,
        'physical_package': package, 'core_to_cpu': cores, 'coordinator_cpu': cpus[0], 'worker_cpus': cpus[1:],
        'controls': 'Each fixture passed original-digest verification and rejected a changed digest. Every layout, width and queue also checked mixed verdicts by original input index before timing.',
        'scope': 'Independent liboqs checks on synthetic payment digests. Workers start ready with one warmup per suite. Measurements include copying and ordering the queue, waking workers, verification and completion notification. Process CPU includes all participating threads. CPU affinity does not reserve cores. Bitcoin Core script execution, commitment hashing, cold startup and cross-host variance are outside this trial.',
        'summary': summary, 'samples': rows,
    }
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        pending = Path(out.name)
        try:
            json.dump(receipt, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        if json.loads(pending.read_text())['samples'] != rows:
            raise ValueError('Dataset round-trip mismatch')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'corpus_sha256': corpus_hash, 'summary': summary}))


if __name__ == '__main__':
    main()
