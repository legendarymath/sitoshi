"""Measure the effect of the Falcon reference on the RTA1X-O1 work projection.

Run from the repository root. Each trial brackets the foreground queue with
Falcon, once with a useful sibling verifier and once without a helper. The
trial order is shuffled and the two conditions are counterbalanced. Both
scores use exactly the same loaded foreground observation.
"""
import csv
import hashlib
import io
import json
import os
import platform
import subprocess
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from statistics import median


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/pq_matched_falcon_denominator.json'
SCHEMES = ('FA', 'ML', 'SLH')
PRICES = {'FA': 1471, 'ML': 3907, 'SLH': 28105}
BUDGET = 4_000_000
REFERENCE = 2306
CAP = Fraction(6, 5)
# Reuse the Turn 2129 placements when the process has access to them.
ARCHIVE = [(8, 104), (32, 128), (65, 161), (84, 180)]

NATIVE = r'''
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <random>
#include <stdexcept>
#include <thread>
#include <vector>

using Bytes = std::vector<uint8_t>;
struct Item { Bytes pk, msg, sig; };
using Context = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;

static void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

struct Bank {
    Context ctx;
    std::vector<Item> items;
    explicit Bank(const char *name) : ctx(OQS_SIG_new(name), OQS_SIG_free) {
        require(bool(ctx), name);
        for (int i = 0; i < 8; ++i) {
            Item v{Bytes(ctx->length_public_key), Bytes(32), Bytes(ctx->length_signature)};
            Bytes sk(ctx->length_secret_key);
            OQS_randombytes(v.msg.data(), v.msg.size());
            require(OQS_SIG_keypair(ctx.get(), v.pk.data(), sk.data()) == OQS_SUCCESS, "keypair");
            size_t n = v.sig.size();
            require(OQS_SIG_sign(ctx.get(), v.sig.data(), &n, v.msg.data(), v.msg.size(), sk.data()) == OQS_SUCCESS, "sign");
            OQS_MEM_cleanse(sk.data(), sk.size());
            require(n > 0 && n <= v.sig.size(), "signature length");
            v.sig.resize(n);
            items.push_back(std::move(v));
            const Item &valid = items.back();
            verify(i);
            Bytes other = valid.msg;
            other[0] ^= 1;
            require(OQS_SIG_verify(ctx.get(), other.data(), other.size(), valid.sig.data(), valid.sig.size(), valid.pk.data()) != OQS_SUCCESS, "wrong message accepted");
        }
    }
    void verify(size_t index) const {
        const auto &v = items[index % items.size()];
        require(OQS_SIG_verify(ctx.get(), v.msg.data(), v.msg.size(), v.sig.data(), v.sig.size(), v.pk.data()) == OQS_SUCCESS, "valid signature rejected");
    }
};

static void pin(int cpu) {
    require(cpu >= 0 && cpu < CPU_SETSIZE, "cpu outside affinity mask");
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    require(sched_setaffinity(0, sizeof(set), &set) == 0 && sched_getcpu() == cpu, "pin cpu");
}

static uint64_t nanos(clockid_t clock) {
    timespec t{};
    require(clock_gettime(clock, &t) == 0, "read clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}

struct Timing { uint64_t cpu, wall, helper_checks; };
static Timing measure(const Bank &bank, int offset, const std::atomic<uint64_t> &progress) {
    const auto p = progress.load();
    const auto wall = nanos(CLOCK_MONOTONIC_RAW);
    const auto cpu = nanos(CLOCK_THREAD_CPUTIME_ID);
    for (int i = 0; i < 64; ++i) bank.verify(offset + i);
    const auto used = nanos(CLOCK_THREAD_CPUTIME_ID) - cpu;
    const auto elapsed = nanos(CLOCK_MONOTONIC_RAW) - wall;
    return {used, elapsed, progress.load() - p};
}

struct Job { int subject, helper, repeat; };
int main(int argc, char **argv) {
    require(argc == 9, "expected four foreground/sibling pairs");
    OQS_init();
    std::array<const char *, 3> names{"Falcon-padded-512", "ML-DSA-44", "SLH_DSA_PURE_SHA2_128S"};
    std::array<std::unique_ptr<Bank>, 3> subjects, helpers;
    for (size_t i = 0; i < names.size(); ++i) {
        subjects[i] = std::make_unique<Bank>(names[i]);
        helpers[i] = std::make_unique<Bank>(names[i]);
    }
    std::cout << OQS_version() << '\n';
    for (int pair = 0; pair < 4; ++pair) {
        const int cpu = std::stoi(argv[2 * pair + 1]);
        const int sibling = std::stoi(argv[2 * pair + 2]);
        pin(cpu);
        for (const auto &bank : subjects) for (int i = 0; i < 8; ++i) bank->verify(i);
        std::vector<Job> jobs;
        for (int s = 0; s < 3; ++s) for (int h = 0; h < 3; ++h)
            for (int r = 0; r < 6; ++r) jobs.push_back({s, h, r});
        std::mt19937 rng(2129 + pair);
        std::shuffle(jobs.begin(), jobs.end(), rng);
        for (const auto &j : jobs) {
            for (int phase = 0; phase < 2; ++phase) {
                const bool loaded = (j.repeat + pair + phase) % 2;
                std::atomic<bool> stop{false};
                std::atomic<uint64_t> progress{0};
                std::thread worker;
                if (loaded) {
                    worker = std::thread([&] {
                        pin(sibling);
                        uint64_t completed = 0;
                        while (!stop.load(std::memory_order_relaxed)) {
                            helpers[j.helper]->verify(completed);
                            progress.store(++completed, std::memory_order_release);
                        }
                    });
                    while (progress.load(std::memory_order_acquire) < 2) std::this_thread::yield();
                }
                const Timing before = measure(*subjects[0], j.repeat, progress);
                const Timing subject = measure(*subjects[j.subject], j.repeat, progress);
                const Timing after = measure(*subjects[0], j.repeat, progress);
                if (loaded) { stop.store(true); worker.join(); }
                std::cout << cpu << ',' << sibling << ',' << j.subject << ',' << j.helper << ',' << j.repeat << ',' << phase << ',' << loaded;
                for (Timing t : {before, subject, after})
                    std::cout << ',' << t.cpu << ',' << t.wall << ',' << t.helper_checks;
                std::cout << '\n';
            }
        }
    }
}
'''


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def cpu_pairs():
    allowed = os.sched_getaffinity(0)
    groups = set()
    for cpu in sorted(allowed):
        path = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list')
        members = set()
        for part in path.read_text().strip().split(','):
            ends = [int(x) for x in part.split('-')]
            members.update(range(ends[0], ends[-1] + 1))
        group = tuple(sorted(allowed & members))
        if len(group) >= 2:
            groups.add(group)
    selected = []
    for first, second in ARCHIVE:
        for group in sorted(groups):
            if {first, second}.issubset(group):
                selected.append((first, second))
                groups.remove(group)
                break
    selected.extend(group[:2] for group in sorted(groups))
    require(len(selected) >= 4, 'four accessible physical cores with SMT siblings are required')
    return selected[:4]


def score(scheme, idle, loaded):
    def anchor(row):
        return Fraction(row['before_cpu'] + row['after_cpu'], 2)
    unit = Fraction(BUDGET // PRICES[scheme], REFERENCE)
    t = loaded['subject_cpu']
    a, b = anchor(idle), anchor(loaded)
    idle_score, matched_score = unit * t / a, unit * t / b
    anchor_change = b / a
    require(idle_score == matched_score * anchor_change, 'denominator identity failed')
    return {'idle_reference_score': idle_score, 'matched_reference_score': matched_score,
            'falcon_loaded_over_idle': anchor_change,
            'subject_loaded_over_idle': Fraction(t, idle['subject_cpu']),
            'matched_relative_density': Fraction(PRICES['FA'], PRICES[scheme]) * t / b}


def classify(idle, matched):
    return {(False, False): 'neither', (True, False): 'idle_reference_only',
            (False, True): 'matched_reference_only', (True, True): 'both'}[idle > CAP, matched > CAP]


def self_test():
    a = dict(before_cpu=100, subject_cpu=100, after_cpu=100)
    b = dict(before_cpu=150, subject_cpu=150, after_cpu=150)
    s = score('FA', a, b)
    require(s['matched_relative_density'] == 1 and s['falcon_loaded_over_idle'] == Fraction(3, 2), 'control arithmetic')
    require(classify(s['idle_reference_score'], s['matched_reference_score']) == 'idle_reference_only', 'reference swap control')
    require(classify(CAP, CAP) == 'neither', 'threshold equality')


def main():
    self_test()
    pairs = cpu_pairs()
    with tempfile.TemporaryDirectory() as temp:
        source, exe = Path(temp) / 'panel.cpp', Path(temp) / 'panel'
        source.write_text(NATIVE)
        subprocess.run(['g++', '-std=c++17', '-O2', '-pthread', str(source), '-loqs', '-o', str(exe)], check=True, timeout=45)
        run = subprocess.run([str(exe), *(str(c) for pair in pairs for c in pair)], capture_output=True, text=True, timeout=120)
        require(run.returncode == 0, f'native benchmark failed ({run.returncode}): {run.stderr[-2000:]}')
    version, measurements = run.stdout.split('\n', 1)
    require(bool(version.strip()), 'missing liboqs version')
    fields = ['cpu', 'sibling', 'scheme', 'helper', 'repeat', 'phase', 'loaded']
    fields.extend(f'{stage}_{metric}' for stage in ('before', 'subject', 'after') for metric in ('cpu', 'wall', 'progress'))
    raw, paired = [], defaultdict(dict)
    for values in csv.reader(io.StringIO(measurements)):
        require(len(values) == len(fields), 'incomplete timing row')
        row = dict(zip(fields, map(int, values)))
        cpu, sibling = row['cpu'], row['sibling']
        require((cpu, sibling) in pairs and row['repeat'] in range(6), 'unexpected placement or repeat')
        require(row['phase'] in (0, 1) and row['loaded'] == (row['repeat'] + pairs.index((cpu, sibling)) + row['phase']) % 2, 'unbalanced condition order')
        for key in ('scheme', 'helper'):
            require(row[key] in range(3), 'unknown algorithm')
            row[key] = SCHEMES[row[key]]
        for stage in ('before', 'subject', 'after'):
            require(row[f'{stage}_cpu'] > 0 and row[f'{stage}_wall'] > 0, 'empty timing')
            require(row[f'{stage}_progress'] >= 0, 'invalid helper count')
            if not row['loaded']:
                require(row[f'{stage}_progress'] == 0, 'unexpected helper in idle control')
        trial = paired[cpu, row['scheme'], row['helper'], row['repeat']]
        require(row['loaded'] not in trial, 'duplicate trial condition')
        trial[row['loaded']] = row
        raw.append(row)
    require(len(raw) == 432 and len(paired) == 216, 'incomplete panel')
    cells = defaultdict(list)
    for (cpu, scheme, helper, repeat), trial in paired.items():
        require(set(trial) == {0, 1}, 'unpaired measurement')
        loaded = trial[1]
        covered = all(loaded[f'{stage}_progress'] > 0 for stage in ('before', 'subject', 'after'))
        cells[cpu, scheme, helper].append((score(scheme, trial[0], loaded), covered))
    summaries, classes = [], Counter()
    for (cpu, scheme, helper), results in sorted(cells.items()):
        require(len(results) == 6, 'incomplete core median')
        covered = sum(ok for _, ok in results)
        med = {key: median(s[key] for s, _ in results) for key in results[0][0]}
        label = classify(med['idle_reference_score'], med['matched_reference_score']) if covered == 6 else 'incomplete_helper_progress'
        classes[label] += 1
        summaries.append(dict(cpu=cpu, scheme=scheme, helper=helper, covered_trials=covered,
                              classification=label, **{k: float(v) for k, v in med.items()}))
    require(len(summaries) == 36, 'missing core cells')
    result = {'schema_version': 1, 'liboqs_version': version, 'system': platform.uname()._asdict(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'cpu_pairs': pairs, 'prices_WU': PRICES, 'budget_WU': BUDGET, 'reference_checks': REFERENCE,
              'keys_per_bank': 8, 'checks_per_queue': 64, 'clock_units': 'nanoseconds',
              'native_algorithms': dict(zip(SCHEMES, ['Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S'])),
              'method': 'Fresh independent foreground and helper keys. CPU score = floor(budget/price) / reference_checks times loaded subject CPU / mean of the two Falcon CPU readings. Each core cell reports medians across six paired trials. Wall and thread CPU are recorded separately. A cell is classified only if every loaded stage observed helper progress.',
              'scope': 'One host and warm detached checks on random 32-byte messages. The projection omits transaction weight, cache hits and script overhead. Idle means this harness launched no helper. These fresh measurements do not attribute individual archived observations or certify a hardware-wide ceiling.',
              'core_median_classifications': dict(classes), 'core_medians': summaries, 'raw': raw}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, suffix='.tmp', delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(result, f, separators=(',', ':'), allow_nan=False)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(tmp.read_text())['raw'] == raw, 'dataset readback failed')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'execution': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'paired_trials': len(paired), 'core_median_classifications': dict(classes), 'by_subject': {s: dict(Counter(x['classification'] for x in summaries if x['scheme'] == s)) for s in SCHEMES}}, sort_keys=True))


if __name__ == '__main__':
    main()
