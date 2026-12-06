"""Certify the smallest MAYO-2 substitution panel and time that exact panel."""
import argparse
import json
import os
import platform
import random
import shutil
import subprocess
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
STOCK_COUNT = 954
TARGET = STOCK_COUNT + 1
ROUNDS = 20

NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <memory>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Digest = std::array<uint8_t, SHA256_DIGEST_LENGTH>;
using Algorithm = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
struct Payment {
    const OQS_SIG* method;
    Bytes pk, signature;
    Digest commitment{}, message{};
};
Payment make_payment(const OQS_SIG* method, int cohort, int index) {
    Payment p{method, Bytes(method->length_public_key), Bytes(method->length_signature)};
    Bytes sk(method->length_secret_key);
    std::string label = "sitoshi/mixed-first-use/" + std::to_string(cohort) + "/" + std::to_string(index);
    check(SHA256(reinterpret_cast<const uint8_t*>(label.data()), label.size(), p.message.data()), "message hash");
    check(OQS_SIG_keypair(method, p.pk.data(), sk.data()) == OQS_SUCCESS, "key generation");
    size_t written = 0;
    auto status = OQS_SIG_sign(method, p.signature.data(), &written, p.message.data(), p.message.size(), sk.data());
    OQS_MEM_cleanse(sk.data(), sk.size());
    check(status == OQS_SUCCESS && written == p.signature.size(), "fixed signature size");
    check(SHA256(p.pk.data(), p.pk.size(), p.commitment.data()), "key commitment");
    return p;
}
void verify(const Payment& p) {
    Digest actual{};
    check(SHA256(p.pk.data(), p.pk.size(), actual.data()) && actual == p.commitment, "key opening");
    check(OQS_SIG_verify(p.method, p.message.data(), p.message.size(), p.signature.data(), p.signature.size(), p.pk.data()) == OQS_SUCCESS, "signature");
}
int64_t thread_ns() {
    timespec t{};
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return static_cast<int64_t>(t.tv_sec) * 1000000000 + t.tv_nsec;
}
int64_t timed(const std::vector<const Payment*>& panel) {
    auto start = thread_ns();
    for (auto p : panel) verify(*p);
    return thread_ns() - start;
}
int main(int argc, char** argv) {
    OQS_init();
    Algorithm ml(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    Algorithm mayo(OQS_SIG_new("MAYO-2"), OQS_SIG_free);
    check(ml && mayo, "required liboqs method unavailable");
    if (argc == 1) {
        std::cout << OQS_version() << ' ' << ml->length_public_key << ' ' << ml->length_signature << ' ' << mayo->length_public_key << ' ' << mayo->length_signature << '\n';
        return 0;
    }
    check(argc == 5, "expected target, substitutions, cohort, rounds");
    int target = std::stoi(argv[1]), substitutions = std::stoi(argv[2]);
    int cohort = std::stoi(argv[3]), rounds = std::stoi(argv[4]);
    check(target >= 2 && substitutions > 0 && substitutions <= target, "panel size");
    std::vector<Payment> stock, replacements;
    for (int i = 0; i < target; ++i) stock.push_back(make_payment(ml.get(), cohort, i));
    for (int i = 0; i < substitutions; ++i) replacements.push_back(make_payment(mayo.get(), cohort, i));
    for (const auto& p : stock) verify(p);
    for (const auto& p : replacements) verify(p);
    std::vector<int> order(target);
    std::iota(order.begin(), order.end(), 0);
    std::mt19937 rng(158100u + cohort);
    for (int r = 0; r < rounds; ++r) {
        std::shuffle(order.begin(), order.end(), rng);
        std::vector<const Payment*> baseline, mixed;
        for (int i : order) {
            if (i < target - 1) baseline.push_back(&stock[i]);
            mixed.push_back(i < substitutions ? &replacements[i] : &stock[i]);
        }
        check(baseline.size() + 1 == mixed.size() && mixed.size() == static_cast<size_t>(target), "panel construction");
        int64_t a, b;
        bool stock_first = (r + cohort) % 2 == 0;
        if (stock_first) { a = timed(baseline); b = timed(mixed); }
        else { b = timed(mixed); a = timed(baseline); }
        std::cout << a << ' ' << b << '\n';
    }
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact_size(n):
    return 1 if n < 253 else 3 if n <= 65535 else 5 if n <= 0xffffffff else 9


def payment_weight(pk, sig):
    # One 41-byte stripped input, one 43-byte output, version, counts and locktime.
    stripped = 4 + 1 + 41 + 1 + 43 + 4
    items = (sig, pk, 35, 33)  # signature, disclosed key, script, control block
    witness = 2 + compact_size(len(items)) + sum(compact_size(n) + n for n in items)
    return 4 * stripped + witness


def boundary(stock, mayo):
    budget = STOCK_COUNT * stock
    k = z3.Int('mayo_substitutions')
    cost = (TARGET - k) * stock + k * mayo
    solver = z3.Solver()
    solver.add(k >= 0, k <= TARGET, cost <= budget)
    result = solver.check()
    require(result in (z3.sat, z3.unsat), 'undecided weight query')
    if result == z3.unsat:
        require(TARGET * min(stock, mayo) > budget, 'independent infeasibility check')
        return {'weight_feasible': False, 'budget_WU': budget, 'existence': 'unsat'}
    delta = stock - mayo
    minimum = (stock + delta - 1) // delta
    for clause, expected in ((k == minimum, z3.sat), (k < minimum, z3.unsat)):
        solver.push()
        solver.add(clause)
        require(solver.check() == expected, 'minimal substitution certificate')
        solver.pop()
    mixed = TARGET * stock - minimum * delta
    require(mixed <= budget < mixed + delta, 'adjacent integer boundary')
    return {'weight_feasible': True, 'budget_WU': budget, 'substitutions': minimum,
            'mixed_WU': mixed, 'one_fewer_WU': mixed + delta,
            'at_minimum': 'sat', 'below_minimum': 'unsat'}


def record(report, directory):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-editor: mixed-first-extra-payment-v1'
    if marker.encode() in original:
        return 'existing observation retained'
    bound = report['boundary']
    lines = [marker, '== Mixed first-use payments at the 955-payment boundary', '',
             f"The comparison fixes the payment-weight budget at {bound['budget_WU']} WU, the serialized weight of 954 stock ML-DSA-44 payments in this template. Each payment has one input, one output, a 35-byte script and a 33-byte control block. Block overhead is common to the two panels. The MAYO-2 row is experimental.", '']
    if bound['weight_feasible']:
        lines += [f"Of 955 payments, at least {bound['substitutions']} must use MAYO-2 to fit. That mix weighs {bound['mixed_WU']} WU. One fewer substitution weighs {bound['one_fewer_WU']} WU. Z3 certified both sides of the boundary.", '']
        counts = [c['over_budget'] for c in report['cohorts']]
        lines += [f'On two fresh-key cohorts, {counts[0]} of 20 and {counts[1]} of 20 timing pairs exceeded 1.2 times the stock panel CPU time. Each timed payment hashes its disclosed key and verifies one signature with the public liboqs API. This measures one host and workload. Portable consensus pricing and full block validation remain open.']
    else:
        lines += ['Z3 excluded every mix of 955 payments under this weight budget.']
    lines += ['', 'Turn 1571 separately measured all 20 holdout pairs above the CPU budget when all 955 payments used MAYO-2. The adopted ML-DSA-44 row remains the stock reference. The R6.29 pricing and Annex P relay vetoes remain open.']
    candidate = original + ('\n\n' + '\n'.join(lines) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(draft, staged)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(directory / 'private-draft-check.pdf')], check=True)
        require(draft.read_bytes() == original, 'working draft changed during typesetting')
        os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return 'working draft updated and privately typeset'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        src, binary = directory / 'mixed.cpp', directory / 'mixed'
        src.write_text(NATIVE)
        flags = ['-std=c++17', '-O3']
        subprocess.run(['g++', *flags, str(src), '-loqs', '-lcrypto', '-pthread', '-o', str(binary)], check=True)
        version, *sizes = subprocess.check_output([str(binary)], text=True).split()
        ml_pk, ml_sig, mayo_pk, mayo_sig = map(int, sizes)
        require((ml_pk, ml_sig) == (1312, 2420), 'stock reference widths')
        stock, mayo = payment_weight(ml_pk, ml_sig), payment_weight(mayo_pk, mayo_sig)
        require(stock - 4 * (94 - 41) - 2 == 3973, 'R6.8 first-disclosure input weight')
        bound = boundary(stock, mayo)
        require(bound['budget_WU'] < 4000000, 'payment budget exceeds full block ceiling')
        report = {'liboqs': version, 'z3': z3.get_version_string(), 'cpu': cpu,
                  'machine': platform.machine(), 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                  'widths_pk_sig_B': {'ML-DSA-44': [ml_pk, ml_sig], 'MAYO-2': [mayo_pk, mayo_sig]},
                  'payment_WU': {'ML-DSA-44': stock, 'MAYO-2': mayo}, 'boundary': bound, 'cohorts': []}
        if bound['weight_feasible']:
            for cohort in range(2):
                raw = subprocess.check_output([str(binary), str(TARGET), str(bound['substitutions']), str(cohort), str(ROUNDS)], text=True)
                pairs = [list(map(int, line.split())) for line in raw.splitlines()]
                require(len(pairs) == ROUNDS and all(len(p) == 2 and min(p) > 0 for p in pairs), 'incomplete timing panel')
                report['cohorts'].append({'cohort': cohort, 'paired_stock_mixed_thread_ns': pairs,
                    'stock_first_rounds_zero_based': list(range(cohort, ROUNDS, 2)),
                    'over_budget': sum(5 * b > 6 * a for a, b in pairs), 'max_ratio': max(b / a for a, b in pairs)})
        report['scope'] = 'Serialized payment template and warm key-hash plus public-API verification on one core. The weight budget excludes common block overhead. Timing covers precomputed message digests.'
        if args.record:
            report['archive'] = record(report, directory)
        print(json.dumps({'status': 'PASS', **report}))


if __name__ == '__main__':
    main()
