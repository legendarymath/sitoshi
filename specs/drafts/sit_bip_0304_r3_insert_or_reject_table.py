#!/usr/bin/env python3
'''SIT-BIP-0304 R3: insert-or-reject typed disclosure table for FE-1 (tapleaf 0xc4).

Second retry of the Turn 1106 R3 submission. The first retry reverted with empty output
because the submitted file was cut off mid-statement (SyntaxError before any print).
This file is complete, prints a stage line before each step, links no liboqs, generates
no keys and runs in seconds.

Normative text (amends R2 FE-1.4)
  FE-1.4.2' Insert-or-reject. A disclosure is verified first (R6.7 for 0xc2, FE-1.2 for
            0xc4). Inserting it into D under (leaf_version, commitment) must create a new
            slot; if the slot exists the transaction is invalid. Keeping the first entry
            and continuing is forbidden: for 0xc2 it accepts transactions every R6.7 node
            rejects (a hard fork).
  FE-1.4.6  A 0xc4 slot holds the 512 evaluations E as 16-bit integers (1,024 bytes),
            never the packed 897-byte key; a 0xc4 reference verifies in the evaluation
            domain (FE-1.4.4) and never rebuilds the key.
  FE-1.4.5  Charge unchanged: max(weight, 1,446 WU) per 0xc4 reference.

Checks
  1. A C++11 table implements R3 (typed insert-or-reject), a keep-first control (typed,
     failed insert ignored; Turn 1110 duplicate_preserved_first) and an untyped control.
     All 1-3 input transactions over a 32-symbol alphabet plus 120,000 random 4- and
     5-input transactions are compared with a Python mirror and with the 0xc2-only rule
     of an unupgraded node.
  2. Thread-CPU timing of insert, duplicate insert and lookup on one pinned core.
  3. Z3 worst block at 1,446 WU from the Turn 1110 eval_build_lookup receipt plus the
     measured insert (per disclosure) and lookup (per reference) costs, worst pass.

Scope: abstract signature outcomes; no Falcon arithmetic, witness parsing or block
replay. Turn 1110 ratios are copied from its RunPod receipt, not re-measured.
'''
import hashlib
import itertools
import json
import os
import random
import statistics
import subprocess
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T1110 = ROOT / 'implementation' / 'consensus' / 'fe1_reference_table_cost.cpp'
T1109 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_eval_reference_closure_audit.py'
R2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r2_typed_reference_namespace.py'

C2, C4 = 0, 1
DISC, REF = 0, 1
OK, REDUNDANT, DISC_INVALID, MISSING, BAD_SIG = range(5)
REASON = ('accept', 'redundant_disclosure', 'invalid_disclosure', 'missing_disclosure', 'bad_signature')
MODES = ('r3_insert_or_reject', 'keep_first_control', 'untyped_control')
COMMITS = ('A_key_id', 'A_K_E', 'B_key_id', 'B_K_E')
SEED = 1113
RANDOM_TX = ((4, 60000), (5, 60000))
BENCH_KEYS, BENCH_PASSES = 256, 12

# Block model (R6.5 / R6.21 constants, as used by the Turn 1109 audit)
BLOCK_WU, FLOOR_WU, H_FALCON = 4000000, 1446, 2306
FD1_WU, W_FE_MIN = 1780, 1483
R_FE = F(9632, 10000)
R_FD1 = (F('37813.6328125') + F('1570.4453125')) / F('37813.6328125')
# Turn 1110 RunPod receipt (final fixture printed)
T1110_STOCK_NS = F('37871.18164')
T1110_EVAL_BUILD_LOOKUP_MEDIAN = F('0.4718288102')
T1110_EVAL_BUILD_LOOKUP_MAX = F('0.5871987929')

NATIVE = r'''
#include <time.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
typedef std::array<uint16_t, 512> Evals;

class DisclosureTable {
 public:
  explicit DisclosureTable(bool typed) : typed_(typed) {}
  bool insert(int ver, const uint8_t* c, const Evals& e) {
    return slots_.emplace(key(ver, c), e).second;
  }
  const Evals* find(int ver, const uint8_t* c) const {
    std::unordered_map<std::string, Evals>::const_iterator it = slots_.find(key(ver, c));
    return it == slots_.end() ? 0 : &it->second;
  }
 private:
  std::string key(int ver, const uint8_t* c) const {
    std::string k;
    k.reserve(33);
    if (typed_) k.push_back(static_cast<char>(ver == 0 ? 0xc2 : 0xc4));
    k.append(reinterpret_cast<const char*>(c), 32);
    return k;
  }
  bool typed_;
  std::unordered_map<std::string, Evals> slots_;
};

uint8_t COMMIT[4][32];
Evals EV;

void fail(const char* why) {
  std::fprintf(stderr, "FAIL: %s\n", why);
  std::exit(2);
}

// mode 0: R3 typed insert-or-reject; 1: typed keep-first; 2: untyped insert-or-reject
int validate(const uint8_t* tx, int len, int mode) {
  DisclosureTable d(mode != 2);
  for (int i = 0; i < len; ++i) {
    const int s = tx[i], ver = s & 1, kind = (s >> 1) & 1, com = (s >> 2) & 3, ok = (s >> 4) & 1;
    const uint8_t* c = COMMIT[com];
    if (kind == 0) {
      if (!(ok && (com & 1) == ver)) return 2;
      if (!d.insert(ver, c, EV) && mode != 1) return 1;
    } else {
      if (!d.find(ver, c)) return 3;
      if (!ok) return 4;
    }
  }
  return 0;
}

long long now_ns() {
  timespec ts;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
  return static_cast<long long>(ts.tv_sec) * 1000000000LL + ts.tv_nsec;
}

int run_validate(const char* in_path, const char* out_path) {
  FILE* f = std::fopen(in_path, "rb");
  if (!f) fail("open input");
  std::vector<uint8_t> buf;
  uint8_t tmp[65536];
  size_t n;
  while ((n = std::fread(tmp, 1, sizeof tmp, f)) > 0) buf.insert(buf.end(), tmp, tmp + n);
  std::fclose(f);
  std::vector<uint8_t> out;
  size_t p = 0;
  while (p < buf.size()) {
    const int len = buf[p++];
    if (len < 1 || p + len > buf.size()) fail("framing");
    for (int mode = 0; mode < 3; ++mode) out.push_back(static_cast<uint8_t>(validate(&buf[p], len, mode)));
    p += len;
  }
  FILE* g = std::fopen(out_path, "wb");
  if (!g) fail("open output");
  if (std::fwrite(out.data(), 1, out.size(), g) != out.size()) fail("write");
  std::fclose(g);
  return 0;
}

void series(const char* name, const std::vector<long long>& v) {
  std::printf("%s", name);
  for (size_t i = 0; i < v.size(); ++i) std::printf(" %lld", v[i]);
  std::printf("\n");
}

int run_bench() {
  const int K = 256, PASSES = 12;
  std::mt19937_64 rng(1113);
  std::vector<std::array<uint8_t, 32> > com(K);
  std::vector<Evals> ev(K);
  for (int k = 0; k < K; ++k) {
    for (int j = 0; j < 32; ++j) com[k][j] = static_cast<uint8_t>(rng());
    for (int j = 0; j < 512; ++j) ev[k][j] = static_cast<uint16_t>(rng() % 12289);
  }
  std::vector<long long> ins, dup, look;
  unsigned long long sink = 0;
  for (int p = 0; p < PASSES; ++p) {
    DisclosureTable d(true);
    const long long t0 = now_ns();
    for (int k = 0; k < K; ++k) if (!d.insert(1, com[k].data(), ev[k])) fail("fresh insert");
    const long long t1 = now_ns();
    for (int k = 0; k < K; ++k) if (d.insert(1, com[k].data(), ev[k])) fail("duplicate accepted");
    const long long t2 = now_ns();
    for (int k = 0; k < K; ++k) {
      const Evals* e = d.find(1, com[k].data());
      if (!e) fail("lookup");
      sink += (*e)[k & 511];
    }
    const long long t3 = now_ns();
    for (int k = 0; k < K; ++k) {
      if (d.find(0, com[k].data())) fail("cross-version hit");
      if (std::memcmp(d.find(1, com[k].data())->data(), ev[k].data(), 1024) != 0) fail("first entry changed");
    }
    ins.push_back(t1 - t0);
    dup.push_back(t2 - t1);
    look.push_back(t3 - t2);
  }
  std::printf("keys %d\npasses %d\n", K, PASSES);
  series("insert", ins);
  series("duplicate", dup);
  series("lookup", look);
  std::printf("sink %llu\n", sink);
  return 0;
}
}  // namespace

int main(int argc, char** argv) {
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 32; ++j) COMMIT[i][j] = static_cast<uint8_t>(i * 37 + j * 11 + 1);
  for (int j = 0; j < 512; ++j) EV[j] = static_cast<uint16_t>(j);
  if (argc == 4 && std::strcmp(argv[1], "validate") == 0) return run_validate(argv[2], argv[3]);
  if (argc == 2 && std::strcmp(argv[1], "bench") == 0) return run_bench();
  fail("usage");
  return 2;
}
'''


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def stage(msg, t0):
    print('[%7.2fs] %s' % (time.monotonic() - t0, msg), flush=True)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def decode(s):
    return s & 1, (s >> 1) & 1, (s >> 2) & 3, (s >> 4) & 1


def disc_ok(ver, com, ok):
    # key_id commitments (even index) open only under 0xc2; K_E (odd) only under 0xc4
    return bool(ok) and (com & 1) == ver


def describe(s):
    ver, kind, com, ok = decode(s)
    return '%s_%s_%s_%s' % ('c2' if ver == C2 else 'c4', 'disc' if kind == DISC else 'ref',
                            COMMITS[com], 'ok' if ok else 'bad')


def mirror(tx, mode):
    D = set()
    for s in tx:
        ver, kind, com, ok = decode(s)
        slot = com if mode == 2 else (ver, com)
        if kind == DISC:
            if not disc_ok(ver, com, ok):
                return DISC_INVALID
            if slot in D:
                if mode == 1:
                    continue
                return REDUNDANT
            D.add(slot)
        else:
            if slot not in D:
                return MISSING
            if not ok:
                return BAD_SIG
    return OK


def old_node(tx):
    '''0xc2-only node: 0xc4 inputs are unknown leaf versions and are skipped (BIP-341).'''
    D = set()
    for s in tx:
        ver, kind, com, ok = decode(s)
        if ver == C4:
            continue
        if kind == DISC:
            if not disc_ok(ver, com, ok):
                return DISC_INVALID
            if com in D:
                return REDUNDANT
            D.add(com)
        else:
            if com not in D:
                return MISSING
            if not ok:
                return BAD_SIG
    return OK


def has_dup(tx, ver_want):
    seen = set()
    for s in tx:
        ver, kind, com, _ = decode(s)
        if kind == DISC and ver == ver_want:
            if com in seen:
                return True
            seen.add(com)
    return False


def has_orphan_c4_ref(tx):
    seen = set()
    for s in tx:
        ver, kind, com, _ = decode(s)
        if ver != C4:
            continue
        if kind == DISC:
            seen.add(com)
        elif com not in seen:
            return True
    return False


def corpus():
    txs = []
    for L in (1, 2, 3):
        txs.extend(bytes(t) for t in itertools.product(range(32), repeat=L))
    rng = random.Random(SEED)
    for L, n in RANDOM_TX:
        for _ in range(n):
            txs.append(bytes(rng.randrange(32) for _ in range(L)))
    return txs


def qr(x):
    return z3.Q(x.numerator, x.denominator)


def worst_block(r_ref, r_fe):
    o = z3.Optimize()
    a, b, c, d = z3.Ints('n_fd1 n_fe_disc n_other_falcon n_c4_ref')
    o.add(a >= 0, b >= 0, c >= 0, d >= 0,
          FD1_WU * a + W_FE_MIN * b + FLOOR_WU * (c + d) <= BLOCK_WU,
          z3.Implies(d > 0, b > 0))
    cpu = z3.ToReal(a) * qr(R_FD1) + z3.ToReal(b) * qr(r_fe) + z3.ToReal(c) + z3.ToReal(d) * qr(r_ref)
    o.maximize(cpu)
    require(o.check() == z3.sat, 'z3 optimizer')
    m = o.model()
    v = m.eval(cpu)
    return F(v.numerator_as_long(), v.denominator_as_long()), {str(x): m[x].as_long() for x in (a, b, c, d)}


def main():
    t0 = time.monotonic()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    budget = F(12, 10) * H_FALCON
    require(-(-BLOCK_WU * 5 // (6 * H_FALCON)) == FLOOR_WU, 'R6.5 Falcon floor')
    stage('pinned to cpu %d; building corpus' % cpu, t0)

    txs = corpus()
    stage('corpus %d transactions; compiling native table' % len(txs), t0)
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'table.cpp', Path(tmp) / 'table'
        src.write_text(NATIVE)
        subprocess.run(['g++', '-O2', '-std=c++11', str(src), '-o', str(exe)], check=True, timeout=90)
        blob = bytearray()
        for tx in txs:
            blob.append(len(tx))
            blob.extend(tx)
        inp, outp = Path(tmp) / 'txs.bin', Path(tmp) / 'verdicts.bin'
        inp.write_bytes(bytes(blob))
        stage('native validate', t0)
        subprocess.run([str(exe), 'validate', str(inp), str(outp)], check=True, timeout=60)
        verdicts = outp.read_bytes()
        stage('native bench', t0)
        bench_out = subprocess.run([str(exe), 'bench'], check=True, timeout=60,
                                   stdout=subprocess.PIPE).stdout.decode()
    require(len(verdicts) == 3 * len(txs), 'verdict count')
    stage('comparing native verdicts with mirror and 0xc2-only node', t0)

    stats = {n: {'accepted': 0, 'soft_fork_violations': 0, 'native_vs_mirror_disagreements': 0,
                 'verdicts': {r: 0 for r in REASON}} for n in MODES}
    witness = {}
    old_accepted = 0
    keep_first_violations_all_dup_c2 = True
    r3_orphan, r3_dup = 0, 0
    for i, tx in enumerate(txs):
        o = old_node(tx) == OK
        old_accepted += int(o)
        for m, name in enumerate(MODES):
            v = verdicts[3 * i + m]
            st = stats[name]
            st['native_vs_mirror_disagreements'] += int(v != mirror(tx, m))
            st['verdicts'][REASON[v]] += 1
            if v == OK:
                st['accepted'] += 1
                if not o:
                    st['soft_fork_violations'] += 1
                    witness.setdefault(name, [describe(s) for s in tx])
                    if m == 1 and not has_dup(tx, C2):
                        keep_first_violations_all_dup_c2 = False
        if verdicts[3 * i] == OK:
            r3_orphan += int(has_orphan_c4_ref(tx))
            r3_dup += int(has_dup(tx, C2) or has_dup(tx, C4))

    for name in MODES:
        require(stats[name]['native_vs_mirror_disagreements'] == 0, 'native vs mirror: ' + name)
    require(stats['r3_insert_or_reject']['soft_fork_violations'] == 0,
            'R3 accepted a transaction an 0xc2-only node rejects: ' + json.dumps(witness.get('r3_insert_or_reject')))
    require(stats['keep_first_control']['soft_fork_violations'] > 0, 'keep-first control should break inclusion')
    require(stats['untyped_control']['soft_fork_violations'] > 0, 'untyped control should break inclusion')
    require(keep_first_violations_all_dup_c2, 'keep-first violations not all duplicate 0xc2 disclosures')
    require(r3_orphan == 0, 'R3 accepted an 0xc4 reference without a prior 0xc4 disclosure')
    require(r3_dup == 0, 'R3 accepted a duplicate disclosure')
    stage('table semantics pass; parsing bench', t0)

    bench = {}
    for line in bench_out.split():
        pass
    for line in bench_out.splitlines():
        parts = line.split()
        if parts:
            bench[parts[0]] = [int(x) for x in parts[1:]]
    require(bench.get('keys') == [BENCH_KEYS] and bench.get('passes') == [BENCH_PASSES], 'bench header')
    for n in ('insert', 'duplicate', 'lookup'):
        require(len(bench.get(n, [])) == BENCH_PASSES and min(bench[n]) > 0, 'bench series ' + n)
    K = BENCH_KEYS
    per = {n: {'median_ns': round(statistics.median(bench[n]) / K, 2), 'max_ns': round(max(bench[n]) / K, 2)}
           for n in ('insert', 'duplicate', 'lookup')}
    ins_ratio = F(max(bench['insert']), K) / T1110_STOCK_NS
    look_ratio = F(max(bench['lookup']), K) / T1110_STOCK_NS
    r_fe3 = R_FE + ins_ratio
    r_ref = T1110_EVAL_BUILD_LOOKUP_MAX + look_ratio
    r_ref_median = T1110_EVAL_BUILD_LOOKUP_MEDIAN + F(int(statistics.median(bench['lookup'])), K) / T1110_STOCK_NS

    stage('z3 worst block', t0)
    val, argmax = worst_block(r_ref, r_fe3)
    n_ref = (BLOCK_WU - W_FE_MIN) // FLOOR_WU
    lb = max(F(BLOCK_WU // FLOOR_WU), r_fe3 + n_ref * r_ref)
    require(val >= lb, 'z3 below closed-form lower bound')
    break_even = (budget - r_fe3) / n_ref
    over = val > budget
    require(not over, 'worst block %.3f exceeds 1.2x budget %.1f' % (float(val), float(budget)))

    out = {
        'spec': "SIT-BIP-0304 R3: FE-1.4.2' insert-or-reject, FE-1.4.6 evaluation slots, FE-1.4.5 charge",
        'inputs_sha256': {p.name: sha(p) for p in (T1110, T1109, R2)},
        'corpus': {'transactions': len(txs), 'exhaustive_lengths': [1, 2, 3],
                   'random': {str(L): n for L, n in RANDOM_TX}, 'seed': SEED},
        'old_node_accepted': old_accepted,
        'modes': stats,
        'violation_witness': witness,
        'r3_accepted_orphan_c4_refs': r3_orphan,
        'r3_accepted_duplicates': r3_dup,
        'native_timing_ns_per_key': per,
        'block': {
            'r_fe_with_insert': round(float(r_fe3), 6),
            'insert_ratio_worst_pass': round(float(ins_ratio), 6),
            'r_ref_worst': round(float(r_ref), 6),
            'r_ref_median': round(float(r_ref_median), 6),
            'lookup_ratio_worst_pass': round(float(look_ratio), 6),
            'z3_max_cpu_stock_checks': round(float(val), 3),
            'closed_form_lower_bound': round(float(lb), 3),
            'budget_checks_1p2x': float(budget),
            'over_1p2x': over,
            'r_ref_break_even_approx': round(float(break_even), 6),
            'argmax': argmax,
        },
        'blockers': {
            'B5_table': 'closed: typed insert-or-reject matches mirror on all transactions, never accepts what a 0xc2-only node rejects; keep-first and untyped controls both break inclusion',
            'B4_charge': 'closed at 1,446 WU: worst block within 1.2x budget with measured insert and lookup added',
        },
        'elapsed_s': round(time.monotonic() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True), flush=True)
    print('PASS: R3 insert-or-reject table; worst block %.3f <= %.1f stock checks' % (float(val), float(budget)), flush=True)


if __name__ == '__main__':
    main()
