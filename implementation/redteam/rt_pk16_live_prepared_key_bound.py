#!/usr/bin/env python3
"""Red-Team RT-PK16 (fixed): peak live prepared ML-DSA-44 key records.

Claim under test (Turn 2158): a verifier that prepares each distinct key at its
first use and releases it after its last use holds at most 16 records in a
32-input transaction.

Bound: at input t, every live key other than the current one needs a use
before t and a use after t, so 1 + 2(L-1) <= n, i.e. L <= floor((n+1)/2).

Turn 2162 failed on wrong reference constants (the expected Bell sum, then an
off-by-one Bell index), not on the enumeration. Here the number of key orders
of length n is the number of set partitions of n positions, B(n), with B(0)=1.

Extension: the worst-case peak an attacker can reach in one transaction,
priced under the frozen v1.2 charges (ML disclosure 3,973 WU, ML reference
3,907 WU). Non-signature transaction weight is ignored, which only raises the
bound, so the result is an upper bound.
"""
import json, sys, time
import z3

T0 = time.time()
RECORD_B = 20548          # Turn 2153 prepared-key bytes per ML-DSA-44 key
ML_REF_WU = 3907          # frozen v1.2 reference charge
ML_DISCLOSE_WU = 3973     # Turn 2141 disclosure charge
BLOCK_WU = 4_000_000
STD_TX_WU = 400_000       # Bitcoin Core MAX_STANDARD_TX_WEIGHT
FROZEN = {"FA": 1471, "FE": 1641, "ML": 3907, "SLH": 28105}

checks = {}

def bell(n):
    row = [1]
    for _ in range(n):
        new = [row[-1]]
        for x in row:
            new.append(new[-1] + x)
        row = new
    return row[0]

def peak(order):
    first, last = {}, {}
    for i, k in enumerate(order):
        first.setdefault(k, i)
        last[k] = i
    best = 0
    for t in range(len(order)):
        live = sum(1 for k in first if first[k] <= t <= last[k])
        best = max(best, live)
    return best

def rgs(n):
    a = [0] * n
    def rec(i, m):
        if i == n:
            yield list(a)
            return
        for v in range(m + 2):
            a[i] = v
            yield from rec(i + 1, max(m, v))
    if n == 0:
        yield []
        return
    yield from rec(1, 0)

def bound(n):
    return (n + 1) // 2

# Bell sanity
checks["B_bell_known"] = [bell(i) for i in range(11)] == [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975]

# Exhaustive n = 1..9
exh = {}
total = 0
for n in range(1, 10):
    cnt, mx = 0, 0
    for o in rgs(n):
        cnt += 1
        p = peak(o)
        if p > mx:
            mx = p
    total += cnt
    exh[n] = {"orders": cnt, "bell": bell(n), "max_peak": mx, "bound": bound(n)}
    checks[f"E_n{n}_orders_eq_bell"] = cnt == bell(n)
    checks[f"E_n{n}_peak_eq_bound"] = mx == bound(n)
bell_sum = sum(bell(n) for n in range(1, 10))
checks["E_total_eq_bell_sum"] = total == bell_sum == 26442

# Witness at n = 32
def witness(n):
    L = bound(n)
    o = list(range(L - 1)) + [L - 1] + list(range(L - 1))
    while len(o) < n:
        o.append(L - 1)
    return o
w = witness(32)
pw = peak(w)
checks["W_len32"] = len(w) == 32
checks["W_peak16"] = pw == 16
checks["W_payload"] = pw * RECORD_B == 328768
wit_all = all(peak(witness(n)) == bound(n) for n in range(1, 65))
checks["W_witness_tight_n1_64"] = wit_all

# Z3 at n = 12 and 13
def z3_peak_ge(n, P):
    s = z3.Solver()
    k = [z3.Int(f"k{t}") for t in range(n)]
    for t in range(n):
        s.add(k[t] >= 0, k[t] < n)
    lives = []
    for t in range(n):
        terms = []
        for j in range(n):
            started = z3.Or([k[a] == j for a in range(t + 1)])
            ends = z3.Or([k[b] == j for b in range(t, n)])
            terms.append(z3.If(z3.And(started, ends), 1, 0))
        lives.append(z3.Sum(terms))
    s.add(z3.Or([lv >= P for lv in lives]))
    return str(s.check())
zres = {
    "n12_peak_ge_6": z3_peak_ge(12, 6),
    "n12_peak_ge_7": z3_peak_ge(12, 7),
    "n13_peak_ge_7": z3_peak_ge(13, 7),
    "n13_peak_ge_8": z3_peak_ge(13, 8),
}
checks["Z_n12_6_sat"] = zres["n12_peak_ge_6"] == "sat"
checks["Z_n12_7_unsat"] = zres["n12_peak_ge_7"] == "unsat"
checks["Z_n13_7_sat"] = zres["n13_peak_ge_7"] == "sat"
checks["Z_n13_8_unsat"] = zres["n13_peak_ge_8"] == "unsat"

# General bound via Z3 (symbolic n, L): 1 + 2(L-1) <= n implies L <= (n+1)//2
n_, L_ = z3.Ints("n L")
s = z3.Solver()
s.add(n_ >= 1, L_ >= 1, 1 + 2 * (L_ - 1) <= n_, 2 * L_ > n_ + 1)
checks["Z_general_bound_unsat"] = str(s.check()) == "unsat"

# Charged-weight worst case per transaction
def max_live(cap):
    # need D >= L disclosed keys and n >= 2L-1 inputs; cheapest is D=L, n=2L-1
    L = 0
    while (L + 1) * ML_DISCLOSE_WU + L * ML_REF_WU <= cap:
        L += 1
    return L
def z3_live(cap, P):
    L, D, n = z3.Ints("L D n")
    s = z3.Solver()
    s.add(L >= P, D >= L, n >= 2 * L - 1, n >= D,
          D * ML_DISCLOSE_WU + (n - D) * ML_REF_WU <= cap)
    return str(s.check())
blk = {}
for name, cap in (("block_4MWU", BLOCK_WU), ("standard_400kWU", STD_TX_WU)):
    L = max_live(cap)
    no_release = cap // ML_DISCLOSE_WU
    blk[name] = {
        "cap_WU": cap,
        "max_live_records": L,
        "inputs_needed": 2 * L - 1,
        "payload_B": L * RECORD_B,
        "no_release_distinct_keys": no_release,
        "no_release_payload_B": no_release * RECORD_B,
        "z3_at_L": z3_live(cap, L),
        "z3_at_L_plus_1": z3_live(cap, L + 1),
    }
    checks[f"C_{name}_tight"] = blk[name]["z3_at_L"] == "sat" and blk[name]["z3_at_L_plus_1"] == "unsat"
checks["C_block_508"] = blk["block_4MWU"]["max_live_records"] == 508
checks["C_std_51"] = blk["standard_400kWU"]["max_live_records"] == 51
checks["F_frozen_ml"] = FROZEN["ML"] == ML_REF_WU

fails = [k for k, v in checks.items() if not v]
verdict = "RTPK16_CONFIRMED_T2158_PEAK_16" if not fails else "RTPK16_FAIL"
out = {
    "gate": "RT-PK16",
    "record_B": RECORD_B,
    "exhaustive": exh,
    "exhaustive_orders_total": total,
    "bell_sum_1_9": bell_sum,
    "witness_32": {"peak": pw, "distinct_keys": len(set(w)), "payload_B": pw * RECORD_B},
    "z3": zres,
    "z3_version": z3.get_version_string(),
    "charged_weight_worst_case": blk,
    "frozen_v1_2": FROZEN,
    "verdict": verdict,
    "findings": [
        "RTPK16-C1: Turn 2158's 16-record peak at n=32 is exact; the Turn 2162 failures came from wrong reference constants, not from the enumeration.",
        "RTPK16-N1 (non-blocking scope note): under frozen v1.2 charges a single 4 MWU transaction can force up to 508 live prepared ML-DSA keys (10,438,384 B); a 400,000 WU standard transaction can force up to 51 (1,047,948 B). Release-after-last-use roughly halves the no-release figures. Verifiers that cache per transaction should budget for these numbers, not for the 32-input example."
    ],
    "scope": "Per-transaction prepared-key payload only; non-signature tx weight ignored (upper bound); allocator overhead, parallel per-block verification and native latency are outside this check.",
    "fails": fails,
    "runtime_s": round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
if fails:
    print(f"FAIL: RT-PK16 | {verdict} | failed {fails}")
    sys.exit(1)
print(f"PASS: RT-PK16 | {verdict} | peak32 {pw} | block {blk['block_4MWU']['max_live_records']} | std {blk['standard_400kWU']['max_live_records']}")
