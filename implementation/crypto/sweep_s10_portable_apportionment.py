"""Check the integer division needed by S10 amount-weighted fee allocation.

Run with python3 implementation/crypto/sweep_s10_portable_apportionment.py.
The C kernel returns floor(carry * value / total) and its exact remainder.
The wallet supplies the authenticated carry, eligible outputs and their total.
Output selection, remainder assignment and receipt verification stay with S10.
"""

import ctypes
import hashlib
import json
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import z3

MAX_MONEY = 21_000_000 * 100_000_000
U64_MAX = (1 << 64) - 1
SEED = 432_010_203

KERNEL = r'''
#include <stddef.h>
#include <stdint.h>

struct share {
    uint64_t carry, value, total, quotient, remainder;
};

/* Inputs and outputs stay in caller storage. The return value is zero on
   success. The caller must discard a batch if any row is invalid. */
int s10_divide(struct share *rows, size_t count)
{
    const uint64_t max_money = UINT64_C(2100000000000000);
    for (size_t i = 0; i < count; ++i) {
        struct share *s = &rows[i];
        if (s->total == 0 || s->total > max_money ||
            s->value > s->total || s->carry > max_money)
            return -1;

        uint64_t q = 0, r = 0;
        /* For each prefix p of carry, maintain p * value = q * total + r.
           Appending a bit adds at most two whole divisors to 2*r + value.
           MAX_MONEY fits in 51 bits. */
        for (uint64_t bit = UINT64_C(1) << 50; bit; bit >>= 1) {
            q += q;
            r += r;
            if (s->carry & bit) r += s->value;
            if (r >= s->total) { r -= s->total; ++q; }
            if (r >= s->total) { r -= s->total; ++q; }
        }
        s->quotient = q;
        s->remainder = r;
    }
    return 0;
}
'''


class Share(ctypes.Structure):
    _fields_ = [(name, ctypes.c_uint64) for name in
                ('carry', 'value', 'total', 'quotient', 'remainder')]


def prove_step():
    # Prove a single prefix extension for all allowed operands. The empty
    # prefix starts with p=q=r=0. The three digit identities establish the
    # quotient/remainder identity for the next prefix by ordinary doubling.
    p, q, r, value, total = z3.Ints('p q r value total')
    bit = z3.Bool('bit')
    pn = 2 * p + z3.If(bit, 1, 0)
    tmp = 2 * r + z3.If(bit, value, 0)
    first = z3.If(tmp >= total, tmp - total, tmp)
    rn = z3.If(first >= total, first - total, first)
    digit = z3.If(tmp >= total, 1, 0) + z3.If(first >= total, 1, 0)
    qn = 2 * q + digit
    solver = z3.Solver()
    solver.add(p >= 0, pn <= MAX_MONEY, q >= 0, q <= p,
               z3.Implies(q == p, r == 0), total > 0, total <= MAX_MONEY,
               value >= 0, value <= total, r >= 0, r < total)
    solver.add(z3.Or(tmp > U64_MAX, qn > U64_MAX, qn > pn,
                     z3.And(qn == pn, rn != 0), rn < 0, rn >= total,
                     *[z3.And(digit == k, tmp != k * total + rn)
                       for k in range(3)]))
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f'prefix invariant failed: {result}')
    return str(result)


def vectors():
    cases = [(carry, value, total) for total in range(1, 33)
             for value in range(total + 1) for carry in range(33)]
    for carry in (0, 1, 8280, 10280, MAX_MONEY - 1, MAX_MONEY):
        amounts = {0, 1, MAX_MONEY - 1, MAX_MONEY}
        if carry:
            for limit in ((1 << 63) - 1, U64_MAX):
                threshold = limit // carry
                amounts.update(a for a in (threshold - 1, threshold, threshold + 1)
                               if 0 <= a <= MAX_MONEY)
        cases.extend((carry, a, MAX_MONEY) for a in sorted(amounts))

    # These groups describe complete eligible output sets. Repeated amounts
    # and indivisible residuals are valid inputs to the division kernel.
    rng = random.Random(SEED)
    groups = []
    for fanout in (1, 2, 8, 32):
        for i in range(48):
            if i % 3 == 0:
                weights = [rng.randint(1, MAX_MONEY // fanout)] * fanout
            else:
                total = rng.randint(fanout, MAX_MONEY)
                cuts = [0, *sorted(rng.sample(range(1, total), fanout - 1)), total]
                weights = [right - left for left, right in zip(cuts, cuts[1:])]
            carry = (8280, 10280, rng.randrange(MAX_MONEY + 1))[i % 3]
            start, total = len(cases), sum(weights)
            cases.extend((carry, value, total) for value in weights)
            groups.append((start, fanout, carry, total))
    return cases, groups


def run_native(divide):
    cases, groups = vectors()
    batch = (Share * len(cases))(*(Share(c, v, d, 0, 0) for c, v, d in cases))
    timings = []
    for _ in range(7):
        start = time.thread_time_ns()
        status = divide(batch, len(batch))
        timings.append(time.thread_time_ns() - start)
        if status:
            raise RuntimeError('C rejected a valid batch')

    wide_products = 0
    for row in batch:
        product = row.carry * row.value
        expected = divmod(product, row.total)
        if (row.quotient, row.remainder) != expected:
            raise AssertionError((row.carry, row.value, row.total, expected))
        wide_products += product > U64_MAX
    for start, count, carry, total in groups:
        group = batch[start:start + count]
        unassigned = carry - sum(row.quotient for row in group)
        if not (0 <= unassigned < count and
                sum(row.remainder for row in group) == unassigned * total):
            raise AssertionError(('group rounding', start))

    invalid = [(0, 0, 0), (0, 2, 1), (MAX_MONEY + 1, 0, 1),
               (0, 0, MAX_MONEY + 1), (U64_MAX, U64_MAX, U64_MAX)]
    for carry, value, total in invalid:
        row = Share(carry, value, total, 0, 0)
        if divide(ctypes.byref(row), 1) == 0:
            raise AssertionError(('invalid input accepted', carry, value, total))

    first_wide = U64_MAX // 10280 + 1
    if not (first_wide <= MAX_MONEY and
            10280 * (first_wide - 1) <= U64_MAX < 10280 * first_wide and
            (10280, first_wide - 1, MAX_MONEY) in cases and
            (10280, first_wide, MAX_MONEY) in cases):
        raise AssertionError('missing fixed-cap width boundary')
    return {'exact_divisions': len(batch), 'products_above_uint64': wide_products,
            'complete_output_sets': len(groups), 'invalid_inputs_refused': len(invalid),
            'first_value_over_uint64_product_at_10280_sat': first_wide,
            'median_host_thread_ns_per_output': round(statistics.median(timings) / len(batch), 2)}


def main():
    proof = prove_step()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 's10.c'
        lib = Path(tmp) / 's10.so'
        src.write_text(KERNEL, encoding='ascii')
        flags = ['-std=c99', '-pedantic-errors', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
        subprocess.run(['cc', *flags, str(src), '-o', str(lib)], check=True)
        native = ctypes.CDLL(str(lib))
        native.s10_divide.argtypes = [ctypes.POINTER(Share), ctypes.c_size_t]
        native.s10_divide.restype = ctypes.c_int
        result = run_native(native.s10_divide)
    result.update(schema='sitoshi/s10-portable-apportionment/1', seed=SEED,
                  prefix_step_counterexample=proof, machine=platform.machine(),
                  z3_version=z3.get_version_string(), compiler_flags=flags,
                  compiler=subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope='Public amount arithmetic on the native host. Wallet receipt authentication, eligible-output selection, final remainder assignment and physical MCU performance require separate evidence.')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
