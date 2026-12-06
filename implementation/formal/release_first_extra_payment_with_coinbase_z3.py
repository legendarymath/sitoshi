import hashlib
import json
import os
import platform
import shutil
import subprocess
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIMIT = 4_000_000
ML = 4187
MAYO = 3620
BEGIN = '// BEGIN release-first-extra-payment-with-coinbase'
END = '// END release-first-extra-payment-with-coinbase'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def field(data):
    return compact(len(data)) + data


def framing(payments, extra_nonce=b''):
    # BIP34 height 900000, one P2TR payout, one BIP141 commitment.
    # The placeholder witness root affects content only. This measures serialization.
    height = bytes.fromhex('03a0bb0d')
    script_sig = height + extra_nonce
    require(len(script_sig) <= 100, 'coinbase scriptSig length')
    txin = bytes(32) + bytes.fromhex('ffffffff') + field(script_sig) + bytes.fromhex('ffffffff')
    reserved = bytes(32)
    commitment = hashlib.sha256(hashlib.sha256(bytes(32) + reserved).digest()).digest()
    payout = (1).to_bytes(8, 'little') + field(b'\x51\x20' + bytes(32))
    witness_output = bytes(8) + field(bytes.fromhex('6a24aa21a9ed') + commitment)
    body = compact(1) + txin + compact(2) + payout + witness_output
    version = (2).to_bytes(4, 'little')
    stripped = version + body + bytes(4)
    total = version + b'\x00\x01' + body + compact(1) + field(reserved) + bytes(4)
    common = bytes(80) + compact(payments + 1)
    return 4 * len(common) + 3 * len(stripped) + len(total)


def result(*constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    return str(solver.check())


def boundary(reserve=0):
    # A reserve is a minimum total miner allowance, inclusive of actual framing.
    n = z3.Int('payments')
    k = z3.Int('mayo_payments')
    # At the measured payment weights even an all-MAYO block is below 65,535 txs.
    require(LIMIT // min(ML, MAYO) + 1 < 65536, 'unexpected CompactSize regime')
    small = max(reserve, framing(1))
    large = max(reserve, framing(252))
    overhead = z3.If(n + 1 < 253, small, large)
    stock = max(i for i in range(LIMIT // ML + 1) if i * ML + max(reserve, framing(i)) <= LIMIT)
    target = stock + 1
    cost = overhead + (n - k) * ML + k * MAYO
    admissible = [n >= 0, k >= 0, k <= n, cost <= LIMIT]
    common = max(reserve, framing(target))
    substitutions = max(0, (common + target * ML - LIMIT + ML - MAYO - 1) // (ML - MAYO))
    checks = {
        'stock_attainable': result(*admissible, n == stock, k == 0),
        'larger_stock': result(*admissible, n > stock, k == 0),
        'first_mix_attainable': result(*admissible, n == target, k == substitutions),
        'fewer_substitutions': result(*admissible, n == target, k < substitutions),
    }
    require(list(checks.values()) == ['sat', 'unsat', 'sat', 'unsat'], checks)
    return {'minimum_total_allowance_WU': reserve, 'stock': stock, 'target': target,
            'mayo': substitutions, 'applied_overhead_WU': common,
            'stock_WU': stock * ML + max(reserve, framing(stock)),
            'mixed_WU': common + (target - substitutions) * ML + substitutions * MAYO,
            'z3': checks}


NATIVE = r'''#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    OQS_SIG *scheme;
    unsigned char *key, *sig, digest[32], msg[32];
    size_t sig_len;
} Payment;

static void check(int ok, const char *where) {
    if (!ok) { fprintf(stderr, "failed at %s\n", where); exit(1); }
}
static void *allocate(size_t n) {
    void *p = calloc(1, n);
    check(p != NULL, "allocation");
    return p;
}
static Payment make_payment(OQS_SIG *scheme, int index) {
    Payment p = {0};
    p.scheme = scheme;
    p.key = allocate(scheme->length_public_key);
    p.sig = allocate(scheme->length_signature);
    unsigned char *secret = allocate(scheme->length_secret_key);
    for (int j = 0; j < 4; ++j) p.msg[j] = (unsigned char)((uint32_t)index >> (8*j));
    check(OQS_SIG_keypair(scheme, p.key, secret) == OQS_SUCCESS, "keypair");
    check(OQS_SIG_sign(scheme, p.sig, &p.sig_len, p.msg, sizeof(p.msg), secret) == OQS_SUCCESS, "sign");
    check(p.sig_len == scheme->length_signature, "fixed-length payment row");
    check(SHA256(p.key, scheme->length_public_key, p.digest) != NULL, "key commitment");
    OQS_MEM_secure_free(secret, scheme->length_secret_key);
    return p;
}
static uint64_t now(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread timer");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
static uint64_t timed(Payment **panel, int count) {
    unsigned char digest[32];
    uint64_t start = now();
    for (int i = 0; i < count; ++i) {
        Payment *p = panel[i];
        check(SHA256(p->key, p->scheme->length_public_key, digest) != NULL, "key hash");
        check(memcmp(p->digest, digest, sizeof(digest)) == 0, "committed key match");
        check(OQS_SIG_verify(p->scheme, p->msg, sizeof(p->msg), p->sig, p->sig_len, p->key) == OQS_SUCCESS, "verify");
    }
    return now() - start;
}
static void discard(Payment *p) { free(p->sig); free(p->key); }
int main(int argc, char **argv) {
    check(argc == 5, "args");
    int stock_n = atoi(argv[1]), n = atoi(argv[2]), k = atoi(argv[3]), cohort = atoi(argv[4]);
    check(n == stock_n + 1 && k >= 1 && k <= n && n <= 2000, "panel bounds");
    OQS_init();
    OQS_SIG *ml = OQS_SIG_new("ML-DSA-44"), *mayo = OQS_SIG_new("MAYO-2");
    check(ml && mayo, "signature schemes");
    printf("version %s\n", OQS_version());
    printf("fields %zu %zu %zu %zu\n", ml->length_public_key, ml->length_signature, mayo->length_public_key, mayo->length_signature);
    Payment *stock = allocate(stock_n * sizeof(*stock)), *alternates = allocate(k * sizeof(*alternates));
    Payment **base = allocate(stock_n * sizeof(*base)), **mix = allocate(n * sizeof(*mix));
    for (int i = 0; i < stock_n; ++i) { stock[i] = make_payment(ml, i); base[i] = &stock[i]; }
    int used = 0;
    for (int i = 0; i < n; ++i) {
        if ((i+1)*k/n != i*k/n) { alternates[used] = make_payment(mayo, i); mix[i] = &alternates[used++]; }
        else { check(i < stock_n, "common stock index"); mix[i] = base[i]; }
    }
    check(used == k, "mix count");
    timed(base, stock_n); timed(mix, n);
    for (int r = 0; r < 20; ++r) {
        uint64_t a, b;
        int stock_first = ((r + cohort) % 2 == 0);
        if (stock_first) { a = timed(base, stock_n); b = timed(mix, n); }
        else { b = timed(mix, n); a = timed(base, stock_n); }
        printf("pair %d %d %llu %llu\n", r, stock_first, (unsigned long long)a, (unsigned long long)b);
    }
    for (int i = 0; i < stock_n; ++i) discard(&stock[i]);
    for (int i = 0; i < k; ++i) discard(&alternates[i]);
    free(stock); free(alternates); free(base); free(mix);
    OQS_SIG_free(ml); OQS_SIG_free(mayo); OQS_destroy();
    return 0;
}
'''


def measure(folder, row):
    source = folder / 'panel.c'
    binary = folder / 'panel'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-O3', '-std=c11', str(source), '-loqs', '-lcrypto', '-pthread', '-o', str(binary)], check=True)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = []
    for cohort in range(2):
        cmd = [str(binary), *map(str, [row['stock'], row['target'], row['mayo'], cohort])]
        lines = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.splitlines()
        version, = [line.split(maxsplit=1)[1] for line in lines if line.startswith('version ')]
        fields, = [list(map(int, line.split()[1:])) for line in lines if line.startswith('fields ')]
        # Turn 1585 supplies the stock transaction envelope. Independently recover
        # the MAYO weight by replacing both length-prefixed PQ fields in that envelope.
        encoded = [size + len(compact(size)) for size in fields]
        require(fields[:2] == [1312, 2420] and ML - sum(encoded[:2]) + sum(encoded[2:]) == MAYO, fields)
        pairs = [list(map(int, line.split()[1:])) for line in lines if line.startswith('pair ')]
        require(len(pairs) == 20, 'incomplete holdout')
        for r, (index, stock_first, stock_ns, mix_ns) in enumerate(pairs):
            require(index == r and stock_first == int((r + cohort) % 2 == 0) and min(stock_ns, mix_ns) > 0, 'incomplete pair')
        panels.append({'cohort': cohort, 'liboqs': version, 'key_sig_lengths': fields,
                       'round_stock_first_stock_ns_mix_ns': pairs,
                       'over_1p2': sum(5*b > 6*a for _, _, a, b in pairs),
                       'max_ratio': max(b/a for _, _, a, b in pairs)})
    return {'cpu': cpu, 'arch': platform.machine(), 'cohorts': panels}


def update_archive(folder, rows, timings):
    actual, reserved = rows
    over = sum(p['over_1p2'] for p in timings['cohorts'])
    peak = max(p['max_ratio'] for p in timings['cohorts'])
    section = '\n'.join([BEGIN, '== The first extra payment with the coinbase included', '',
        f"Turn 1585 allowed 3,994,398 WU for the payment panel. Eight MAYO-2 substitutions bought the 955th payment at that budget. Using the full block limit changes the baseline. At height 900,000 our fixture has one Taproot payout, a witness commitment, and no extra nonce. Its header, transaction count and coinbase use {actual['applied_overhead_WU']:,} WU. The remaining weight fits {actual['stock']} independent stock ML-DSA-44 payments at 4,187 WU each, leaving {LIMIT-actual['stock_WU']:,} WU.", '',
        f"For {actual['target']} payments, Z3 found a minimum of {actual['mayo']} MAYO-2 substitutions at 3,620 WU each. That mix weighs {actual['mixed_WU']:,} WU including framing. With an illustrative 4,000 WU allowance covering all non-payment weight, the stock baseline is {reserved['stock']} and the first extra payment needs {reserved['mayo']} substitutions. Miners can substitute their own coinbase and allowance in the calculation.", '',
        f"Across two fresh-key cohorts, {over} of 40 paired readings exceeded 1.2 times the stock panel's verification CPU time. The largest ratio was {peak:.4f}. Each reading covered one SHA-256 key commitment and one public liboqs signature check per payment, using precomputed messages on one warm {timings['arch']} core. The calculation measures serialized capacity and sampled verification work. MAYO-2 still needs a consensus charge and independent hardware measurements before row admission.", END])
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section_bytes = section.replace('\n', newline).encode('utf-8')
    begin, end = BEGIN.encode(), END.encode()
    if begin in original or end in original:
        require(original.count(begin) == original.count(end) == 1 and original.index(begin) < original.index(end), 'ambiguous archive markers')
        updated = original[:original.index(begin)] + section_bytes + original[original.index(end)+len(end):]
    else:
        updated = original + (newline * 2).encode() + section_bytes + newline.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.release-payment-', suffix='.typ', delete=False) as f:
        trial = Path(f.name)
    try:
        trial.write_bytes(updated)
        shutil.copymode(DRAFT, trial)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(trial), str(folder / 'private.pdf')], check=True)
        require(DRAFT.read_bytes() == original, 'working draft changed during typesetting')
        os.replace(trial, DRAFT)
    finally:
        trial.unlink(missing_ok=True)


def main():
    require(len(compact(252)) == 1 and len(compact(253)) == 3, 'transaction count encoding')
    require(framing(252) - framing(251) == 8 and framing(955, bytes(8)) - framing(955) == 32, 'framing sensitivity')
    previous_budget = 954 * ML
    previous_mix = 955 * ML - 8 * (ML - MAYO)
    require(previous_mix <= previous_budget < previous_mix + ML - MAYO, 'Turn 1585 boundary')
    rows = [boundary(), boundary(4000)]
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        timings = measure(folder, rows[0])
        update_archive(folder, rows, timings)
    print(json.dumps({'status': 'PASS', 'rows': rows, 'timings': timings,
                      'scope': 'Turn 1585 payment envelope, serialized coinbase fixture, warm one-core verification. No candidate consensus charge or full block-validation timing.',
                      'archive': 'working Typst draft privately compiled', 'public_release': False}))


if __name__ == '__main__':
    main()
