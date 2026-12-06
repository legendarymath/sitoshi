"""Measure the first additional all-MAYO-2 payment under the Turn 1568 template.

Run from the repository with python3 implementation/consensus/mayo2_first_extra_payment_cpu.py.
The two payment capacities and the reserve are inputs from Turn 1568. This test
measures verification CPU. It does not recalculate transaction weight or run IBD.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'mayo2_first_extra_payment_cpu.json'
STOCK = 954
FIRST_EXTRA = STOCK + 1
MAYO_CAP = 962
BLOCK_BUDGET = 4_000_000 - 4_000
CAL_GRID = (768, 832, 864, 896, 912, 928, 944, STOCK, FIRST_EXTRA, MAYO_CAP)
CAL_ROUNDS = 8
HOLDOUT_ROUNDS = 20


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

struct corpus {
    OQS_SIG *alg;
    size_t n;
    unsigned char *keys, *sigs, *messages, *commitments;
    size_t *siglens;
};

void corpus_free(struct corpus *c) {
    if (!c) return;
    free(c->keys);
    free(c->sigs);
    free(c->messages);
    free(c->commitments);
    free(c->siglens);
    OQS_SIG_free(c->alg);
    free(c);
}

const char *oqs_version(void) { return OQS_version(); }

static int verify_one(const struct corpus *c, size_t i) {
    const unsigned char *pk = c->keys + i * c->alg->length_public_key;
    unsigned char digest[32];
    if (!SHA256(pk, c->alg->length_public_key, digest)) return 0;
    if (memcmp(digest, c->commitments + 32*i, 32) != 0) return 0;
    return OQS_SIG_verify(c->alg, c->messages + 32*i, 32,
                          c->sigs + i*c->alg->length_signature, c->siglens[i], pk) == OQS_SUCCESS;
}

struct corpus *corpus_new(const char *method, size_t n, unsigned int cohort) {
    if (n < 2 || n > 962) return NULL;
    struct corpus *c = calloc(1, sizeof(*c));
    unsigned char *sk = NULL;
    if (!c) return NULL;
    c->alg = OQS_SIG_new(method);
    if (!c->alg) goto fail;
    c->n = n;
    c->keys = calloc(n, c->alg->length_public_key);
    c->sigs = calloc(n, c->alg->length_signature);
    c->messages = calloc(n, 32);
    c->commitments = calloc(n, 32);
    c->siglens = calloc(n, sizeof(*c->siglens));
    sk = malloc(c->alg->length_secret_key);
    if (!c->keys || !c->sigs || !c->messages || !c->commitments || !c->siglens || !sk) goto fail;
    for (size_t i = 0; i < n; ++i) {
        unsigned char label[8] = {'S', 'I', 'T', 'B', (unsigned char)cohort, 0,
                                  (unsigned char)(i >> 8), (unsigned char)i};
        unsigned char *pk = c->keys + i*c->alg->length_public_key;
        unsigned char *msg = c->messages + 32*i;
        if (!SHA256(label, sizeof(label), msg)) goto fail;
        if (OQS_SIG_keypair(c->alg, pk, sk) != OQS_SUCCESS) goto fail;
        if (!SHA256(pk, c->alg->length_public_key, c->commitments + 32*i)) goto fail;
        if (OQS_SIG_sign(c->alg, c->sigs + i*c->alg->length_signature,
                         &c->siglens[i], msg, 32, sk) != OQS_SUCCESS) goto fail;
        if (!c->siglens[i] || c->siglens[i] > c->alg->length_signature || !verify_one(c, i)) goto fail;
    }
    OQS_MEM_secure_free(sk, c->alg->length_secret_key);
    return c;
fail:
    if (sk) OQS_MEM_secure_free(sk, c->alg->length_secret_key);
    corpus_free(c);
    return NULL;
}

int controls(struct corpus *c) {
    c->commitments[0] ^= 1;
    int rejects_commitment = !verify_one(c, 0);
    c->commitments[0] ^= 1;
    c->messages[0] ^= 1;
    int rejects_message = !verify_one(c, 0);
    c->messages[0] ^= 1;
    int rejects_other_key = OQS_SIG_verify(c->alg, c->messages, 32, c->sigs,
        c->siglens[0], c->keys + c->alg->length_public_key) != OQS_SUCCESS;
    return rejects_commitment && rejects_message && rejects_other_key && verify_one(c, 0);
}

const unsigned char *key_ids(const struct corpus *c) { return c->commitments; }

int64_t measure(const struct corpus *c, size_t n) {
    struct timespec start, end;
    if (!n || n > c->n || clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -1;
    for (size_t i = 0; i < n; ++i) if (!verify_one(c, i)) return -1;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -1;
    return (int64_t)(end.tv_sec - start.tv_sec)*1000000000 + end.tv_nsec - start.tv_nsec;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(tmp):
    src, so = Path(tmp) / 'payment.c', Path(tmp) / 'payment.so'
    src.write_text(NATIVE, encoding='utf-8')
    cmd = ['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-fPIC', '-shared', str(src),
           '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib',
           '-loqs', '-lcrypto', '-o', str(so)]
    subprocess.run(cmd, check=True)
    lib = ct.CDLL(str(so))
    ptr, size = ct.c_void_p, ct.c_size_t
    for name, args, result in [('corpus_new', [ct.c_char_p, size, ct.c_uint], ptr),
                               ('corpus_free', [ptr], None), ('controls', [ptr], ct.c_int),
                               ('key_ids', [ptr], ptr), ('measure', [ptr, size], ct.c_int64),
                               ('oqs_version', [], ct.c_char_p)]:
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, result
    return lib


def classify(samples):
    ratios = [s['candidate_ns'] / s['baseline_ns'] for s in samples]
    over = sum(5*s['candidate_ns'] > 6*s['baseline_ns'] for s in samples)
    return {'pairs': len(samples), 'pairs_over_1p2': over, 'all_pairs_within_budget': over == 0,
            'median_ratio': statistics.median(ratios), 'max_ratio': max(ratios), 'raw': samples}


def cohort(lib, number, counts, rounds, seen):
    require(rounds % 2 == 0, 'balanced timing requires even round count')
    rng = random.Random(136701 + number)
    handles = []
    fingerprints = {}
    try:
        for method, n in [('ML-DSA-44', STOCK), ('MAYO-2', MAYO_CAP)]:
            handle = lib.corpus_new(method.encode(), n, number)
            require(handle, f'failed to create and verify {method} fixtures')
            handles.append(handle)
            require(lib.controls(handle) == 1, f'{method} controls failed')
            ids = ct.string_at(lib.key_ids(handle), 32*n)
            unique = {ids[i:i+32] for i in range(0, len(ids), 32)}
            require(len(unique) == n and seen.isdisjoint(unique), 'public key repeated')
            seen.update(unique)
            fingerprints[method] = hashlib.sha256(ids).hexdigest()
            require(lib.measure(handle, n) > 0, 'warmup failed')
        stock, mayo = handles
        cases = {'stock_control': (stock, STOCK)}
        cases.update({str(n): (mayo, n) for n in sorted(set(counts))})
        samples = {k: [] for k in cases}
        orders = {}
        for k in cases:
            orders[k] = [True, False] * (rounds // 2)
            rng.shuffle(orders[k])
        for r in range(rounds):
            keys = list(cases)
            rng.shuffle(keys)
            for order_index, k in enumerate(keys):
                candidate, n = cases[k]
                first = orders[k][r]
                if first:
                    cand_ns = lib.measure(candidate, n)
                    base_ns = lib.measure(stock, STOCK)
                else:
                    base_ns = lib.measure(stock, STOCK)
                    cand_ns = lib.measure(candidate, n)
                require(min(base_ns, cand_ns) > 0, f'valid payment replay failed for {k}')
                samples[k].append({'round': r, 'order_index': order_index, 'candidate_first': first,
                                   'baseline_ns': base_ns, 'candidate_ns': cand_ns})
        rows = {k: classify(v) for k, v in samples.items()}
        return {'panel_key_fingerprints': fingerprints, 'rows': rows}
    finally:
        for handle in handles:
            lib.corpus_free(handle)


def verdict(row, control):
    if control['pairs_over_1p2']:
        return 'inconclusive_stock_control_crossed_budget'
    if row['all_pairs_within_budget']:
        return 'within_budget_in_all_holdout_pairs'
    return 'exceeded_budget_in_at_least_one_holdout_pair'


def write_dataset(data):
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, prefix=DATASET.stem + '.',
                                     suffix='.tmp', encoding='utf-8', delete=False) as out:
        temp = Path(out.name)
    try:
        temp.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temp.read_text(encoding='utf-8')) == data, 'dataset round trip failed')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)


def main():
    boundary = classify([{'candidate_ns': 120, 'baseline_ns': 100},
                         {'candidate_ns': 121, 'baseline_ns': 100}])
    require(boundary['pairs_over_1p2'] == 1, 'integer budget boundary failed')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    seen = set()
    with tempfile.TemporaryDirectory(prefix='sitoshi-mayo-payment-') as tmp:
        lib = build(tmp)
        calibration = cohort(lib, 1, CAL_GRID, CAL_ROUNDS, seen)
        candidates = [n for n in CAL_GRID if calibration['rows'][str(n)]['all_pairs_within_budget']]
        selected = max(candidates, default=None)
        if calibration['rows']['stock_control']['pairs_over_1p2']:
            selected = None
        hold_counts = {STOCK, FIRST_EXTRA, MAYO_CAP}
        if selected is not None:
            hold_counts.add(selected)
            if selected < MAYO_CAP:
                hold_counts.add(selected + 1)
        holdout = cohort(lib, 2, hold_counts, HOLDOUT_ROUNDS, seen)
        version = lib.oqs_version().decode()
    require(len(seen) == 2*(STOCK + MAYO_CAP), 'cohort count mismatch')
    require(all(row['pairs'] == HOLDOUT_ROUNDS for row in holdout['rows'].values()), 'missing pair')
    rows = holdout['rows']
    first_result = verdict(rows[str(FIRST_EXTRA)], rows['stock_control'])
    result = {'schema_version': 1, 'status': 'PASS', 'source_turn_for_wire_capacities': 1568,
              'usable_block_WU': BLOCK_BUDGET, 'stock_wire_and_charge_capacity': STOCK,
              'mayo_wire_and_charge_capacity_at_prior_floor': MAYO_CAP,
              'cpu': cpu, 'machine': platform.machine(), 'liboqs': version,
              'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'clock': 'CLOCK_THREAD_CPUTIME_ID', 'distinct_public_keys_checked': len(seen),
              'timed_work': 'SHA256(public key), compare to stored commitment, OQS_SIG_verify on precomputed 32-byte fixture digest',
              'scope': 'Warmed valid first-use payments on one host. Transaction parsing, sighash construction, disk access and Bitcoin Core validation are outside the timer.',
              'calibration': calibration, 'holdout': holdout,
              'selection_rule': 'Largest tested calibration count with every pair at or below 6/5, conditional on passing the stock control.',
              'selected_on_calibration': selected,
              'selected_holdout_result': verdict(rows[str(selected)], rows['stock_control']) if selected is not None else None,
              'first_extra_payment_holdout_result': first_result}
    write_dataset(result)
    print(json.dumps({'status': 'PASS', 'dataset': DATASET.relative_to(ROOT).as_posix(),
                      'first_extra_payment_result': first_result, 'calibration_count': selected,
                      'selected_holdout_result': result['selected_holdout_result'],
                      'holdout': {k: {f: row[f] for f in ('pairs', 'pairs_over_1p2', 'median_ratio', 'max_ratio')}
                                  for k, row in rows.items()}}, allow_nan=False))


if __name__ == '__main__':
    main()
