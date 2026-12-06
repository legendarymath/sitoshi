"""Compare fixed-sum one-time signature widths and stock SLH on one RunPod core.

Benchmark-only suites. Each synthetic funded commitment signs exactly one message.
The wire scope is a single witness item and its stack framing. The 32-byte public
root (or SLH public key) is already available to the verifier in every panel.
"""
import ctypes
import hashlib
import hmac
import itertools
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'fixed_sum_chain_width_panel.json'
SUITES = ((49, 20, 32), (50, 23, 32), (51, 23, 28))
KEYS = 5
ROUNDS = 7
DOMAIN = b'Sitoshi/fixed-sum-width/bench/v1/'
CLOCK = time.thread_time_ns

NATIVE = r'''#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <stdint.h>
#include <string.h>

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

/* Exactly one SHA-256 compression per addressed chain link for all suites. */
int advance(unsigned char suite, unsigned lanes, unsigned width,
            const unsigned char *salt, const uint32_t *begin,
            const uint32_t *end, unsigned char *states) {
    if (width == 0 || width > 32 || lanes > 255) return 0;
    unsigned char input[55], digest[SHA256_DIGEST_LENGTH];
    input[0] = suite;
    memcpy(input + 1, salt, 16);
    for (unsigned lane = 0; lane < lanes; ++lane) {
        if (begin[lane] > end[lane]) return 0;
        input[17] = 0;
        input[18] = (unsigned char)lane;
        unsigned char *state = states + lane * width;
        memcpy(input + 23, state, width);
        for (uint32_t j = begin[lane]; j < end[lane]; ++j) {
            input[19] = (unsigned char)(j >> 24);
            input[20] = (unsigned char)(j >> 16);
            input[21] = (unsigned char)(j >> 8);
            input[22] = (unsigned char)j;
            SHA256_CTX ctx;
            if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, input, 23 + width)
                    || !SHA256_Final(digest, &ctx)) return 0;
            memcpy(input + 23, digest, width);
        }
        memcpy(state, input + 23, width);
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compile_kernel(folder):
    src, lib = folder / 'chain.c', folder / 'chain.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wno-deprecated-declarations',
                    '-fPIC', '-shared', str(src), '-o', str(lib), '-lcrypto'], check=True)
    dll = ctypes.CDLL(str(lib))
    ptr = ctypes.POINTER(ctypes.c_uint32)
    dll.advance.argtypes = [ctypes.c_ubyte, ctypes.c_uint, ctypes.c_uint,
                            ctypes.c_char_p, ptr, ptr, ctypes.c_void_p]
    dll.advance.restype = ctypes.c_int
    dll.crypto_version.restype = ctypes.c_char_p
    return dll


def cumulative(dim, total, cap):
    """Number of vectors in [0, cap]^dim with sum at most total."""
    if total < 0:
        return 0
    if total >= dim * cap:
        return (cap + 1) ** dim
    return sum((-1)**j * math.comb(dim, j) *
               math.comb(total - j * (cap + 1) + dim, dim)
               for j in range(min(dim, total // (cap + 1)) + 1))


def layer(dim, total, cap):
    return cumulative(dim, total, cap) - cumulative(dim, total - 1, cap)


def parameters(dim):
    def capacity(cap):
        return layer(dim, dim * cap // 2, cap)
    low, high = 0, 1
    while capacity(high) < 2**256:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if capacity(mid) >= 2**256:
            high = mid
        else:
            low = mid
    require(capacity(high - 1) < 2**256 <= capacity(high), 'layer capacity')
    return high, dim * high // 2


def unrank(rank, dim, total, cap):
    digits = []
    for remain in reversed(range(dim)):
        base = cumulative(remain, total, cap)
        low = max(0, total - remain * cap)
        high = min(cap, total)
        while low < high:
            trial = (low + high) // 2
            through_trial = base - cumulative(remain, total - trial - 1, cap)
            if rank < through_trial:
                high = trial
            else:
                low = trial + 1
        rank -= base - cumulative(remain, total - low, cap)
        digits.append(low)
        total -= low
    require(rank == 0 and total == 0, 'unrank remainder')
    return digits


def test_encoder():
    for dim, cap in ((2, 4), (3, 3), (4, 2)):
        groups = [[] for _ in range(dim * cap + 1)]
        for word in itertools.product(range(cap + 1), repeat=dim):
            groups[sum(word)].append(word)
        for total, words in enumerate(groups):
            require(layer(dim, total, cap) == len(words), 'layer enumeration')
            require(all(tuple(unrank(i, dim, total, cap)) == word
                        for i, word in enumerate(words)), 'lexicographic enumeration')


def advance(dll, suite, salt, starts, stops, raw):
    tag, lanes, width = suite
    require(len(salt) == 16 and len(raw) == lanes * width, 'chain buffer')
    require(len(starts) == len(stops) == lanes, 'index buffer')
    array = ctypes.c_uint32 * lanes
    states = ctypes.create_string_buffer(raw, len(raw))
    ok = dll.advance(tag, lanes, width, salt, array(*starts), array(*stops), states)
    require(ok == 1, 'OpenSSL chain evaluation')
    return states.raw


def commitment(tag, salt, tips):
    return hashlib.sha256(DOMAIN + b'root/' + bytes([tag]) + salt + tips).digest()


def message_digits(tag, public, message, lanes, total, cap):
    digest = hashlib.sha256(DOMAIN + b'message/' + bytes([tag]) + public + message).digest()
    return unrank(int.from_bytes(digest, 'big'), lanes, total, cap)


def timed(fn, *args):
    start = CLOCK()
    result = fn(*args)
    return result, CLOCK() - start


def make_key(dll, suite, cap, index):
    tag, lanes, width = suite
    fixture = DOMAIN + b'synthetic/' + bytes([tag, index])
    secret = hashlib.sha256(fixture + b'/secret').digest()
    salt = hashlib.sha256(fixture + b'/public-salt').digest()[:16]
    states = b''.join(hmac.digest(secret, DOMAIN + b'start/' + salt + bytes([i]),
                                  'sha256')[:width] for i in range(lanes))
    tips = advance(dll, suite, salt, [0] * lanes, [cap] * lanes, states)
    return salt, states, commitment(tag, salt, tips)


def sign(dll, suite, cap, total, key, message):
    tag, lanes, _ = suite
    salt, states, public = key
    digits = message_digits(tag, public, message, lanes, total, cap)
    return salt + advance(dll, suite, salt, [0] * lanes, digits, states)


def verify(dll, suite, cap, total, public, message, payload):
    tag, lanes, width = suite
    if len(payload) != 16 + lanes * width or len(public) != 32:
        return False
    salt = payload[:16]
    digits = message_digits(tag, public, message, lanes, total, cap)
    tips = advance(dll, suite, salt, digits, [cap] * lanes, payload[16:])
    return hmac.compare_digest(commitment(tag, salt, tips), public)


def replay_links(suite, cap, total, public, message, payload):
    """Independent hashlib chain and root replay, sharing the enumerated encoder."""
    tag, lanes, width = suite
    salt = payload[:16]
    digits = message_digits(tag, public, message, lanes, total, cap)
    tips = bytearray()
    links = 0
    for lane, position in enumerate(digits):
        offset = 16 + width * lane
        state = payload[offset:offset + width]
        address = bytes([tag]) + salt + lane.to_bytes(2, 'big')
        for j in range(position, cap):
            state = hashlib.sha256(address + j.to_bytes(4, 'big') + state).digest()[:width]
            links += 1
        tips.extend(state)
    require(commitment(tag, salt, tips) == public, 'hashlib root replay')
    require(links == lanes * cap - total, 'observed verifier link count')
    return links


def stack(payload):
    require(253 <= len(payload) <= 65535, 'fixture CompactSize range')
    return b'\x01\xfd' + len(payload).to_bytes(2, 'little') + payload


def slh_name():
    normalized = {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}
    for name in oqs.get_enabled_sig_mechanisms():
        if ''.join(c for c in name.lower() if c.isalnum()) in normalized:
            return name
    raise RuntimeError('stock pure SLH-DSA-SHA2-128s missing from liboqs')


def example(public, message, payload):
    return {'public_hex': public.hex(), 'message_hex': message.hex(),
            'witness_stack_hex': stack(payload).hex()}


def run(dll, cpu):
    test_encoder()
    stock = slh_name()
    labels = [f'fixed-{k}x{n}' for _, k, n in SUITES]
    params = {k: parameters(k) for k in sorted({s[1] for s in SUITES})}
    rows = {name: {'keys': []} for name in labels + [stock]}
    jobs = {}
    order_rng = random.Random(1395)
    with oqs.Signature(stock) as stock_verifier:
        for i in range(KEYS):
            message = hashlib.sha256(DOMAIN + b'payment/' + bytes([i])).digest()
            for suite, label in zip(SUITES, labels):
                tag, lanes, width = suite
                cap, total = params[lanes]
                key, key_ns = timed(make_key, dll, suite, cap, i)
                payload, sign_ns = timed(sign, dll, suite, cap, total, key, message)
                public = key[2]
                args = (dll, suite, cap, total, public, message, payload)
                require(verify(*args), 'valid fixed-sum witness')
                require(not verify(*args[:-2], message + b'x', payload), 'message binding')
                for offset in (0, 16, len(payload) - 1):
                    changed = bytearray(payload)
                    changed[offset] ^= 1
                    require(not verify(*args[:-1], bytes(changed)), 'changed salt or chain')
                for changed in (payload[:-1], payload + b'\x00'):
                    require(not verify(*args[:-1], changed), 'noncanonical payload length')
                record = {'key_index': i, 'keygen_cpu_ns': key_ns, 'sign_cpu_ns': sign_ns,
                          'verify_cpu_ns': []}
                row = rows[label]
                if i == 0:
                    links = replay_links(suite, cap, total, public, message, payload)
                    row.update({'chain_cap': cap, 'layer_sum': total, 'verifier_chain_links': links,
                                'layer_cardinality': str(layer(lanes, total, cap)),
                                'previous_cap_cardinality': str(layer(lanes, lanes*(cap-1)//2, cap-1)),
                                'chain_value_bytes': lanes * width, 'salt_bytes': 16,
                                'public_bytes': len(public), 'payload_bytes': len(payload),
                                'one_item_stack_bytes': len(stack(payload)),
                                'replay_fixture': example(public, message, payload)})
                row['keys'].append(record)
                jobs[label] = (verify, args)
            with oqs.Signature(stock) as signer:
                public, key_ns = timed(signer.generate_keypair)
                payload, sign_ns = timed(signer.sign, message)
            args = (message, payload, public)
            require(stock_verifier.verify(*args), 'valid SLH signature')
            require(not stock_verifier.verify(message + b'x', payload, public), 'SLH message control')
            require(len(public) == 32 and len(payload) == 7856, 'stock SLH profile')
            if i == 0:
                rows[stock].update({'public_bytes': len(public), 'payload_bytes': len(payload),
                                    'one_item_stack_bytes': len(stack(payload)),
                                    'replay_fixture': example(public, message, payload)})
            rows[stock]['keys'].append({'key_index': i, 'keygen_cpu_ns': key_ns,
                                        'sign_cpu_ns': sign_ns, 'verify_cpu_ns': []})
            jobs[stock] = (stock_verifier.verify, args)
            for _ in range(ROUNDS):
                order = list(jobs)
                order_rng.shuffle(order)
                for name in order:
                    fn, args = jobs[name]
                    ok, elapsed = timed(fn, *args)
                    require(ok, 'timed verification')
                    rows[name]['keys'][i]['verify_cpu_ns'].append(elapsed)
    for row in rows.values():
        key_medians = [statistics.median(k['verify_cpu_ns']) for k in row['keys']]
        row['median_of_key_median_verify_us'] = statistics.median(key_medians) / 1000
    def paired(numerator, denominator):
        ratios = []
        for a, b in zip(rows[numerator]['keys'], rows[denominator]['keys']):
            ratios.append(statistics.median(x/y for x, y in zip(a['verify_cpu_ns'], b['verify_cpu_ns'])))
        return statistics.median(ratios)
    return {'status': 'PASS', 'cpu_affinity': [cpu], 'machine': platform.machine(),
            'native_openssl': dll.crypto_version().decode(), 'stock_slh': stock,
            'python': platform.python_version(), 'rounds_per_key': ROUNDS, 'profiles': rows,
            'paired_verify_ratios': {'23x32_over_20x32': paired(labels[1], labels[0]),
                                    '23x28_over_23x32': paired(labels[2], labels[1]),
                                    '23x28_over_stock_slh': paired(labels[2], stock)},
            'timing_scope': 'Thread CPU, warm verification, shuffled within key and round. Fixed-sum includes Python digest ranking, ctypes, native chain hashing and root comparison. SLH uses the stock Python binding to native liboqs.',
            'wire_scope': 'One serialized witness stack with an enrolled 32-byte public value. A Bitcoin script, control block, key disclosure and transaction body are outside this measurement.',
            'security_scope': 'Synthetic one-time keys. Truncated-chain multi-target security, quantum reduction, wallet restore safety and consensus suitability remain open.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='fixed-sum-width-') as tmp:
        report = run(compile_kernel(Path(tmp)), cpu)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent,
                                     prefix=DEST.stem + '.', delete=False) as stream:
        staging = Path(stream.name)
        try:
            json.dump(report, stream, indent=2, allow_nan=False)
            stream.write('\n')
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            staging.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staging.read_text()) == report, 'dataset round trip')
        os.replace(staging, DEST)
    finally:
        staging.unlink(missing_ok=True)
    compact = {name: {k: row[k] for k in ('payload_bytes', 'one_item_stack_bytes',
                                           'median_of_key_median_verify_us')}
               for name, row in report['profiles'].items()}
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)),
                      'profiles': compact, 'paired_verify_ratios': report['paired_verify_ratios']}))


if __name__ == '__main__':
    main()
