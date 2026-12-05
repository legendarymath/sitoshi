"""Measure transaction-local public-key conversion for Falcon references on Linux.

Entry starts after successful first-disclosure verification. FE-1 supplies h
at psi^(2j+1), in ascending j. The two-byte little-endian field elements here
are an in-memory interface. Lookup IDs are opaque outputs of the caller's
commitment checks. Neither disclosure authentication nor witness parsing is
included in the timings. Only public keys, messages and signatures are saved.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon_fe1_reference_key_cache.json'
SCHEME = 'Falcon-padded-512'
Q, N, PSI = 12289, 512, 49
C2, FE = 0xc2, 0xc4
FANOUTS = (1, 2, 8, 32)
PASSES = 10

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <map>

namespace {
constexpr int q = 12289, n = 512, psi = 49;
using Byte = uint8_t;
using Id = std::array<Byte, 33>;
using Key = std::array<Byte, 897>;
using Poly = std::array<int, n>;
using Verify = int (*)(const void*, const Byte*, size_t, const Byte*, size_t, const Byte*);

int power(int base, int exp) {
    int result = 1;
    for (; exp; exp >>= 1) {
        if (exp & 1) result = result * base % q;
        base = base * base % q;
    }
    return result;
}

struct Plan {
    std::array<int, 9> stage;
    Poly scale;
    Plan() {
        const int inv_psi = power(psi, q - 2);
        const int inv_root = inv_psi * inv_psi % q;
        for (int i = 0; i < 9; ++i)
            stage[i] = power(inv_root, n / (2 << i));
        scale[0] = power(n, q - 2);
        for (int i = 1; i < n; ++i) scale[i] = scale[i-1] * inv_psi % q;
    }
};

bool materialize(const Byte* values, Byte* pk) {
    static const Plan plan;
    Poly a;
    for (int i = 0; i < n; ++i) {
        a[i] = values[2*i] | (int(values[2*i+1]) << 8);
        if (a[i] >= q) return false;
    }
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int stage = 0, width = 2; width <= n; ++stage, width *= 2) {
        const int half = width / 2;
        for (int start = 0; start < n; start += width) {
            int root = 1;
            for (int j = start; j < start + half; ++j) {
                const int u = a[j], v = a[j+half] * root % q;
                a[j] = (u + v) % q;
                a[j+half] = (u - v + q) % q;
                root = root * plan.stage[stage] % q;
            }
        }
    }
    pk[0] = 9;
    unsigned acc = 0, bits = 0;
    size_t pos = 1;
    for (int i = 0; i < n; ++i) {
        acc = (acc << 14) | unsigned(a[i] * plan.scale[i] % q);
        bits += 14;
        while (bits >= 8) {
            bits -= 8;
            pk[pos++] = Byte(acc >> bits);
        }
        acc &= (1u << bits) - 1;
    }
    return pos == 897 && bits == 0;
}

struct Entry {
    const Byte* disclosure;
    Key wire;
    bool ready;
};
}

extern "C" {
struct Event {
    int reference, leaf;
    const Byte *id, *payload, *digest;
    size_t size;
};

int restore_key(const Byte* values, size_t length, Byte* out) {
    return length == 1024 && materialize(values, out);
}

// Returns the first rejected event index, or count on success. All storage
// belongs to this transaction. Both timing arms reserve the same key buffers.
size_t check_tx(const void* scheme, Verify verify, const Event* events,
                size_t count, int cache_wire, size_t* conversions) {
    std::map<Id, Entry> keys;
    *conversions = 0;
    for (size_t i = 0; i < count; ++i) {
        const Event& e = events[i];
        if ((e.leaf != 0xc2 && e.leaf != 0xc4) || !e.id || !e.payload) return i;
        Id id;
        id[0] = Byte(e.leaf);
        std::memcpy(id.data()+1, e.id, 32);
        if (!e.reference) {
            const size_t length = e.leaf == 0xc2 ? 897 : 1024;
            if (e.size != length) return i;
            keys.emplace(id, Entry{e.payload, {}, false});
            continue;
        }
        auto found = keys.find(id);
        if (found == keys.end() || e.size != 666 || !e.digest) return i;
        Entry& entry = found->second;
        const Byte* pk = entry.disclosure;
        if (e.leaf == 0xc4) {
            if (!cache_wire || !entry.ready) {
                if (!materialize(entry.disclosure, entry.wire.data())) return i;
                ++*conversions;
                entry.ready = true;
            }
            pk = entry.wire.data();
        }
        if (verify(scheme, e.digest, 32, e.payload, e.size, pk) != 0) return i;
    }
    return count;
}
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(label, key, index=0):
    return hashlib.sha256(label + struct.pack('>II', key, index)).digest()


def evaluations(pk):
    require(len(pk) == 897 and pk[0] == 9, 'unexpected public key framing')
    packed = int.from_bytes(pk[1:], 'big')
    coefs = [(packed >> (14 * (N - 1 - j))) & 16383 for j in range(N)]
    require(max(coefs) < Q and pow(PSI, N, Q) == Q - 1, 'invalid ring input')
    values = []
    for j in range(N):
        x = pow(PSI, 2*j + 1, Q)
        total = 0
        for c in reversed(coefs):
            total = (total*x + c) % Q
        values.append(total)
    return struct.pack('<512H', *values)


def generate():
    fixtures = []
    for k in range(8):
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            sigs = [signer.sign(digest(b'FE1/reference/payment', k, j)).hex()
                    for j in range(max(FANOUTS))]
        fixtures.append({'pk': pk.hex(), 'signatures': sigs})
    return fixtures


class Event(ct.Structure):
    _fields_ = [('reference', ct.c_int), ('leaf', ct.c_int), ('id', ct.c_char_p),
                ('payload', ct.c_char_p), ('digest', ct.c_char_p), ('size', ct.c_size_t)]


def stock_library():
    # Use the exact shared object mapped by this liboqs-python process.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    require(len(paths) == 1, 'expected one loaded liboqs shared object: ' + repr(paths))
    lib = ct.CDLL(paths.pop())
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib


def build(directory):
    src = Path(directory) / 'reference.cpp'
    so = src.with_suffix('.so')
    src.write_text(NATIVE)
    subprocess.run(['g++', '-std=c++11', '-O3', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    native = ct.CDLL(str(so))
    native.check_tx.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Event), ct.c_size_t,
                                ct.c_int, ct.POINTER(ct.c_size_t)]
    native.check_tx.restype = ct.c_size_t
    native.restore_key.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
    native.restore_key.restype = ct.c_int
    return native


def experiment(fixtures, native, stock, scheme, measure):
    pks = [bytes.fromhex(f['pk']) for f in fixtures]
    require(len(pks) == len(set(pks)) == 8, 'fixture key count')
    ids = [digest(b'FE1/reference/opaque-id', k) for k in range(len(pks))]
    sigs = [[bytes.fromhex(s) for s in f['signatures']] for f in fixtures]
    messages = [[digest(b'FE1/reference/payment', k, j) for j in range(32)] for k in range(8)]
    values = [evaluations(pk) for pk in pks]
    with oqs.Signature(SCHEME) as verifier:
        for k, pk in enumerate(pks):
            out = ct.create_string_buffer(897)
            require(native.restore_key(values[k], len(values[k]), out) == 1 and out.raw == pk,
                    'inverse transform failed to recover exact stock key')
            require(len(sigs[k]) == 32, 'fixture signature count')
            for msg, sig in zip(messages[k], sigs[k]):
                require(len(sig) == 666 and verifier.verify(msg, sig, pk), 'invalid stock fixture')

    def disclosure(leaf, k, slot):
        body = pks[k] if leaf == C2 else values[k]
        return Event(0, leaf, ids[slot], body, None, len(body))

    def reference(leaf, k, slot, j=0, msg=None):
        return Event(1, leaf, ids[slot], sigs[k][j], messages[k][j] if msg is None else msg, 666)

    def transaction(events):
        return (Event * len(events))(*events)

    verify = ct.cast(stock.OQS_SIG_verify, ct.c_void_p)

    def run(tx, cache):
        conversions = ct.c_size_t()
        start = time.thread_time_ns()
        end = native.check_tx(scheme, verify, tx, len(tx), int(cache), ct.byref(conversions))
        elapsed = time.thread_time_ns() - start
        return end, conversions.value, elapsed

    # Deliberately bind two different, independently verified keys to the same
    # opaque bytes across domains. This exercises identity independently of any
    # assumption about how frequently distinct hash preimages could collide.
    a, b = disclosure(C2, 0, 0), disclosure(FE, 1, 0)
    ra, rb = reference(C2, 0, 0), reference(FE, 1, 0)
    cases = {
        'same_id_two_keys': ([a, b, ra, rb, ra, rb], 6),
        'reverse_enrollment': ([b, a, rb, ra], 4),
        'fresh_transaction': ([rb], 0),
        'forward_reference': ([rb, b], 0),
        'other_leaf_only_c2': ([a, rb], 1),
        'other_leaf_only_fe': ([b, ra], 1),
        'different_id': ([b, reference(FE, 1, 1)], 1),
        'wrong_key_in_same_slot': ([a, b, reference(FE, 0, 0)], 2),
        'changed_payment_after_cache_hit': ([b, rb, reference(FE, 1, 0, msg=bytes(32))], 2),
        'unused_disclosure': ([b], 1),
    }
    controls = {}
    for name, (events, expected) in cases.items():
        tx = transaction(events)
        for cache in (False, True):
            stop, count, _ = run(tx, cache)
            require(stop == expected, 'unexpected reference decision: ' + name)
            if name == 'unused_disclosure':
                require(count == 0, 'eager conversion')
        controls[name] = {'events': len(tx), 'first_rejected_or_length': expected}

    rows = {}
    for fanout in FANOUTS:
        events = [disclosure(FE, k, k) for k in range(8)]
        events.extend(reference(FE, k, k, j) for j in range(fanout) for k in range(8))
        tx = transaction(events)
        samples = {'repeat': [], 'cache': []}
        for trial in range(-1, PASSES if measure else 0):
            for cache in ((False, True) if trial % 2 == 0 else (True, False)):
                stop, count, elapsed = run(tx, cache)
                require(stop == len(tx), 'valid reference rejected')
                require(count == (8 if cache else 8*fanout), 'conversion count drift')
                if trial >= 0:
                    require(elapsed > 0, 'thread CPU timer')
                    samples['cache' if cache else 'repeat'].append(elapsed)
        if measure:
            rows[str(fanout)] = {'references': 8*fanout, 'conversions_repeat': 8*fanout,
                                 'conversions_cache': 8, 'thread_cpu_ns': samples,
                                 'median_paired_cache_over_repeat': paired_ratio(samples)}
    return controls, rows


def paired_ratio(samples):
    for arm in ('repeat', 'cache'):
        require(len(samples[arm]) == PASSES and all(type(x) is int and x > 0 for x in samples[arm]),
                'invalid timing series')
    return statistics.median(c/r for c, r in zip(samples['cache'], samples['repeat']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    prior = json.loads(DATA.read_text()) if args.replay else None
    fixtures = prior['fixtures'] if args.replay else generate()
    fixture_hash = sha(json.dumps(fixtures, sort_keys=True, separators=(',', ':')).encode())
    source_hash = sha(Path(__file__).read_bytes())
    stock = stock_library()
    scheme = stock.OQS_SIG_new(SCHEME.encode())
    require(scheme, 'Falcon-padded-512 disabled')
    try:
        with tempfile.TemporaryDirectory() as directory:
            controls, rows = experiment(fixtures, build(directory), stock, scheme, not args.replay)
    finally:
        stock.OQS_SIG_free(scheme)
    if args.replay:
        require(prior['fixture_sha256'] == fixture_hash and prior['source_sha256'] == source_hash,
                'fixture or source digest mismatch')
        require(prior['controls'] == controls, 'control replay mismatch')
        rows = prior['rows']
        require(set(rows) == {str(f) for f in FANOUTS}, 'incomplete timing receipt')
        for f in FANOUTS:
            row = rows[str(f)]
            require((row['references'], row['conversions_cache'], row['conversions_repeat']) ==
                    (8*f, 8, 8*f), 'receipt operation counts')
            require(row['median_paired_cache_over_repeat'] == paired_ratio(row['thread_cpu_ns']),
                    'timing summary mismatch')
    else:
        receipt = {'schema': 1, 'proposal': 'SIT-BIP-0304', 'scheme': SCHEME,
                   'source_sha256': source_hash, 'fixture_sha256': fixture_hash,
                   'fixtures': fixtures, 'controls': controls, 'rows': rows, 'cpu_affinity': [cpu],
                   'platform': platform.platform(), 'liboqs': stock.OQS_version().decode(),
                   'cpu_model': next((line.split(':', 1)[1].strip() for line in
                                      Path('/proc/cpuinfo').read_text().splitlines()
                                      if line.startswith('model name')), platform.machine()),
                   'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                   'scope': 'Hot synthetic transactions after authenticated disclosures. Includes table construction, conversion and stock signature checks. Excludes disclosure verification, commitment derivation, witness parsing, Core validation and relay.'}
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as output:
            json.dump(receipt, output, indent=2)
            output.write('\n')
        os.replace(output.name, DATA)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(DATA.relative_to(ROOT)),
                      'fixture_sha256': fixture_hash, 'controls': len(controls),
                      'median_paired_cache_over_repeat': {f: r['median_paired_cache_over_repeat']
                                                         for f, r in rows.items()}}))


if __name__ == '__main__':
    main()
