"""Measure native BIP341/342 script-path digest construction plus stock PQ verification.

Run with --record PATH to create a public JSON receipt, or --replay PATH to audit it.
The synthetic leaf commits to both verification keys and drops the commitment.
The harness invokes liboqs separately. This is a digest and signature benchmark.
"""
import argparse
import base64
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
from contextlib import ExitStack
from pathlib import Path

COUNT = 128
ROUNDS = 8
WIDTHS = (1, 16)
SCHEMES = {'Falcon-padded-512': (897, 666), 'ML-DSA-44': (1312, 2420)}
SCHEMA = 'sitoshi-taproot-sighash-payment/1'
P = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def tag(name, msg):
    h = sha(name.encode('ascii'))
    return sha(h + h + msg)


def le(value, size):
    return value.to_bytes(size, 'little')


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    num, den = (3*x*x, 2*y) if a == b else (v-y, u-x)
    slope = num * pow(den, -1, P) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


def commitments(keys):
    x = int.from_bytes(INTERNAL, 'big')
    y = pow((x**3 + 7) % P, (P+1)//4, P)
    require(y*y % P == (x**3 + 7) % P, 'internal key lift')
    internal = (x, P-y if y & 1 else y)
    powers = [G]
    for _ in range(255):
        powers.append(point_add(powers[-1], powers[-1]))
    require(powers[1][0] == int('c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5', 16), 'secp256k1 doubling')
    leaves, programs = [], []
    for i in range(COUNT):
        payload = sha(b'Sitoshi/sighash-bench/v1' + b''.join(keys[s][i] for s in SCHEMES))
        script = b'\x20' + payload + b'\x75\x51'
        leaf = tag('TapLeaf', b'\xc0' + bytes([len(script)]) + script)
        tweak = int.from_bytes(tag('TapTweak', INTERNAL + leaf), 'big')
        require(tweak < ORDER, 'invalid public tweak')
        q = internal
        for bit in range(tweak.bit_length()):
            if tweak & (1 << bit):
                q = point_add(q, powers[bit])
        require(q is not None, 'point at infinity')
        leaves.append(leaf)
        programs.append(b'\x22\x51\x20' + q[0].to_bytes(32, 'big'))
    return leaves, programs


def transactions(width, leaves, programs, changed=False):
    records, messages = [], []
    for start in range(0, COUNT, width):
        slots = range(start, start+width)
        header = le(2, 4) + le(500+start, 4)
        # SHA256 output here supplies deterministic, fictitious wire-order prevout bytes.
        prevouts = b''.join(sha(b'prevout' + le(width, 1) + le(i, 4)) + le(i, 4) for i in slots)
        amounts = b''.join(le(100000+i, 8) for i in slots)
        scripts = b''.join(programs[i] for i in slots)
        sequences = le(0xfffffffd, 4) * width
        total = sum(100000+i for i in slots)
        paid = total//2 + int(changed)
        outputs = (le(paid, 8) + programs[(start+1) % COUNT] +
                   le(total-paid-1000, 8) + programs[(start+2) % COUNT])
        fields = (prevouts, amounts, scripts, sequences, outputs)
        records.append(header + b''.join(fields))
        # epoch, SIGHASH_DEFAULT, version, locktime, five shared component hashes,
        # spend_type=2, input_index, tapleaf hash, key_version=0, codesep_pos.
        common = b'\x00\x00' + header + b''.join(sha(f) for f in fields) + b'\x02'
        for index, slot in enumerate(slots):
            messages.append(tag('TapSighash', common + le(index, 4) + leaves[slot] + b'\x00\xff\xff\xff\xff'))
    require(len(set(messages)) == COUNT, 'duplicate payment digest')
    return b''.join(records), b''.join(messages)


NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* Fixed-layout synthetic transactions. Each output is 8 + 1 + 34 bytes. */
static size_t stride(unsigned width) { return 8 + 83u*width + 86; }
static void components(const uint8_t *record, unsigned width, uint8_t shared[160]) {
    const size_t lengths[5] = {36u*width, 8u*width, 35u*width, 4u*width, 86};
    const uint8_t *p = record + 8;
    for (unsigned i=0; i<5; ++i) {
        SHA256_CTX c;
        SHA256_Init(&c);
        SHA256_Update(&c, p, lengths[i]);
        SHA256_Final(shared + 32*i, &c);
        p += lengths[i];
    }
}
static SHA256_CTX tagged_start(void) {
    uint8_t tag[32];
    SHA256_CTX state;
    SHA256((const uint8_t *)"TapSighash", 10, tag);
    SHA256_Init(&state);
    SHA256_Update(&state, tag, 32);
    SHA256_Update(&state, tag, 32);
    return state;
}
static void payment(const SHA256_CTX *initial, const uint8_t *record,
                    const uint8_t shared[160], uint32_t index, const uint8_t *leaf,
                    uint8_t digest[32]) {
    const uint8_t epoch_type[2] = {0, 0}, spend = 2, tail[5] = {0,255,255,255,255};
    const uint8_t idx[4] = {(uint8_t)index, (uint8_t)(index>>8),
                            (uint8_t)(index>>16), (uint8_t)(index>>24)};
    SHA256_CTX c = *initial;
    SHA256_Update(&c, epoch_type, 2);
    SHA256_Update(&c, record, 8);
    SHA256_Update(&c, shared, 160);
    SHA256_Update(&c, &spend, 1);
    SHA256_Update(&c, idx, 4);
    SHA256_Update(&c, leaf, 32);
    SHA256_Update(&c, tail, 5);
    SHA256_Final(digest, &c);
}
void expand(unsigned width, unsigned count, const uint8_t *records,
            const uint8_t *leaves, uint8_t *out) {
    SHA256_CTX initial = tagged_start();
    for (unsigned i=0; i<count; i+=width, records+=stride(width)) {
        uint8_t shared[160];
        components(records,width,shared);
        for (unsigned j=0; j<width; ++j)
            payment(&initial,records,shared,j,leaves+32*(i+j),out+32*(i+j));
    }
}
OQS_SIG *profile(const char *name, unsigned pk, unsigned sig) {
    OQS_SIG *s = OQS_SIG_new(name);
    if (s && (s->length_public_key != pk || s->length_signature != sig)) {
        OQS_SIG_free(s);
        return NULL;
    }
    return s;
}
static int64_t cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts) != 0) return -1;
    return INT64_C(1000000000)*ts.tv_sec + ts.tv_nsec;
}
int visit(const OQS_SIG *s, unsigned width, unsigned count, int rebuild,
          const uint8_t *records, const uint8_t *leaves, const uint8_t *prepared,
          const uint8_t *pks, const uint8_t *sigs, int64_t *elapsed) {
    SHA256_CTX initial = tagged_start();
    int accepted = 0;
    int64_t start = cpu_ns();
    for (unsigned i=0; i<count; i+=width, records+=stride(width)) {
        uint8_t shared[160];
        if (rebuild) components(records,width,shared);
        for (unsigned j=0; j<width; ++j) {
            size_t k = i+j;
            uint8_t digest[32];
            const uint8_t *msg = prepared+32*k;
            if (rebuild) {
                payment(&initial,records,shared,j,leaves+32*k,digest);
                msg = digest;
            }
            accepted += OQS_SIG_verify(s,msg,32,sigs+k*s->length_signature,
                        s->length_signature,pks+k*s->length_public_key) == OQS_SUCCESS;
        }
    }
    int64_t end = cpu_ns();
    if (start < 0 || end <= start) return -1;
    *elapsed = end-start;
    return accepted;
}
'''


def build(tmp):
    src, so = Path(tmp)/'bench.c', Path(tmp)/'bench.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-std=gnu99', '-O3', '-fPIC', '-shared', str(src), '-o', str(so),
                    '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib',
                    '-Wl,-z,defs', '-Wl,--no-as-needed', '-loqs', '-lcrypto', '-lpthread'], check=True)
    lib = ct.CDLL(str(so))
    raw, ptr, uint = ct.c_char_p, ct.c_void_p, ct.c_uint
    lib.expand.argtypes = [uint, uint, raw, raw, ptr]
    lib.expand.restype = None
    lib.profile.argtypes = [raw, uint, uint]
    lib.profile.restype = ptr
    lib.OQS_SIG_free.argtypes = [ptr]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = raw
    lib.visit.argtypes = [ptr, uint, uint, ct.c_int, raw, raw, raw, raw, raw, ct.POINTER(ct.c_int64)]
    lib.visit.restype = ct.c_int
    return lib


def encode(blob):
    return base64.b64encode(blob).decode('ascii')


def decode(field, length):
    blob = base64.b64decode(field, validate=True)
    require(len(blob) == length, 'incorrect public fixture length')
    return blob


def make_fixtures():
    import oqs
    with ExitStack() as scope:
        signers, keys = {}, {}
        for s, (pk_len, _) in SCHEMES.items():
            signers[s] = [scope.enter_context(oqs.Signature(s)) for _ in range(COUNT)]
            keys[s] = [bytes(k.generate_keypair()) for k in signers[s]]
            require(len(set(keys[s])) == COUNT and all(len(k) == pk_len for k in keys[s]), 'public keys')
        leaves, programs = commitments(keys)
        signatures = {}
        for width in WIDTHS:
            _, messages = transactions(width, leaves, programs)
            signatures[str(width)] = {}
            for s, (_, sig_len) in SCHEMES.items():
                sigs = [bytes(key.sign(messages[32*i:32*i+32])) for i, key in enumerate(signers[s])]
                require(all(len(sig) == sig_len for sig in sigs), 'fixed signature length')
                signatures[str(width)][s] = encode(b''.join(sigs))
        return {'public_keys': {s: encode(b''.join(keys[s])) for s in SCHEMES}, 'signatures': signatures}


def summarize(rows):
    result = {}
    for w in WIDTHS:
        for s in SCHEMES:
            group = [r for r in rows if r['width'] == w and r['scheme'] == s]
            require([r['round'] for r in group] == list(range(ROUNDS)), 'paired round sequence')
            for r in group:
                require(r['first'] == ('rebuilt' if r['round'] % 2 else 'prepared'), 'unbalanced order')
                require(all(type(r[k]) is int and r[k] > 0 for k in ('prepared_ns','rebuilt_ns')), 'raw duration')
            delta = [(r['rebuilt_ns']-r['prepared_ns'])/COUNT for r in group]
            result[f'{s}/{w}'] = {
                'prepared_median_ns_per_input': statistics.median(r['prepared_ns']/COUNT for r in group),
                'rebuilt_median_ns_per_input': statistics.median(r['rebuilt_ns']/COUNT for r in group),
                'paired_delta_median_ns_per_input': statistics.median(delta),
                'paired_ratio_median': statistics.median(r['rebuilt_ns']/r['prepared_ns'] for r in group),
                'rebuilt_slower_rounds': sum(d > 0 for d in delta)}
    require(len(rows) == len(WIDTHS)*len(SCHEMES)*ROUNDS, 'unexpected extra timing rows')
    return result


def exercise(lib, fixtures, timing):
    keys, keyblobs = {}, {}
    for s, (pk_len, _) in SCHEMES.items():
        blob = decode(fixtures['public_keys'][s], pk_len*COUNT)
        keyblobs[s] = blob
        keys[s] = [blob[i:i+pk_len] for i in range(0, len(blob), pk_len)]
        require(len(set(keys[s])) == COUNT, 'reused public key')
    leaves, programs = commitments(keys)
    leafblob = b''.join(leaves)
    rows = []
    with ExitStack() as scope:
        profiles = {}
        for s, sizes in SCHEMES.items():
            profiles[s] = lib.profile(s.encode(), *sizes)
            require(profiles[s], 'liboqs profile unavailable: ' + s)
            scope.callback(lib.OQS_SIG_free, profiles[s])
        for width in WIDTHS:
            records, messages = transactions(width, leaves, programs)
            altered, other = transactions(width, leaves, programs, changed=True)
            require(all(messages[i:i+32] != other[i:i+32] for i in range(0, len(other), 32)), 'altered payment digest')
            for wire, expected in ((records, messages), (altered, other)):
                require(len(wire) == (COUNT//width)*(8+83*width+86), 'native transaction stride')
                actual = ct.create_string_buffer(32*COUNT)
                lib.expand(width, COUNT, wire, leafblob, actual)
                require(actual.raw == expected, 'native/Python sighash disagreement')
            signatures = {s: decode(fixtures['signatures'][str(width)][s], n*COUNT)
                          for s, (_, n) in SCHEMES.items()}

            def visit(s, rebuild, wire, expected_accepts):
                elapsed = ct.c_int64()
                accepted = lib.visit(profiles[s], width, COUNT, int(rebuild), wire, leafblob,
                                     messages, keyblobs[s], signatures[s], ct.byref(elapsed))
                require(accepted == expected_accepts, f'{s} width={width} accepted {accepted}, expected {expected_accepts}')
                return elapsed.value

            for s in SCHEMES:
                visit(s, True, altered, 0)
                visit(s, False, records, COUNT)
                visit(s, True, records, COUNT)
            if timing:
                for rnd in range(ROUNDS):
                    scheme_order = list(SCHEMES)
                    if (rnd//2) % 2:
                        scheme_order.reverse()
                    for s in scheme_order:
                        order = ('rebuilt','prepared') if rnd % 2 else ('prepared','rebuilt')
                        row = {'width': width, 'scheme': s, 'round': rnd, 'first': order[0]}
                        for mode in order:
                            row[mode+'_ns'] = visit(s, mode == 'rebuilt', records, COUNT)
                        rows.append(row)
    return rows


def replay(lib, path):
    data = json.loads(path.read_text())
    require(data['schema'] == SCHEMA and data['count'] == COUNT and data['rounds'] == ROUNDS, 'receipt schema')
    exercise(lib, data['fixtures'], False)
    require(summarize(data['raw_pairs']) == data['summary'], 'summary disagrees with raw observations')
    return data['summary']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--record', type=Path)
    mode.add_argument('--replay', type=Path)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as tmp:
        lib = build(tmp)
        if args.replay:
            summary = replay(lib, args.replay)
            print(json.dumps({'status': 'REPLAY_PASSED', 'summary': summary}))
            return
        fixtures = make_fixtures()
        rows = exercise(lib, fixtures, True)
        summary = summarize(rows)
        model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                      if line.startswith('model name')), platform.machine())
        receipt = {'schema': SCHEMA, 'count': COUNT, 'rounds': ROUNDS, 'clock': 'CLOCK_THREAD_CPUTIME_ID',
                   'machine': platform.machine(), 'cpu_model': model, 'logical_cpu': cpu,
                   'liboqs': lib.OQS_version().decode(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                   'fixtures': fixtures, 'raw_pairs': rows, 'summary': summary,
                   'scope': 'One host, synthetic prevouts, SIGHASH_DEFAULT, no annex or codesep. Native timing starts with decoded transaction fields, resolved verification keys and cached tapleaf hashes. Five component hashes are built once per transaction. Each input gets a fresh final digest. PQ checks run in stock liboqs outside Bitcoin Core.'}
        path = args.record
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, delete=False, encoding='utf-8') as f:
            stage = Path(f.name)
        try:
            stage.write_text(json.dumps(receipt, separators=(',', ':')) + '\n', encoding='utf-8')
            replay(lib, stage)
            os.replace(stage, path)
        finally:
            stage.unlink(missing_ok=True)
        print(json.dumps({'status': 'MEASURED_AND_REPLAYED', 'receipt': str(path), 'logical_cpu': cpu,
                          'cpu_model': model, 'summary': summary}))


if __name__ == '__main__':
    main()
