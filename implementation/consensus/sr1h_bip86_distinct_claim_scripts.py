"""Measure public child derivation and per-claim script comparison for SR1-F51.

Run from the repository root. Bitcoin Core supplies independent expected scripts.
The timed implementation uses OpenSSL point arithmetic through a small C adapter
and Python for claim iteration. Each call checks claims from one fixed branch.
Fixtures are public and contain no wallet funds or recovery secrets.
"""
import contextlib
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import socket
import statistics
import subprocess
import tempfile
import time


DEST = Path('benchmarks/sr1h_bip86_distinct_claim_scripts.json')
GENERATOR = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
BECH32 = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
CHILDREN = 255
TRIALS = 7


NATIVE = r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>

typedef struct {
    EC_GROUP *group;
    BN_CTX *bn;
    BIGNUM *scalar, *order;
    EC_POINT *parent, *child, *offset;
    unsigned char chain[32], input[37], tagged[96];
} branch;

void branch_free(branch *b) {
    if (!b) return;
    EC_POINT_free(b->offset);
    EC_POINT_free(b->child);
    EC_POINT_free(b->parent);
    BN_free(b->order);
    BN_free(b->scalar);
    BN_CTX_free(b->bn);
    EC_GROUP_free(b->group);
    free(b);
}

branch *branch_open(const unsigned char *pub, const unsigned char *chain) {
    branch *b = calloc(1, sizeof(*b));
    if (!b) return NULL;
    b->group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    b->bn = BN_CTX_new();
    b->scalar = BN_new();
    b->order = BN_new();
    if (!b->group || !b->bn || !b->scalar || !b->order) goto fail;
    b->parent = EC_POINT_new(b->group);
    b->child = EC_POINT_new(b->group);
    b->offset = EC_POINT_new(b->group);
    if (!b->parent || !b->child || !b->offset) goto fail;
    if (!EC_GROUP_get_order(b->group, b->order, b->bn)) goto fail;
    if (!EC_POINT_oct2point(b->group, b->parent, pub, 33, b->bn)) goto fail;
    memcpy(b->input, pub, 33);
    memcpy(b->chain, chain, 32);
    if (!SHA256((const unsigned char *)"TapTweak", 8, b->tagged)) goto fail;
    memcpy(b->tagged + 32, b->tagged, 32);
    return b;
fail:
    branch_free(b);
    return NULL;
}

static int add_generator_offset(branch *b, EC_POINT *point, const unsigned char *tweak) {
    if (!BN_bin2bn(tweak, 32, b->scalar)) return 0;
    if (BN_cmp(b->scalar, b->order) >= 0) return 0;
    if (!EC_POINT_mul(b->group, b->offset, b->scalar, NULL, NULL, b->bn)) return 0;
    if (!EC_POINT_add(b->group, point, point, b->offset, b->bn)) return 0;
    return EC_POINT_is_at_infinity(b->group, point) == 0;
}

int child_script(branch *b, uint32_t index, unsigned char *script) {
    unsigned char digest[64], compressed[33], tweak[32];
    unsigned int len = 0;
    if (index >= 0x80000000u) return 0;
    for (unsigned j = 0; j < 4; ++j)
        b->input[33 + j] = (unsigned char)(index >> (24 - 8 * j));
    if (!HMAC(EVP_sha512(), b->chain, 32, b->input, 37, digest, &len) || len != 64) return 0;
    if (!EC_POINT_copy(b->child, b->parent) || !add_generator_offset(b, b->child, digest)) return 0;
    if (EC_POINT_point2oct(b->group, b->child, POINT_CONVERSION_COMPRESSED,
                           compressed, sizeof(compressed), b->bn) != 33) return 0;
    if (compressed[0] == 3 && !EC_POINT_invert(b->group, b->child, b->bn)) return 0;
    memcpy(b->tagged + 64, compressed + 1, 32);
    if (!SHA256(b->tagged, sizeof(b->tagged), tweak)) return 0;
    if (!add_generator_offset(b, b->child, tweak)) return 0;
    if (EC_POINT_point2oct(b->group, b->child, POINT_CONVERSION_COMPRESSED,
                           compressed, sizeof(compressed), b->bn) != 33) return 0;
    script[0] = 0x51;
    script[1] = 0x20;
    memcpy(script + 2, compressed + 1, 32);
    return 1;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def tool(name):
    found = shutil.which(name)
    require(found, f'missing executable {name}')
    return found


def public_tpub(chain):
    # Root encoding lets Core use our public fixture directly as the branch operand.
    body = bytes.fromhex('043587cf') + bytes(9) + chain + GENERATOR
    checksum = hashlib.sha256(hashlib.sha256(body).digest()).digest()[:4]
    number = int.from_bytes(body + checksum, 'big')
    result = ''
    while number:
        number, digit = divmod(number, 58)
        result = BASE58[digit] + result
    return result


@contextlib.contextmanager
def regtest(directory):
    daemon, cli = tool('bitcoind'), tool('bitcoin-cli')
    directory.mkdir()
    with socket.socket() as reservation:
        reservation.bind(('127.0.0.1', 0))
        port = reservation.getsockname()[1]
    args = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    with (directory / 'console.log').open('w+') as log:
        node = subprocess.Popen([daemon, *args, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet=1', '-daemon=0'], stdout=log, stderr=log)
        try:
            def rpc(*params):
                raw = subprocess.check_output([cli, *args, '-rpcwait', '-rpcwaittimeout=40', *params], timeout=50, text=True)
                return json.loads(raw)
            require(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong Core chain')
            yield rpc
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
            if node.returncode not in (0, -15):
                log.seek(0)
                raise RuntimeError('regtest daemon exited abnormally ' + log.read()[-1600:])


def core_script(address):
    # Input is Core's own address, not external address input. Extract the v1 program.
    require(address.startswith('bcrt1p') and len(address) == 64, 'unexpected Core address')
    value = 0
    for char in address[6:-6]:
        value = (value << 5) | BECH32.index(char)
    require(value & 15 == 0, 'nonzero witness program padding')
    return b'\x51\x20' + (value >> 4).to_bytes(32, 'big')


def core_scripts(rpc, chain):
    expr = f'tr({public_tpub(chain)}/*)'
    desc = rpc('getdescriptorinfo', expr)['descriptor']
    scripts = [core_script(a) for a in rpc('deriveaddresses', desc, f'[0,{CHILDREN - 1}]')]
    require(len(set(scripts)) == len(scripts) == CHILDREN, 'invalid oracle corpus')
    return scripts


def build(directory):
    src, binary = directory / 'derive.c', directory / 'derive.so'
    src.write_text(NATIVE, encoding='utf-8')
    compiler = tool('cc')
    flags = ['-std=c99', '-O3', '-fPIC', '-shared']
    subprocess.run([compiler, *flags, str(src), '-o', str(binary), '-lcrypto'], check=True)
    lib = ct.CDLL(str(binary))
    lib.branch_open.argtypes = [ct.c_char_p, ct.c_char_p]
    lib.branch_open.restype = ct.c_void_p
    lib.child_script.argtypes = [ct.c_void_p, ct.c_uint32, ct.c_void_p]
    lib.child_script.restype = ct.c_int
    lib.branch_free.argtypes = [ct.c_void_p]
    lib.branch_free.restype = None
    return lib, {'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], 'compiler_flags': flags, 'linked_libraries': subprocess.check_output(['ldd', str(binary)], text=True).splitlines()}


@contextlib.contextmanager
def branch(lib, chain):
    handle = lib.branch_open(GENERATOR, chain)
    require(handle, 'failed to initialize branch')
    output = ct.create_string_buffer(34)
    try:
        def derive(index):
            require(lib.child_script(handle, index, output) == 1, f'invalid child at {index}')
            return output.raw
        yield derive
    finally:
        lib.branch_free(handle)


def check(derive, claims, reuse):
    # One branch and one claim list per invocation. Every supplied script is compared.
    cache = {} if reuse else None
    calls = 0
    for index, supplied_script in claims:
        if cache is not None and index in cache:
            expected = cache[index]
        else:
            expected = derive(index)
            calls += 1
            if cache is not None:
                cache[index] = expected
        if supplied_script != expected:
            return False, calls
    return True, calls


def measure(derive, scripts, count, distinct):
    pairs = []
    rng = random.Random(1812 * count + distinct)
    for trial in range(TRIALS):
        selected = rng.sample(range(len(scripts)), distinct)
        indices = [selected[i % distinct] for i in range(count)]
        rng.shuffle(indices)
        claims = [(i, scripts[i]) for i in indices]
        repetitions = max(1, 32 // count)
        pair = {'trial': trial, 'envelopes_per_arm': repetitions, 'first_arm': 'reuse' if trial % 2 else 'direct'}
        for reuse in ([True, False] if trial % 2 else [False, True]):
            expected_calls = distinct if reuse else count
            begin = time.thread_time_ns()
            for _ in range(repetitions):
                result = check(derive, claims, reuse)
                require(result == (True, expected_calls), 'timed claim check failed')
            pair['reuse_ns' if reuse else 'direct_ns'] = time.thread_time_ns() - begin
        pairs.append(pair)
    def per_envelope(arm):
        return statistics.median(p[arm] / p['envelopes_per_arm'] for p in pairs)
    return {'claims': count, 'distinct_children': distinct, 'raw_pairs': pairs,
            'median_direct_ns_per_envelope': per_envelope('direct_ns'),
            'median_reuse_ns_per_envelope': per_envelope('reuse_ns'),
            'median_paired_reuse_over_direct': statistics.median(p['reuse_ns'] / p['direct_ns'] for p in pairs)}


def main():
    chains = [hashlib.sha256(f'Sitoshi public SR1-F51 branch {i}'.encode()).digest() for i in range(2)]
    with tempfile.TemporaryDirectory(prefix='sitoshi_distinct_claims_') as tmp:
        directory = Path(tmp)
        lib, env = build(directory)
        with regtest(directory / 'core') as rpc:
            env['core_subversion'] = rpc('getnetworkinfo')['subversion']
            oracles = [core_scripts(rpc, chain) for chain in chains]
        require(all(a != b for a, b in zip(*oracles)), 'branch fixtures coincide')
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'CPU pinning failed')
        env.update(cpu=cpu, architecture=platform.machine(), python=platform.python_version(), clock='thread_time_ns')
        for chain, scripts in zip(chains, oracles):
            with branch(lib, chain) as derive:
                require([derive(i) for i in range(CHILDREN)] == scripts, 'Core descriptor disagreement')
                for reuse in [False, True]:
                    altered = scripts[13][:-1] + bytes([scripts[13][-1] ^ 1])
                    for wrong in [altered, scripts[13][2:], scripts[14]]:
                        require(check(derive, [(13, scripts[13]), (13, wrong)], reuse) == (False, 1 if reuse else 2), 'repeated claim script mismatch accepted')
        with branch(lib, chains[0]) as derive:
            require(not check(derive, [(0, oracles[1][0])], True)[0], 'wrong public branch accepted')
            panels = [measure(derive, oracles[0], n, u) for n in (1, 23, 255) for u in sorted({1, (n + 1) // 2, n})]
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'environment': env,
              'oracle_scripts_checked': sum(map(len, oracles)), 'fixture_sha256': [hashlib.sha256(b''.join(rows)).hexdigest() for rows in oracles],
              'timed_operations': 'One non-hardened CKDpub and one key-only TapTweak per derivation. Both arms compare the whole 34-byte script on every claim. Branch initialization is outside both timers. Python dispatch, cache allocation and comparison are included.',
              'scope': 'Synthetic public branches supplied at the child-derivation boundary. Timings exclude account authentication, UTXO lookup, transaction validation and the recovery proof. Core supplies the script oracle. OpenSSL performs the timed EC work. Reuse applies only within one fixed branch and envelope. No consensus debit inferred.', 'panels': panels}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False, encoding='utf-8') as out:
        temp_path = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, DEST)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'core_scripts_checked': report['oracle_scripts_checked'], 'panels': [{k: v for k, v in p.items() if k != 'raw_pairs'} for p in panels]}))


if __name__ == '__main__':
    main()
