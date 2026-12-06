"""Measure the OTS public-commitment component of an R8.11 restore.

The chain count, cap and 28-byte elements match the 660-byte research signature
profile. The address encoding here is an independent timing fixture. Its
commitments are not wallet interoperability vectors. No fixture coins or
one-time signatures are created. The optional backup contains public
commitments and an authentication tag. A wallet with only its seed can
recompute every entry. The experiment measures a warm host process and warm
filesystem reads. Bitcoin block scanning and script derivation are excluded.
"""
import ctypes
import hashlib
import hmac
import json
import os
import platform
import shutil
import ssl
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'r811_restore_ots_public_commitments.json'
CHAINS, CAP, ELEMENT = 23, 3369, 28
HORIZON = 1024
MAGIC = b'R811OTS1'
PROFILE = b'Sitoshi/R811/restore-fixture/sha256-224/23x3369/v1'
NATIVE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

/* Each preimage is 0x43 || epoch_BE32 || chain_U8 || step_BE16 || value. */
int tips(uint32_t epoch, const unsigned char *seeds, unsigned char *out) {
    unsigned char block[36], digest[SHA256_DIGEST_LENGTH];
    block[0] = 0x43;
    for (unsigned j = 0; j < 4; ++j)
        block[1+j] = (unsigned char)(epoch >> (24-8*j));
    for (unsigned chain = 0; chain < 23; ++chain) {
        block[5] = (unsigned char)chain;
        memcpy(block+8, seeds+28*chain, 28);
        for (unsigned step = 0; step < 3369; ++step) {
            SHA256_CTX ctx;
            block[6] = (unsigned char)(step >> 8);
            block[7] = (unsigned char)step;
            if (!SHA256_Init(&ctx) || !SHA256_Update(&ctx, block, sizeof(block)) ||
                !SHA256_Final(digest, &ctx)) return 0;
            memcpy(block+8, digest, 28);
        }
        memcpy(out+28*chain, block+8, 28);
    }
    return 1;
}
'''


def mac(key, data):
    return hmac.digest(key, data, 'sha256')


def chain_seeds(key, epoch):
    prefix = b'start' + struct.pack('>I', epoch)
    return b''.join(mac(key, prefix + bytes([i]))[:ELEMENT] for i in range(CHAINS))


def python_tips(seeds, epoch):
    tips = bytearray()
    for chain in range(CHAINS):
        value = seeds[ELEMENT * chain:ELEMENT * (chain + 1)]
        prefix = b'C' + struct.pack('>IB', epoch, chain)
        for step in range(CAP):
            value = hashlib.sha256(prefix + step.to_bytes(2, 'big') + value).digest()[:ELEMENT]
        tips.extend(value)
    return bytes(tips)


def load_backend(tmp):
    compiler = shutil.which('cc') or shutil.which('gcc')
    if not compiler:
        raise RuntimeError('A C compiler is required for the chain benchmark')
    src, lib = tmp / 'tips.c', tmp / 'tips.so'
    src.write_text(NATIVE, encoding='ascii')
    flags = ['-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
    fn = ctypes.CDLL(str(lib)).tips
    fn.argtypes = [ctypes.c_uint32, ctypes.c_char_p, ctypes.c_void_p]
    fn.restype = ctypes.c_int

    def native_tips(seeds, epoch):
        if len(seeds) != CHAINS * ELEMENT:
            raise ValueError('wrong seed buffer length')
        out = ctypes.create_string_buffer(CHAINS * ELEMENT)
        if fn(epoch, seeds, out) != 1:
            raise RuntimeError('OpenSSL SHA-256 failed')
        return out.raw

    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return native_tips, {'compiler': version, 'flags': flags, 'source_sha256': hashlib.sha256(NATIVE.encode('ascii')).hexdigest()}


def encode_backup(key, commitments):
    body = MAGIC + struct.pack('>I', len(commitments)) + b''.join(commitments)
    return body + mac(key, PROFILE + body)


def decode_backup(key, wire, limit):
    if len(wire) < 44 or len(wire) > 44 + 32 * limit or wire[:8] != MAGIC:
        raise ValueError('backup framing')
    count = int.from_bytes(wire[8:12], 'big')
    if len(wire) != 44 + 32 * count:
        raise ValueError('backup length')
    if not hmac.compare_digest(mac(key, PROFILE + wire[:-32]), wire[-32:]):
        raise ValueError('backup authentication')
    return [wire[i:i+32] for i in range(12, 12 + 32 * count, 32)]


def check_backup(key, records):
    wire = encode_backup(key, records[:4])
    assert decode_backup(key, wire, 4) == records[:4]
    swapped = wire[:12] + wire[44:76] + wire[12:44] + wire[76:]
    controls = [(key, swapped, 4), (key, wire[:-1], 4), (key, wire+b'0', 4),
                (mac(key, b'wrong wallet'), wire, 4), (key, wire, 3)]
    for supplied_key, candidate, limit in controls:
        try:
            decode_backup(supplied_key, candidate, limit)
        except ValueError:
            continue
        raise AssertionError('invalid backup accepted')


def slh_control():
    aliases = ('SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S')
    names = {n.upper().replace('-', '_'): n for n in oqs.get_enabled_sig_mechanisms()}
    algorithm = next((names[n] for n in aliases if n in names), None)
    if algorithm is None:
        raise RuntimeError('FIPS 205 SHA2-128s mechanism required')
    samples = []
    for i in range(8):
        with oqs.Signature(algorithm) as signer:
            start = time.process_time_ns()
            pk = signer.generate_keypair()
            samples.append(time.process_time_ns() - start)
            message = b'R811/keygen-control' + bytes([i])
            sig = signer.sign(message)
            assert len(pk) == 32 and len(sig) == 7856 and signer.verify(message, sig, pk)
    return {'algorithm': algorithm, 'fresh_keygen_cpu_ns': samples,
            'median_cpu_ns': statistics.median(samples), 'verified_keys': len(samples)}


def measure(fn):
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    result = fn()
    return result, {'cpu_ns': time.process_time_ns() - cpu, 'wall_ns': time.perf_counter_ns() - wall}


def panel(tmp, derive, backup_key, size, rounds):
    reference, prep = measure(lambda: [derive(i) for i in range(size)])
    assert len(set(reference)) == size
    check_backup(backup_key, reference)
    paths, lengths, backup_build = {}, {}, {}
    for count in (size // 2, size):
        path = tmp / f'public-{size}-{count}.bin'
        def build():
            path.write_bytes(encode_backup(backup_key, reference[:count]))
        _, backup_build[str(count)] = measure(build)
        paths[count] = path
        lengths[count] = path.stat().st_size
        assert lengths[count] == 44 + 32 * count

    def restore(count):
        entries = decode_backup(backup_key, paths[count].read_bytes(), size) if count else []
        assert len(entries) == count
        entries.extend(derive(i) for i in range(count, size))
        return entries

    counts = [0, size // 2, size]
    raw = []
    for r in range(rounds):
        for count in counts[r % 3:] + counts[:r % 3]:
            recovered, timing = measure(lambda: restore(count))
            assert recovered == reference
            raw.append(dict(round=r, cached_epochs=count, **timing))
    summary = {}
    for count in counts:
        matches = [row for row in raw if row['cached_epochs'] == count]
        summary[str(count)] = {'backup_bytes': lengths.get(count, 0),
                               'recomputed_keys': size-count,
                               'median_cpu_ns': statistics.median(row['cpu_ns'] for row in matches),
                               'median_wall_ns': statistics.median(row['wall_ns'] for row in matches)}
    # Match the CPU readings within the same round before taking a ratio.
    for count in counts[1:]:
        ratios = []
        for r in range(rounds):
            paired = {row['cached_epochs']: row['cpu_ns'] for row in raw if row['round'] == r}
            ratios.append(paired[0] / paired[count])
        summary[str(count)]['median_paired_cpu_speedup'] = statistics.median(ratios)
    return {'epochs': size, 'ordered_list_sha256': hashlib.sha256(b''.join(reference)).hexdigest(),
            'uncached_reference_generation': prep, 'backup_encode_write_from_existing_keys': backup_build,
            'summary': summary, 'raw': raw}


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    seed = hashlib.sha256(PROFILE + b'/public-benchmark-seed').digest()
    chain_key, backup_key = mac(seed, PROFILE + b'/chains'), mac(seed, PROFILE + b'/backup')
    with tempfile.TemporaryDirectory(prefix='r811-ots-') as name:
        tmp = Path(name)
        native, build = load_backend(tmp)
        for epoch in (0, 1023, 65536):
            starts = chain_seeds(chain_key, epoch)
            assert native(starts, epoch) == python_tips(starts, epoch)

        def derive(epoch):
            endpoints = native(chain_seeds(chain_key, epoch), epoch)
            return hashlib.sha256(b'ots-public' + endpoints).digest()

        external = slh_control()
        panels = [panel(tmp, derive, backup_key, n, rounds) for n, rounds in ((32, 6), (HORIZON, 3))]
    report = {'status': 'PASS', 'proposal': 'sit-bip-0413-position-free-ots-sighash',
              'profile': PROFILE.decode(), 'chains': CHAINS, 'steps_per_chain': CAP,
              'bytes_per_element': ELEMENT, 'cpu': cpu, 'machine': platform.machine(),
              'platform': platform.platform(), 'python': sys.version, 'python_ssl': ssl.OPENSSL_VERSION,
              'native_build': build, 'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else None,
              'external_reference': external, 'panels': panels,
              'scope': 'Scalar native chain fixture; optional backup starts at epoch zero. Timed restore includes authenticated file reads and computation of every missing commitment. Backup creation is separate. External keygen is a fresh-key control. Results cover public commitments, excluding wallet script serialization, SLH seed reconstruction, block scanning, cold storage latency and signer-state recovery.'}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as fp:
        staged = Path(fp.name)
        json.dump(report, fp, indent=2, allow_nan=False)
        fp.write('\n')
    try:
        assert json.loads(staged.read_text(encoding='utf-8')) == report
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'full_window': panels[-1]['summary'], 'slh_keygen_cpu_ns': external['median_cpu_ns']}))


if __name__ == '__main__':
    main()
