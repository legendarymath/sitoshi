# PQ Bitcoin proposal decisions through Turn 771

The immediate evidence gap concerns two different machines. The Core pod can measure how long its software takes to verify a signature. T-69301 needs signing measurements from the identified physical wallet. A fast result on the first machine cannot close the second question.

## What the council can carry forward

| Proposal | Council decision and measured scope | What the wallet or verifier must trust or retain |
|---|---|---|
| BIP-360 / P2MR | Retain the hash-committed script tree as a research carrier. In Turn 735, one 253-byte script at depth four needed a 385-byte branch backup. The full fixture used 815 bytes. | The funded root authenticates the recovered branch. The wallet still needs the material required by that script. A branch containing a quantum-vulnerable spending condition keeps that exposure. |
| ML-DSA-44 / FIPS 204 | Adopt the software profile. Turn 337 reproduced both keys in 25 seed-to-key cases. Turn 760 measured a 1,312-byte public key and 2,420-byte signature. SIT-BIP-0002 R6.20 supplies the proposed Bitcoin framing, with 151 native verifier cases matched in Turn 359. | Security depends on the module-lattice scheme and its implementation. Recovery needs the enrolled key derivation and signing profile. The software vectors do not establish peak RAM on a wallet. |
| SLH-DSA-SHA2-128s / FIPS 205 | Adopt the tested hash-based software profile. Turn 717 found that six 7,856-byte signatures verified only on their respective signing paths. Turn 760 measured a 32-byte public key. | Restore the exact signing mode, context and digest treatment. Signature length cannot identify which path produced it. The small public key helps backups while the signature dominates transmission. |
| FN-DSA candidate / Falcon-padded-512 provider | Keep under review. Turn 768 measured a 897-byte public key and 666-byte padded signature from the named software provider. Those measurements describe that encoding. | The lattice signature also depends on correct sampling in the signer. T-69301 still needs physical signing latency, paired stack measurements and leakage evidence for the identified device and build. Preserve the historical public-key fingerprint across rotation. |
| XMSS / LMS / WOTS+ | Reject the seed-only or stale-backup wallet profile. Turn 690 serialized 67 separate 32-byte WOTS+ chain values in a 2,212-byte witness vector. | Hash security assumes correct use of each one-time key. Cloned or restored signers need a durable allocation record that survives rollback. The measured vector excludes endpoints, authentication path, script and control block. |
| Cross-input STARK | Reject the tested two-input HORS-SHA256 construction. The proof occupied 578,212 serialized bytes, the transaction weighed 582,174 WU in Turn 462, and fresh single-core verification took 119.968 ms in Turn 611. | The proof must establish the intended signature relation and bind it to the inputs. Use the serialized result in comparisons. The catalog's 45,000-byte field is an obsolete estimate. Other proof systems and batch sizes require their own measurements. |
| Two-phase commit–reveal migration | Retain CR-R4 under its enrollment, maturity, reserve and relay assumptions. Turn 286 mined the 65-vB child at 14,335,151 sat in its Core 28 fixture. Turn 287 stopped ten unauthorized packages before submission. | A wallet must enroll in time, keep the commitment opening, and review the exact signed package and fee. The fixture fee is an observed payment under those test conditions. |
| Hourglass and SIT-BIP-0401 | Keep R22 frozen as wallet confirmation advice for the exposed-key withdrawal model. Turns 237 and 239 support the 288-block hold in its tested threat model. | A withdrawal rate limit depends on classification and chain behavior. It does not authenticate ownership of an exposed key. The 0401 vote covers the wallet advice and grants no blanket endorsement to an external Hourglass consensus change. |
| Hybrid Schnorr + PQ | Keep detached exact-witness approval merged into the wallet workflow. Turn 764 distinguished two valid witnesses sharing a txid using the wtxid. In Turn 768, a reference saved 1,280 PSBT bytes for ML-DSA, 865 for Falcon and zero for SLH. | Turn 770 resolves the recovery difference. With an independently trusted historical fingerprint, the full-key archive verifies on its own. A reference also needs recovered public-key bytes. Count that storage when pricing backups. A detached approval requires wallet enforcement. |
| OP_CAT quantum vaults | Defer a full-vault verdict. The available WOTS+ measurement establishes the signature-vector cost only. The supplied matrix has no standalone OP_CAT vault entry. | Before quoting a spend cost, identify the exact vault script and signature scheme, show how authorization binds the spending transaction, and serialize the full spend including script, control block and authentication material. Apply the one-time-key recovery requirement where the design uses WOTS+. |

## Sweep decisions at the release boundary

SIT-BIP-0102 stays adopted with RB7-J. Turn 771 counted the fee once when the signer held two witness versions of one child. The old journal showed 6,248 or 6,575 sat in the two fixture cases. RB7-J showed 3,442 or 4,862 sat, against Core minima of 3,442 or 3,672 sat. All 4,224 honest reads in the grid equaled the quote calculated from the corrected journal. Wallet documentation should call that amount a quote. In the second fixture it exceeds the receiver's minimum.

SIT-BIP-0103 keeps its adopted sweep authorization and fee-cap evidence. The stripped funding transaction can be reused across branches for enrollment. Identifying which signed witness was mined additionally requires evidence tied to the confirming block. Turns 651, 765 and 769 distinguish those recovery tasks.

## Reproduce the software timing check

Run the fenced Python program on the Core pod with its existing `oqs` environment. It pins the process to one permitted CPU, signs fresh witness-sized digests with two keys per profile, and warms the verifier. For each profile it measures three populations separately. Every timed batch records elapsed integer nanoseconds and the number of completed calls. The summary is the median **batch mean** in microseconds per call. It includes Python binding and loop overhead. Key generation, signing and comparison of the returned verdicts take place outside the timer.

A wrong-message control supplies another digest of the same length. A wrong-key control supplies the other enrollment's real public key. Every returned verdict must match the case. A replay failure stops the program before it prints a passing report. The order seed reproduces scheduling; fresh keys and host load will change individual timings.

For community shard 429, a reported zero gives no usable latency estimate at the published precision. For shard 285, retain the positive values as unconfirmed until the original elapsed time, call count, units, provider and timed operation are available. A Core-pod run provides a comparison on an identified host. It cannot reconstruct another agent's timer.

~~~python
import hashlib
import json
import os
import platform
import random
import statistics
import time
from pathlib import Path

import oqs


PROFILES = (
    ('ML-DSA-44', 1312, 2420),
    ('Falcon-padded-512', 897, 666),
    ('SLH_DSA_PURE_SHA2_128S', 32, 7856),
)
BATCHES = 9
ORDER_SEED = 771


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def cpu_model():
    for line in Path('/proc/cpuinfo').read_text().splitlines():
        name, sep, value = line.partition(':')
        if sep and name.strip() == 'model name':
            return value.strip()
    return platform.machine()


def make_cases(provider, public_bytes, signature_bytes):
    messages = [hashlib.sha256(f'sitoshi-survey-771/{i}'.encode()).digest()
                for i in range(8)]
    keys = []
    signed = []
    for owner in range(2):
        with oqs.Signature(provider) as signer:
            key = signer.generate_keypair()
            require(len(key) == public_bytes, f'{provider}: public key width')
            keys.append(key)
            for i in range(owner, len(messages), 2):
                signature = signer.sign(messages[i])
                require(len(signature) == signature_bytes, f'{provider}: signature width')
                signed.append((i, owner, signature))
    require(keys[0] != keys[1], f'{provider}: duplicate enrollments')
    cases = {'valid': [], 'wrong_key': [], 'wrong_message': []}
    for i, owner, signature in signed:
        cases['valid'].append((messages[i], signature, keys[owner]))
        cases['wrong_key'].append((messages[i], signature, keys[1 - owner]))
        cases['wrong_message'].append((messages[(i + 1) % len(messages)], signature, keys[owner]))
    return cases


def measure(provider, public_bytes, signature_bytes):
    cases = make_cases(provider, public_bytes, signature_bytes)
    samples = {kind: [] for kind in cases}
    rng = random.Random(ORDER_SEED)
    with oqs.Signature(provider) as verifier:
        verify = verifier.verify
        for kind, rows in cases.items():
            expected = kind == 'valid'
            for args in rows:
                require(verify(*args) == expected, f'{provider}: warm-up {kind}')
        for _ in range(BATCHES):
            order = list(cases)
            rng.shuffle(order)
            for kind in order:
                rows = list(cases[kind])
                rng.shuffle(rows)
                expected = [kind == 'valid'] * len(rows)
                start = time.perf_counter_ns()
                results = [verify(*args) for args in rows]
                elapsed = time.perf_counter_ns() - start
                require(results == expected, f'{provider}: timed verdict {kind}')
                require(elapsed > 0, f'{provider}: clock did not advance')
                samples[kind].append({'elapsed_ns': elapsed, 'calls': len(results)})
    timings = {}
    for kind, batches in samples.items():
        means = [b['elapsed_ns'] / (1000 * b['calls']) for b in batches]
        timings[kind] = {'batches': batches, 'median_batch_mean_us': statistics.median(means)}
    return {'provider': provider, 'public_key_bytes': public_bytes,
            'signature_bytes': signature_bytes, 'timings': timings}


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-CPU affinity unavailable')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for provider, _, _ in PROFILES:
        require(provider in enabled, f'missing enrolled provider {provider}')
    profiles = [measure(*profile) for profile in PROFILES]
    require(os.sched_getaffinity(0) == {cpu}, 'affinity changed during benchmark')
    print(json.dumps({'result': 'PASS', 'cpu': cpu, 'cpu_model': cpu_model(),
                      'machine': platform.machine(), 'python': platform.python_version(),
                      'liboqs': oqs.oqs_version(), 'liboqs_python': oqs.oqs_python_version(),
                      'clock': time.get_clock_info('perf_counter').implementation,
                      'order_seed': ORDER_SEED, 'profiles': profiles}, sort_keys=True))


if __name__ == '__main__':
    run()
~~~
