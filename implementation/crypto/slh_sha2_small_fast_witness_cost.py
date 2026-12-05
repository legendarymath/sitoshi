"""Compare SHA2-128s and SHA2-128f signing cost against serialized witness cost."""

import hashlib
import json
import os
import platform
import statistics
import time
from contextlib import ExitStack

import oqs


VERIFY_CMD = 'python3 implementation/crypto/slh_sha2_small_fast_witness_cost.py'
VARIANTS = ('128s', '128f')


def select_pair():
    def normalized(name):
        return ''.join(char for char in name.lower() if char.isalnum())

    enabled = {normalized(name): name for name in oqs.get_enabled_sig_mechanisms()}
    families = (
        ('liboqs SLH-DSA pure', ('slhdsapuresha2{}', 'slhdsasha2{}')),
        ('legacy liboqs SPHINCS+ simple', ('sphincssha2{}simple',)),
    )
    for family, patterns in families:
        for pattern in patterns:
            names = {v: enabled.get(pattern.format(v)) for v in VARIANTS}
            if all(names.values()):
                return family, names
    raise RuntimeError('No matched SHA2-128s/128f provider pair. Enabled names: ' + ', '.join(sorted(enabled.values())))


def witness_item(signature):
    length = len(signature)
    if length < 253:
        return bytes([length]) + signature
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if length < 1 << (8 * width):
            return bytes([marker]) + length.to_bytes(width, 'little') + signature
    raise ValueError('Witness item exceeds CompactSize range')


def digest_for(key_index, round_index):
    label = f'Sitoshi SLH SHA2 parameter comparison/{key_index}/{round_index}'
    return hashlib.sha256(label.encode('ascii')).digest()


def measure_call(fn, *args):
    start = time.perf_counter_ns()
    result = fn(*args)
    return result, time.perf_counter_ns() - start


def measure():
    family, names = select_pair()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if os.sched_getaffinity(0) != {cpu}:
        raise RuntimeError('Single-CPU affinity was not established')
    samples = {v: [] for v in VARIANTS}
    for key_index in range(3):
        with ExitStack() as stack:
            signers = {v: stack.enter_context(oqs.Signature(names[v])) for v in VARIANTS}
            verifiers = {v: stack.enter_context(oqs.Signature(names[v])) for v in VARIANTS}
            public_keys = {v: signers[v].generate_keypair() for v in VARIANTS}
            warmup = digest_for(key_index, -1)
            for v in VARIANTS:
                signature = signers[v].sign(warmup)
                if not verifiers[v].verify(warmup, signature, public_keys[v]):
                    raise ValueError(f'{names[v]} failed warmup verification')
                if verifiers[v].verify(digest_for(key_index, 0), signature, public_keys[v]):
                    raise ValueError(f'{names[v]} accepted a signature on a different message')
            for round_index in range(4):
                message = digest_for(key_index, round_index)
                order = VARIANTS if (key_index + round_index) % 2 == 0 else VARIANTS[::-1]
                for v in order:
                    signature, sign_ns = measure_call(signers[v].sign, message)
                    valid, verify_ns = measure_call(verifiers[v].verify, message, signature, public_keys[v])
                    if not valid:
                        raise ValueError(f'{names[v]} failed measured signature verification')
                    item = witness_item(signature)
                    if item[:1] != b'\xfd' or int.from_bytes(item[1:3], 'little') != len(signature) or item[3:] != signature:
                        raise ValueError(f'{names[v]} failed witness framing readback')
                    samples[v].append(dict(key=key_index, trial=round_index, sign_ns=sign_ns, verify_ns=verify_ns, pk_bytes=len(public_keys[v]), sig_bytes=len(signature), item_bytes=len(item)))

    summaries = {}
    for v in VARIANTS:
        rows = samples[v]
        if len(rows) != 12:
            raise ValueError(f'Incomplete sample set for {v}')
        widths = {(r['pk_bytes'], r['sig_bytes'], r['item_bytes']) for r in rows}
        if len(widths) != 1:
            raise ValueError(f'Inconsistent signature or key width for {v}')
        pk_bytes, sig_bytes, item_bytes = widths.pop()
        summaries[v] = dict(provider_name=names[v], pk_bytes=pk_bytes, sig_bytes=sig_bytes, witness_item_bytes=item_bytes, median_sign_ms=statistics.median(r['sign_ns'] for r in rows) / 1e6, median_verify_ms=statistics.median(r['verify_ns'] for r in rows) / 1e6)
    small, fast = (summaries[v] for v in VARIANTS)
    delta_wu = fast['witness_item_bytes'] - small['witness_item_bytes']
    # Bitcoin rounds vsize after summing all weight. Check each possible residue.
    delta_vb = [((weight + delta_wu + 3) // 4) - ((weight + 3) // 4) for weight in range(4)]
    paired_savings_ms = [(s['sign_ns'] - f['sign_ns']) / 1e6 for s, f in zip(samples['128s'], samples['128f'])]
    version = getattr(oqs, 'oqs_version', None)
    return dict(result='PASS', provider_family=family, liboqs_version=version() if callable(version) else version, architecture=platform.machine(), logical_cpu=cpu, summary=summaries, fast_minus_small_witness_wu=delta_wu, fast_minus_small_tx_vbytes_by_original_weight_mod_4=delta_vb, median_paired_signing_ms_saved_by_fast=statistics.median(paired_savings_ms), samples=samples, scope='Native RunPod signing and verification. Weight delta substitutes one framed signature with all other transaction bytes fixed. Physical signer performance and activation of a 128f spend rule require separate evidence.', verify_cmd=VERIFY_CMD)


if __name__ == '__main__':
    print(json.dumps(measure(), sort_keys=True))
