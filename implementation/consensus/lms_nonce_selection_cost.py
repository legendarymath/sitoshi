"""Measure nonce selection for LMS_SHA256_M32_H10 with LMOTS_SHA256_N32_W8.

All keys are public deterministic test fixtures. Each leaf signs one message.
The verifier receives an ordinary serialized LMS signature and the enrolled key.
Run from the repository root with the verify command in the submission.
"""
import hashlib
import hmac
import json
import os
import platform
import ssl
import statistics
import struct
import tempfile
from pathlib import Path
from time import thread_time_ns as cpu_ns


HEIGHT = 10
LEAVES = 1 << HEIGHT
CHAINS = 34
BUDGETS = (1, 16, 256, 4096)
BATCHES = (16, 64, 256)
IDENT = hashlib.sha256(b'Sitoshi LMS nonce selection tree v1').digest()[:16]
SEED = hashlib.sha256(b'Sitoshi public LMOTS test seed v1').digest()
NONCE_KEY = hashlib.sha256(b'Sitoshi public nonce test key v1').digest()
PBLC, MESG, LEAF, INTR = (v.to_bytes(2, 'big') for v in (0x8080, 0x8181, 0x8282, 0x8383))
u32 = struct.Struct('>I').pack
u16 = struct.Struct('>H').pack
BYTE = tuple(bytes([j]) for j in range(256))
SHA = hashlib.sha256
OTS_TYPE = u32(4)
TREE_TYPE = u32(6)
SIG_BYTES = 4 + 4 + 32 + CHAINS * 32 + 4 + HEIGHT * 32
DATASET = Path('benchmarks/lms_nonce_selection_cost.json')


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def advance(prefix, value, start, stop):
    for j in range(start, stop):
        value = SHA(prefix + BYTE[j] + value).digest()
    return value


def private_chain(prefix):
    return SHA(prefix + b'\xff' + SEED).digest()


def enroll():
    nodes = [b''] * (2 * LEAVES)
    for q in range(LEAVES):
        base = IDENT + u32(q)
        ends = bytearray()
        for i in range(CHAINS):
            prefix = base + u16(i)
            ends.extend(advance(prefix, private_chain(prefix), 0, 255))
        public = SHA(base + PBLC + ends).digest()
        r = LEAVES + q
        nodes[r] = SHA(IDENT + u32(r) + LEAF + public).digest()
    for r in range(LEAVES - 1, 0, -1):
        nodes[r] = SHA(IDENT + u32(r) + INTR + nodes[2 * r] + nodes[2 * r + 1]).digest()
    return nodes, TREE_TYPE + OTS_TYPE + IDENT + nodes[1]


def select_nonce(q, message, budget):
    base = IDENT + u32(q)
    nonce_seed = hmac.digest(NONCE_KEY, base, 'sha256')
    header = base + MESG
    best = None
    first_steps = None
    for trial in range(budget):
        nonce = SHA(nonce_seed + u32(trial)).digest()
        digest = SHA(header + nonce + message).digest()
        checksum = 32 * 255 - sum(digest)
        # The 32 message chains leave c steps. The two checksum chains
        # leave 510 - high(c) - low(c), giving 510 + 255 * high(c).
        steps = 510 + 255 * (checksum >> 8)
        if trial == 0:
            first_steps = steps
        if best is None or steps < best[0]:
            best = (steps, trial, nonce, digest + u16(checksum))
    return best, first_steps


def sign_selected(q, nonce, digits, nodes):
    base = IDENT + u32(q)
    parts = [u32(q), OTS_TYPE, nonce]
    for i, digit in enumerate(digits):
        prefix = base + u16(i)
        parts.append(advance(prefix, private_chain(prefix), 0, digit))
    parts.append(TREE_TYPE)
    r = LEAVES + q
    while r > 1:
        parts.append(nodes[r ^ 1])
        r //= 2
    return b''.join(parts)


def verify(public, message, wire):
    # Parse the complete wire independently of the nonce selector. There is
    # no trial count, chosen index or expected chain cost in this interface.
    if len(public) != 56 or public[:8] != TREE_TYPE + OTS_TYPE or len(wire) != SIG_BYTES:
        return False, 0
    q = int.from_bytes(wire[:4], 'big')
    tree_offset = 40 + 32 * CHAINS
    if q >= LEAVES or wire[4:8] != OTS_TYPE or wire[tree_offset:tree_offset + 4] != TREE_TYPE:
        return False, 0
    ident = public[8:24]
    base = ident + wire[:4]
    digest = SHA(base + MESG + wire[8:40] + message).digest()
    digits = digest + u16(sum(255 - b for b in digest))
    key_hash = SHA(base + PBLC)
    steps = 0
    for i, start in enumerate(digits):
        offset = 40 + 32 * i
        key_hash.update(advance(base + u16(i), wire[offset:offset + 32], start, 255))
        steps += 255 - start
    r = LEAVES + q
    node = SHA(ident + u32(r) + LEAF + key_hash.digest()).digest()
    for offset in range(tree_offset + 4, len(wire), 32):
        sibling = wire[offset:offset + 32]
        children = sibling + node if r & 1 else node + sibling
        r //= 2
        node = SHA(ident + u32(r) + INTR + children).digest()
    return hmac.compare_digest(node, public[24:]), steps


def controls(public, message, wire):
    cases = [(message + b'!', wire), (message, wire[:-1]), (message, wire + b'\x00')]
    for offset in (3, 7, 8, 40, 40 + 32 * CHAINS + 3, len(wire) - 1):
        changed = bytearray(wire)
        changed[offset] ^= 1
        cases.append((message, bytes(changed)))
    check(all(not verify(public, msg, sig)[0] for msg, sig in cases), 'altered signature accepted')
    return len(cases)


def write_receipt(receipt):
    encoded = (json.dumps(receipt, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as tmp:
        tmp_path = Path(tmp.name)
        try:
            tmp.write(encoded)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp.close()
            tmp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp_path, DATASET)
    finally:
        tmp_path.unlink(missing_ok=True)
    return SHA(encoded).hexdigest()


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    enrollment_start = cpu_ns()
    nodes, public = enroll()
    enrollment_ns = cpu_ns() - enrollment_start
    corpus = {b: [] for b in BUDGETS}
    records = {b: [] for b in BUDGETS}
    used = set()
    negative_cases = 0
    for payment in range(256):
        message = SHA(b'Sitoshi LMS payment fixture v1' + u32(payment)).digest()
        for shift in range(len(BUDGETS)):
            policy = (payment + shift) % len(BUDGETS)
            budget = BUDGETS[policy]
            q = len(BUDGETS) * payment + policy
            check(q not in used, 'one-time leaf reused')
            used.add(q)
            begin = cpu_ns()
            (predicted, trial, nonce, digits), first = select_nonce(q, message, budget)
            selected = cpu_ns()
            wire = sign_selected(q, nonce, digits, nodes)
            signed = cpu_ns()
            ok, measured = verify(public, message, wire)
            check(ok and measured == predicted and predicted <= first, 'chain accounting or root mismatch')
            check(measured + sum(digits) == CHAINS * 255, 'signer/verifier step accounting')
            check(len(wire) == SIG_BYTES and (budget != 1 or trial == 0), 'baseline or framing')
            if payment == 0:
                negative_cases += controls(public, message, wire)
            records[budget].append({'payment': payment, 'leaf': q, 'chosen_trial_zero_based': trial,
                                    'first_candidate_verify_steps': first, 'verify_steps': measured,
                                    'sign_steps': sum(digits), 'select_cpu_ns': selected - begin,
                                    'sign_selected_cpu_ns': signed - selected, 'wire_bytes': len(wire),
                                    'wire_sha256': SHA(wire).hexdigest()})
            corpus[budget].append((message, wire))
    check(used == set(range(LEAVES)), 'leaf coverage')
    rows = []
    for count in BATCHES:
        samples = {b: [] for b in BUDGETS}
        for repeat in range(5):
            for shift in range(len(BUDGETS)):
                budget = BUDGETS[(repeat + shift) % len(BUDGETS)]
                batch = corpus[budget][:count]
                begin = cpu_ns()
                for message, wire in batch:
                    if not verify(public, message, wire)[0]:
                        raise RuntimeError('timed verifier rejected enrolled signature')
                samples[budget].append(cpu_ns() - begin)
        for budget in BUDGETS:
            group = records[budget][:count]
            wallet_ns = sum(r['select_cpu_ns'] + r['sign_selected_cpu_ns'] for r in group)
            median_ns = statistics.median(samples[budget])
            rows.append({'payments': count, 'candidate_budget': budget,
                         'ordinary_signature_bytes': sum(r['wire_bytes'] for r in group),
                         'first_candidate_steps_saved_on_same_leaves': sum(r['first_candidate_verify_steps'] - r['verify_steps'] for r in group),
                         'verify_steps': sum(r['verify_steps'] for r in group), 'wallet_cpu_ns': wallet_ns,
                         'verify_cpu_ns_samples': samples[budget], 'median_verify_cpu_ns': median_ns,
                         'wallet_plus_median_verify_cpu_ns': wallet_ns + median_ns})
    receipt = {'status': 'PASS', 'cpu': cpu, 'platform': platform.platform(), 'python': platform.python_version(),
               'openssl': ssl.OPENSSL_VERSION, 'source_sha256': SHA(Path(__file__).read_bytes()).hexdigest(),
               'enrolled_public_key_hex': public.hex(), 'enrollment_cpu_ns': enrollment_ns,
               'unique_leaves_signed': len(used), 'negative_controls_rejected': negative_cases,
               'scope': 'One deterministic H10 tree, identical messages across four disjoint leaf sets. Ordinary LMS signatures with complete paths. Times are Python host thread CPU time. Candidate selection biases the nonce distribution. The experiment measures honest signing and verification costs. It does not establish a security reduction, a consensus work bound, wallet rollback safety or independent implementation conformance.',
               'batches': rows, 'signatures_by_candidate_budget': records}
    digest = write_receipt(receipt)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET), 'sha256': digest,
                      'negative_controls_rejected': negative_cases, 'batches': rows}, sort_keys=True))


if __name__ == '__main__':
    main()
