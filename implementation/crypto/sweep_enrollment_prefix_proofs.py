"""Authenticated host storage for the S15 and R-DESC enrollment lookups.

Index each enrolled deposit by its 36 wire bytes: funding txid followed by
little-endian vout. All outputs of a transaction therefore share one prefix.
A signer can check that an outpoint is unused, that it belongs to its pin, or
that no enrolled outpoint has a given funding txid. The last query starts at
an empty subtree of height 32. Checking one selected vout is insufficient.

The device starts with a trusted root and a locally approved cohort and pin.
It computes a replacement root privately before publishing the entire update.
Durable, rollback-resistant publication and serialization with signature
release are device requirements. This program measures the authenticated
index only. The digest used as a fixture pin does not define an R5 wire format.
"""
import hashlib
import json
import platform
import statistics
import sys
import time


HEIGHT = 288


def digest(data):
    return hashlib.sha256(data).digest()


def branch(left, right):
    return digest(b'\x02' + left + right)


EMPTY = [digest(b'\x00')]
for _ in range(HEIGHT):
    EMPTY.append(branch(EMPTY[-1], EMPTY[-1]))


class Refused(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def occupied(outpoint, pin):
    require(len(outpoint) == 36 and len(pin) == 32, 'leaf width')
    return digest(b'\x01' + outpoint + pin)


class HostIndex:
    def __init__(self):
        self.nodes = {}

    @property
    def root(self):
        return self.nodes.get((HEIGHT, 0), EMPTY[HEIGHT])

    def proof(self, key):
        require(len(key) in (32, 36), 'query width')
        level = HEIGHT - 8 * len(key)
        index = int.from_bytes(key, 'big')
        bitmap = 0
        siblings = bytearray()
        for bit in range(8 * len(key)):
            sibling = self.nodes.get((level, index ^ 1), EMPTY[level])
            if sibling != EMPTY[level]:
                bitmap |= 1 << bit
                siblings.extend(sibling)
            level += 1
            index >>= 1
        return bitmap.to_bytes(len(key), 'little') + siblings

    def put(self, outpoint, pin):
        index = int.from_bytes(outpoint, 'big')
        value = occupied(outpoint, pin)
        for level in range(HEIGHT):
            self.nodes[level, index] = value
            sibling = self.nodes.get((level, index ^ 1), EMPTY[level])
            value = branch(sibling, value) if index & 1 else branch(value, sibling)
            index >>= 1
        self.nodes[HEIGHT, 0] = value


def fold(key, value, proof, replacement=None):
    """Device-side wire reader. Consume exactly one canonical proof."""
    width = len(key)
    require(width in (32, 36) and len(proof) >= width, 'proof header')
    bits = int.from_bytes(proof[:width], 'little')
    require(len(proof) == width + 32 * bits.bit_count(), 'proof size')
    index = int.from_bytes(key, 'big')
    offset = width
    for level in range(HEIGHT - 8 * width, HEIGHT):
        sibling = EMPTY[level]
        if bits & 1:
            sibling = proof[offset:offset + 32]
            require(sibling != EMPTY[level], 'explicit default')
            offset += 32
        if index & 1:
            value = branch(sibling, value)
            if replacement is not None:
                replacement = branch(sibling, replacement)
        else:
            value = branch(value, sibling)
            if replacement is not None:
                replacement = branch(replacement, sibling)
        bits >>= 1
        index >>= 1
    return value, replacement


def check(root, key, value, proof):
    calculated, _ = fold(key, value, proof)
    require(calculated == root, 'index root')


def check_funding_absent(root, txid, proof):
    require(len(txid) == 32, 'funding txid width')
    check(root, txid, EMPTY[32], proof)


def enroll(root, roots, pin, proofs):
    require(len(roots) > 0 and list(roots) == sorted(set(roots)), 'cohort order')
    require(len(roots) == len(proofs), 'cohort proof count')
    for outpoint, proof in zip(roots, proofs):
        old, updated = fold(outpoint, EMPTY[0], proof, occupied(outpoint, pin))
        require(old == root, 'index root')
        root = updated
    return root


def refused(reason, function, *args):
    try:
        function(*args)
    except Refused as exc:
        if str(exc) == reason:
            return
        raise
    raise AssertionError('expected refusal: ' + reason)


def median_cpu_ns(function, *args):
    function(*args)
    samples = []
    for _ in range(31):
        start = time.thread_time_ns()
        function(*args)
        samples.append(time.thread_time_ns() - start)
    return int(statistics.median(samples))


def run():
    host = HostIndex()
    root = host.root
    rows = []
    absent_txid = digest(b'unrelated funding transaction')
    for cohort in range(64):
        txids = [digest(b'funding' + (4 * cohort + i).to_bytes(4, 'big')) for i in range(4)]
        roots = sorted(txid + vout.to_bytes(4, 'little') for txid in txids for vout in (0, 257))
        pin = digest(b'fixture cohort' + b''.join(roots))
        previous_root = root
        previous_absence = host.proof(txids[0])
        check_funding_absent(previous_root, txids[0], previous_absence)
        proofs = []
        for outpoint in roots:
            proofs.append(host.proof(outpoint))
            host.put(outpoint, pin)
        root = enroll(previous_root, roots, pin, proofs)
        if root != host.root:
            raise AssertionError('device and host root disagree')
        if cohort + 1 not in (1, 8, 64):
            continue

        member = roots[0]
        member_value = occupied(member, pin)
        member_proof = host.proof(member)
        empty_proof = host.proof(absent_txid)
        spare_output = txids[0] + (1).to_bytes(4, 'little')
        check(root, spare_output, EMPTY[0], host.proof(spare_output))
        refused('index root', check_funding_absent, root, txids[0], host.proof(txids[0]))
        refused('index root', check_funding_absent, root, txids[0], previous_absence)
        refused('index root', check, root, member, occupied(member, digest(b'other pin')), member_proof)
        refused('index root', enroll, root, roots, pin, proofs)
        refused('cohort proof count', enroll, previous_root, roots, pin, proofs[:-1])
        refused('proof size', check, root, member, member_value, member_proof[:-1])
        refused('proof size', check_funding_absent, root, absent_txid, empty_proof + b'x')
        damaged_last = proofs[-1] + b'x'
        refused('proof size', enroll, previous_root, roots, pin, proofs[:-1] + [damaged_last])
        replayed = enroll(previous_root, roots, pin, proofs)
        if replayed != root:
            raise AssertionError('retry from unchanged anchor differs')
        rows.append({
            'enrolled_outpoints': 8 * (cohort + 1),
            'enrollment_proof_bytes_for_latest_eight': sum(map(len, proofs)),
            'one_membership_proof_bytes': len(member_proof),
            'one_absent_funding_txid_proof_bytes': len(empty_proof),
            'membership_median_thread_ns': median_cpu_ns(check, root, member, member_value, member_proof),
            'funding_absence_median_thread_ns': median_cpu_ns(check_funding_absent, root, absent_txid, empty_proof),
            'eight_insertions_median_thread_ns': median_cpu_ns(enroll, previous_root, roots, pin, proofs),
            'index_root': root.hex(),
        })

    empty_txid_proof = bytes(32)
    redundant_proof = bytes([1]) + bytes(31) + EMPTY[32]
    check_funding_absent(EMPTY[HEIGHT], absent_txid, empty_txid_proof)
    refused('explicit default', check_funding_absent, EMPTY[HEIGHT], absent_txid, redundant_proof)
    return {
        'schema': 'sitoshi/sweep-enrollment-prefix-proofs/1',
        'rows': rows,
        'clock': 'thread_time_ns',
        'samples_per_reported_median': 31,
        'python': sys.version.split()[0],
        'machine': platform.machine(),
        'scope': 'Deterministic synthetic outpoints on the host CPU. Sizes count index proofs only. The index assumes a current device-held root. Flash persistence, concurrent signature release, R5 integration and physical signer measurements remain open.'
    }


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
