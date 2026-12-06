"""Check transaction-local W10 sharing across workers and update the archival draft."""
import hashlib
import json
import os
import re
import stat
import struct
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from z3 import If, Int, Or, Solver, Sum, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf'
CPU = ROOT / 'benchmarks/pq_mixed_tapsighash_midstate_cpu.json'
PUBLIC_SHA = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
CPU_SHA = '54065ee881f98037ddb8bd20f16110735647fb268e291a49579518e0844aad94'
HASH_TYPES = (0, 1, 2, 3, 0x81, 0x82, 0x83)
TAG = hashlib.sha256(b'TapSighash').digest() * 2
TAG_STATE = hashlib.sha256(TAG)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def check_receipts():
    for path, expected in ((PUBLIC, PUBLIC_SHA), (CPU, CPU_SHA)):
        require(digest(path.read_bytes()).hex() == expected, f'Unexpected receipt: {path.name}')
    cmd = [sys.executable, str(FORMAL / 'release_bip341_four_midstates_z3.py')]
    run = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^\s*(?=\{)', run.stdout):
        try:
            row, _ = decoder.raw_decode(run.stdout[start.end():])
        except ValueError:
            continue
        if row.get('status') != 'PASS' or 'mixed_transactions' not in row:
            continue
        require(row['core_vectors']['matched'] == 7, 'Core vector count changed')
        proofs = row['proofs']
        require(len(proofs) >= 3 and all(v == 'unsat' for v in proofs.values()), 'Base Z3 replay failed')
        rows = row['mixed_transactions']
        require(len(rows) == 2 and all((r['inputs'], r['states_built'], r['compressions_saved']) == (28, 4, 24) for r in rows), 'Mixed-transaction result changed')
        return {'core_vectors': 7, 'mixed_transactions': rows}
    raise RuntimeError('Missing structured receipt from the existing four-midstate verifier')


def prove_bound():
    workers = Int('workers')
    occupied = [Int(f'workers_using_type_{i}') for i in range(4)]
    s = Solver()
    s.add(workers >= 1, workers <= 16)
    for n in occupied:
        s.add(n >= 0, n <= workers)
    # Each occupied worker/type pair builds two complete 64-byte prefix blocks.
    # With one shared table, each occupied type builds those two blocks once.
    saved = 2 * (Sum(occupied) - Sum([If(n > 0, 1, 0) for n in occupied]))
    s.push()
    s.add(Or(saved < 0, saved > 8 * (workers - 1)))
    require(s.check() == unsat, 'Counterexample to the worker-count bound')
    s.pop()
    s.add(workers == 16, saved == 120)
    require(s.check() == sat, 'The 120-compression endpoint is unreachable')
    return {'outside_bound': 'unsat', 'endpoint_120': 'sat'}


def fixture(kinds, serial):
    # BIP-341 key-path messages, no annex, one corresponding output per input.
    # The earlier release verifier separately anchors all 28 spend/hash classes.
    u32 = lambda x: struct.pack('<I', x)
    u64 = lambda x: struct.pack('<Q', x)
    key = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    script = b'\x22\x51\x20' + key  # CompactSize length followed by the scriptPubKey
    prev = [digest(u32(serial) + u32(i)) + u32(i) for i in range(len(kinds))]
    amounts = [u64(100000 + i) for i in range(len(kinds))]
    sequences = [u32(0xfffffffd) for _ in kinds]
    outputs = [u64(99000 + i) + script for i in range(len(kinds))]
    common = b''.join(digest(b''.join(column)) for column in (prev, amounts, [script] * len(kinds), sequences))
    all_outputs = digest(b''.join(outputs))
    rows = []
    for i, kind in enumerate(kinds):
        acp = bool(kind & 0x80)
        msg = bytes([0, kind]) + u32(2) + u32(serial)
        if not acp:
            msg += common
        if kind & 3 in (0, 1):
            msg += all_outputs
        msg += b'\x00'
        msg += prev[i] + amounts[i] + script + sequences[i] if acp else u32(i)
        if kind & 3 == 3:
            msg += digest(outputs[i])
        rows.append((kind, msg, digest(TAG + msg)))
    return rows


class PrefixTable:
    def __init__(self):
        self.states = {}
        self.lock = threading.Lock()

    def hash_input(self, kind, msg):
        if kind & 0x80:
            state = TAG_STATE.copy()
            state.update(msg)
            return state.digest()
        with self.lock:
            if kind not in self.states:
                head = TAG_STATE.copy()
                head.update(msg[:128])
                self.states[kind] = head
            state = self.states[kind].copy()
        state.update(msg[128:])
        return state.digest()


def replay(workers, kinds, serial):
    rows = fixture(kinds, serial)
    shared = PrefixTable()  # Lifetime is exactly one immutable transaction.
    ready = threading.Barrier(workers)

    def verify_lane(lane):
        private = PrefixTable()
        ready.wait(timeout=30)
        for kind, msg, expected in rows[lane::workers]:
            require(private.hash_input(kind, msg) == expected, 'Worker-local digest mismatch')
            require(shared.hash_input(kind, msg) == expected, 'Shared digest mismatch')
        return len(private.states)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        private_builds = sum(pool.map(verify_lane, range(workers)))
    shared_builds = len(shared.states)
    expected_private = sum(len({k for k in kinds[i::workers] if k < 128}) for i in range(workers))
    require(private_builds == expected_private, 'Worker-local occupancy mismatch')
    require(shared_builds == len({k for k in kinds if k < 128}), 'Shared occupancy mismatch')
    return {'workers': workers, 'inputs': len(rows), 'local_builds': private_builds, 'shared_builds': shared_builds, 'prefix_compressions_saved': 2 * (private_builds - shared_builds)}


def archive():
    section = '''// BEGIN release-w10-parallel-prefix-builds
== Sharing TapSighash work across script-check threads

W10 matched the reference digest on 10,180 inputs. In two separate 28-class transactions, four transaction-local SHA-256 states saved 24 prefix compressions apiece. A worker may copy the state for the input's hash type after the first 128 message bytes for DEFAULT, ALL, NONE or SINGLE. ANYONECANPAY inputs start from the common tag state. Each worker completes its own digest from that point. The table belongs to one immutable transaction.

In a 112-input fixture, each of 16 workers saw all seven allowed hash types. Separate worker tables built 64 two-block prefixes. A shared table built four. Every digest matched a direct SHA-256 calculation. Z3 bounded the difference by eight times the number of additional workers, giving 120 prefix compressions at 16 workers. This counts prefix construction only. Thread synchronization time, full signature verification and Bitcoin Core block-validation time were outside the experiment.

Turn 2187 measured the four-state method on one core. The median paired CPU ratios, relative to direct hashing, were 1.0453 for a single DEFAULT input, 0.5883 for 28 DEFAULT inputs, 1.0006 for 12 ANYONECANPAY inputs, 0.7975 for 28 mixed inputs and 0.7329 for 112 mixed inputs. Those measurements cover the original single-core implementation. The threaded replay above checks digests and counts builds.

== Forward-only SLH-DSA wallet verification

Turn 2185 verified 48 combinations of key, payment and input window for 7,856-byte SLH-DSA-SHA2-128s signatures. Windows of 16, 64, 256 and 1,024 bytes required 491, 123, 31 and 8 reads respectively. Median host verification times were 1.1082, 0.3878, 0.2069 and 0.1612 ms. The window measures signature ingress storage. Total signer RAM, physical flash traffic and device latency remain open.
// END release-w10-parallel-prefix-builds'''
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if section in text.replace('\r\n', '\n'):
        return 'already present'
    require('// BEGIN release-w10-parallel-prefix-builds' not in text, 'Existing archival entry differs')
    nl = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + section + '\n').replace('\n', nl).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + addition)
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft compile produced no PDF')
        require(DRAFT.read_bytes() == original, 'Draft changed during verification')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    base = check_receipts()
    proof = prove_bound()
    panels = []
    for workers in (1, 4, 8, 16):
        # Strided assignment gives each worker every listed type once.
        kinds = [kind for kind in HASH_TYPES for _ in range(workers)]
        row = replay(workers, kinds, workers)
        require(row['prefix_compressions_saved'] == 8 * (workers - 1), 'Expected endpoint not attained')
        panels.append(row)
    acp = replay(16, [0x81, 0x82, 0x83] * 16, 17)
    require(acp['local_builds'] == acp['shared_builds'] == 0, 'ACP-only work built a transaction prefix')
    print(json.dumps({'status': 'PASS', 'base_replay': base, 'z3': proof, 'parallel': panels, 'acp_only': acp, 'single_core_dataset_sha256': CPU_SHA, 'public_v12_sha256': PUBLIC_SHA, 'new_timing_measured': False, 'archive': archive()}, sort_keys=True))


if __name__ == '__main__':
    main()
