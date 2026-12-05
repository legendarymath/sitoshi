"""Check partial-read receiver repair for the 256-owner OV-Is-pkc fixture.

Split each key into eight equal rows of little-endian GF(2^16) symbols.
P[r] = XOR_i K_i[r]. Q[r] = XOR_i a_i K_i[r XOR d_i]. The four
64-owner groups have directions d = 0, 1, 2, 4 and a_i = i + 1.
Enrollment authenticates each original key. Parities are computed locally.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import numpy as np
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
KEY_BYTES = 66576
ROWS = np.arange(8)
DIRECTIONS = (0, 1, 2, 4)
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARK = '// release-uov-partial-read-repair-v1'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def field_tables():
    exp = np.empty(131070, dtype=np.uint16)
    log = np.full(65536, -1, dtype=np.int32)
    x = 1
    for k in range(65535):
        need(log[x] == -1, 'field generator repeated early')
        log[x] = k
        exp[k] = x
        x <<= 1
        if x & 65536:
            x ^= 0x1100b
    need(x == 1 and np.all(log[1:] >= 0), 'field cycle incomplete')
    exp[65535:] = exp[:65535]
    log[0] = 0
    return exp, log


EXP, LOG = field_tables()


def scale(a, x):
    need(a != 0, 'zero multiplier')
    return np.where(x == 0, np.uint16(0), EXP[LOG[a] + LOG[x]])


def inverse(a):
    need(a != 0, 'zero inverse')
    return int(EXP[65535 - LOG[a]])


def direction(i):
    return DIRECTIONS[i // 64]


def make_plan(d):
    left = np.array([r for r in range(8) if (r.bit_count() % 2 == 0 if d == 0 else (r & d) == 0)])
    right = np.setdiff1d(ROWS, left) ^ d
    reads = {}
    for other in DIRECTIONS:
        union, positions = np.unique(np.concatenate((left, right ^ other)), return_inverse=True)
        reads[other] = (union, positions[:4], positions[4:])
    return left, right, reads


PLANS = {d: make_plan(d) for d in DIRECTIONS}


def prove_schedule():
    # One symbolic receiver slot, one symbolic surviving slot and one row.
    i, j = z3.Ints('lost surviving')
    row = z3.BitVec('row', 3)
    def select(n, choices):
        value = choices[-1]
        for k in (2, 1, 0):
            value = z3.If(n < (k + 1) * 64, choices[k], value)
        return value
    ds = [z3.BitVecVal(d, 3) for d in DIRECTIONS]
    target = select(i, ds)
    other = select(j, ds)
    def belongs(r, values):
        return z3.Or(*[r == int(v) for v in values])
    def in_plan(r, half):
        return select(i, [belongs(r, PLANS[d][half]) for d in DIRECTIONS])
    left = in_plan(row, 0)
    own_right = in_plan(row ^ target, 1)
    other_right = in_plan(row ^ other, 1)
    s = z3.Solver()
    s.add(i >= 0, i < 256, j >= 0, j < 256, i != j)
    s.add(z3.Or(left == own_right, z3.If(target == other, left == other_right, left != other_right)))
    need(s.check() == z3.unsat, 'row schedule counterexample or unknown')
    # A pair reduces to (a I + b D) x = w, where D is an XOR shift.
    # D^2 = I. In characteristic two the square is (a+b)^2 I.
    s = z3.Solver()
    delta = target ^ other
    s.add(i >= 0, i < 256, j >= 0, j < 256, i != j)
    s.add(z3.Or(((row ^ delta) ^ delta) != row, z3.Int2BV(i + 1, 16) == z3.Int2BV(j + 1, 16)))
    need(s.check() == z3.unsat, 'pair shift or coefficient collision')
    for i, j in itertools.combinations(range(256), 2):
        c = (i + 1) ^ (j + 1)
        square = int(EXP[2 * LOG[c]])
        need(int(EXP[LOG[square] + LOG[inverse(square)]]) == 1, 'pair denominator')


def parity(keys):
    p = np.zeros_like(keys[0])
    q = np.zeros_like(p)
    for j, key in enumerate(keys):
        p ^= key
        q ^= scale(j + 1, key[ROWS ^ direction(j)])
    return p, q


def full_read(slots, p):
    out = p.copy()
    count = p.nbytes
    for key in slots:
        if key is not None:
            out ^= key
            count += key.nbytes
    return out, count


def partial_read(slots, missing, p, q):
    d = direction(missing)
    left, right, reads = PLANS[d]
    a, b = p[left], q[right]
    count = a.nbytes + b.nbytes
    for j, key in enumerate(slots):
        if j == missing:
            continue
        union, first, second = reads[direction(j)]
        fetched = key[union]
        count += fetched.nbytes
        a ^= fetched[first]
        b ^= scale(j + 1, fetched[second])
    out = np.empty_like(p)
    out[left] = a
    out[right ^ d] = scale(inverse(missing + 1), b)
    return out, count


def recover_pair(slots, i, j, p, q):
    a, b = i + 1, j + 1
    u, v = direction(i), direction(j)
    spare_p, spare_q = p.copy(), q.copy()
    for k, key in enumerate(slots):
        if key is not None:
            spare_p ^= key
            spare_q ^= scale(k + 1, key[ROWS ^ direction(k)])
    w = (spare_q ^ scale(b, spare_p[ROWS ^ v]))[ROWS ^ u]
    denominator = int(EXP[2 * LOG[a ^ b]])
    x = scale(inverse(denominator), scale(a, w) ^ scale(b, w[ROWS ^ u ^ v]))
    return x, spare_p ^ x


def experiment():
    keys, bindings, signatures, messages = [], [], [], []
    for i in range(256):
        msg = b'Sitoshi UOV receiver repair fixture v1' + i.to_bytes(2, 'big')
        with oqs.Signature('OV-Is-pkc') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        need(len(pk) == KEY_BYTES and len(sig) == 96, 'unexpected liboqs framing')
        keys.append(np.frombuffer(pk, dtype='<u2').reshape(8, -1))
        bindings.append(sha(pk))
        signatures.append(sig)
        messages.append(msg)
    need(len(set(bindings)) == 256, 'duplicate enrollment')
    p, q = parity(keys)
    samples = []
    pairs = []
    with oqs.Signature('OV-Is-pkc') as verifier:
        def check_key(i, key):
            raw = key.tobytes(order='C')
            need(sha(raw) == bindings[i], 'enrollment mismatch')
            need(verifier.verify(messages[i], signatures[i], raw), 'stock signature failed')
        for i, key in enumerate(keys):
            check_key(i, key)
        for i in (0, 64, 128, 255):
            slots = keys.copy()
            slots[i] = None
            clocks = {'whole': [], 'partial': []}
            for trial in range(6):
                for method in (('whole', 'partial') if trial % 2 == 0 else ('partial', 'whole')):
                    start = time.thread_time_ns()
                    if method == 'whole':
                        out, count = full_read(slots, p)
                    else:
                        out, count = partial_read(slots, i, p, q)
                    clocks[method].append(time.thread_time_ns() - start)
                    need(count == KEY_BYTES * (256 if method == 'whole' else 160), 'read accounting')
                    check_key(i, out)
            samples.append({'missing': i, 'repair_thread_ns': clocks, 'median_ns': {k: statistics.median(vals) for k, vals in clocks.items()}})
        for g, h in itertools.combinations_with_replacement(range(4), 2):
            i, j = 64 * g, 64 * h + 63
            slots = keys.copy()
            slots[i] = slots[j] = None
            x, y = recover_pair(slots, i, j, p, q)
            check_key(i, x)
            check_key(j, y)
            pairs.append([i, j])
        broken = p.copy()
        broken[0, 0] ^= np.uint16(1)
        slots = keys.copy()
        slots[0] = None
        bad, _ = partial_read(slots, 0, broken, q)
        need(sha(bad.tobytes()) != bindings[0], 'damaged parity escaped enrollment binding')
    return {'single_repairs': samples, 'two_key_fixtures': pairs, 'stock_approvals_verified': 256, 'parity_bytes': p.nbytes + q.nbytes, 'whole_read_bytes': 256 * KEY_BYTES, 'partial_read_bytes': 160 * KEY_BYTES}


def replay():
    reports = []
    for name, digest in [('release_slh128s_complete_fors_floor_z3.py', 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'), ('release_fe1_reference_prefix_induction_z3.py', 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98')]:
        path = FORMAL / name
        need(sha(path.read_bytes()) == digest, 'replay source differs from Turn 1123: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, capture_output=True, timeout=120)
        if run.returncode:
            raise RuntimeError(name + '\n' + (run.stdout + run.stderr)[-2500:])
        receipt = json.loads(run.stdout.strip().splitlines()[-1]) if run.stdout.strip().splitlines()[-1].startswith('{') else json.loads(run.stdout[run.stdout.index('{'):])
        need(receipt['status'] == 'PASS', 'formal replay failed: ' + name)
        reports.append({'script': name, 'source_sha256': digest, 'status': 'PASS'})
    return reports


def update_draft(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = draft.read_bytes()
    if MARK.encode() in old:
        return 'already recorded'
    section = '\n\n' + MARK + '\n== Receiver repair for compact UOV public keys\n\n'
    section += 'Turn 1128 verified two-key recovery for 256 separately enrolled owners. The row-based encoding keeps the same 133,152 bytes of parity. A single repair read 10,652,160 logical bytes from surviving keys and parity, against 17,043,456 for whole-key XOR. Both methods reconstructed the enrolled key. The experiment checked stock UOV signatures for all 256 owners and repaired two keys across all ten group pairings. The algebra covers all 32,640 distinct slot pairs.\n\n'
    section += 'Median repair thread times in milliseconds, listed as whole-key XOR followed by partial reads, were ' + ', '.join('slot %d (%.3f, %.3f)' % (row['missing'], row['median_ns']['whole'] / 1e6, row['median_ns']['partial'] / 1e6) for row in result['single_repairs']) + '. The timer covered reconstruction in host memory. Key authentication and stock signature verification ran separately. Logical byte counts exclude temporary arrays, field tables and hardware cache traffic. These receiver measurements assume authenticated enrollment, surviving parity and known missing slots.\n\n'
    section += 'Turn 1127 separately confirmed relay of a 16-owner SLH-DSA sweep at 133,682 transaction WU between two standard-policy Bitcoin Core regtest nodes. The peer mined the relayed witness, and an external verifier checked all 16 approvals. ECDSA authorized the Bitcoin inputs.\n'
    with tempfile.TemporaryDirectory(dir=draft.parent) as td:
        # Keep the staged source next to the original so Typst relative paths resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(old + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(td) / 'check.pdf')], cwd=ROOT, check=True, timeout=90)
            need(draft.read_bytes() == old, 'draft changed during compilation')
            os.chmod(staged, draft.stat().st_mode & 0o777)
            os.replace(staged, draft)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    need(sha((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf').read_bytes()) == V07, 'v0.7 digest mismatch')
    print('Replaying SLH-DSA and FE-1 checks', file=sys.stderr, flush=True)
    receipts = replay()
    prove_schedule()
    print('Measuring both repair paths on one enrolled key set', file=sys.stderr, flush=True)
    result = experiment()
    result.update({'formal_replays': receipts, 'public_v07_sha256': V07, 'z3_version': z3.get_version_string(), 'cpu': cpu, 'pair_denominators_checked': 32640, 'status': 'PASS'})
    if args.update_draft:
        result['draft'] = update_draft(result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
