"""Check the hardened BIP-32 scalar-addition relation in the SR-1 FRI base field.

The caller supplies Boolean, canonical input and output scalars. This gadget
checks the modular addition. It does not enforce the BIP-32 validity ranges,
compute HMAC, or construct a private proof. Run with --archive to update Typst.
"""
import argparse
import fcntl
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
PARITY = 'implementation/crypto/sr1_hardened_scalar_parity_bridge.py'
SLH_HASH = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
PARITY_HASH = 'f9395b988ff8d523c0766712c497f8ccb849fb21f647be9733c3cd0e9bea2407'
SYSTEM_HASH = 'd3cf3ed829a272c964b914e3f825f1881d12570d453bc858c9cd920b4155c05d'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest512(key, message):
    return hmac.digest(key, message, 'sha512')


def fixtures():
    # Test only valid steps here. Tweak zero is valid and child zero is invalid.
    pairs = [(1, 0), (1, N - 2), (2, N - 1), (N - 1, 0),
             (N - 1, 2), (N - 1, N - 1)]
    for width in (16, 29):
        for offset in range(width, 256, width):
            edge = 1 << offset
            pairs.extend([(edge - 1, 1), (N - edge, edge + 1)])
    paths = []
    for i in range(16):
        seed = hashlib.sha512(b'sr1-babybear-add-fixture-v1' + bytes([i])).digest()
        material = digest512(b'Bitcoin seed', seed)
        parent = int.from_bytes(material[:32], 'big')
        chain = material[32:]
        require(0 < parent < N, 'invalid master fixture')
        path = []
        for index in (86, 0, 0):
            message = b'\x00' + parent.to_bytes(32, 'big') + (2**31 + index).to_bytes(4, 'big')
            material = digest512(chain, message)
            tweak = int.from_bytes(material[:32], 'big')
            child = (parent + tweak) % N
            require(tweak < N and child != 0, 'invalid fixed child fixture')
            pairs.append((parent, tweak))
            path.append(child.to_bytes(32, 'big'))
            parent, chain = child, material[32:]
        paths.append(b''.join(path))
    return pairs, sha(b''.join(paths))


def formal(width):
    # A lower limb receives a signed carry. Each exact limb equation implies
    # the next one after multiplying by its positional weight and summing.
    results = {}
    for bits in sorted({width, 256 % width or width}):
        base = 1 << bits
        a, t, y, debit, cin, cout, k = z3.Ints('a t y debit cin cout k')
        partial = a + t - y - debit + cin
        bounds = [v >= 0 for v in (a, t, y, debit)] + [v < base for v in (a, t, y, debit)] + [cin >= -1, cin <= 1]
        cases = {
            'nonzero_field_wrap': [cout >= -1, cout <= 1, partial - base * cout == k * P, k != 0],
            'integral_carry_outside_alphabet': [partial == base * cout, z3.Or(cout < -1, cout > 1)],
            'two_distinct_exact_carries': [partial == base * cout, partial == base * k, k != cout],
        }
        for name, conditions in cases.items():
            solver = z3.Solver()
            solver.set(timeout=5000)
            solver.add(*(bounds + conditions))
            verdict = solver.check()
            require(verdict == z3.unsat, f'{bits} {name} {verdict}')
            results[f'{bits}_{name}'] = str(verdict)
    # For honest canonical scalars the usual one-bit reduction gives the exact
    # integer equality. Each low prefix is therefore divisible by its radix.
    a, t, y = z3.Ints('parent tweak child')
    flag = z3.If(a + t >= N, 1, 0)
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(a > 0, a < N, t >= 0, t < N, y == a + t - flag * N,
               z3.Or(y < 0, y >= N, y != (a + t) % N))
    verdict = solver.check()
    require(verdict == z3.unsat, 'canonical reduction ' + str(verdict))
    results['canonical_reduction_disagreement'] = str(verdict)
    return results


class Addition:
    # Wires: constant one, 3 x 256 supplied bits, reduction bit, carry pairs.
    # Every row stores three sparse linear forms L, R, O with L * R = O.
    def __init__(self, width):
        self.width = width
        self.rows = []
        self.starts = list(range(0, 256, width))
        self.flag = 769
        self.rows.append(([(self.flag, 1)], [(self.flag, 1), (0, -1)], []))
        for limb, start in enumerate(self.starts):
            bits = min(width, 256 - start)
            base = 1 << bits
            order_digit = (N >> start) % base
            terms = [(self.flag, -order_digit)] if order_digit else []
            for word, sign in enumerate((1, 1, -1)):
                terms.extend((1 + 256 * word + start + j, sign * (1 << j)) for j in range(bits))
            if limb:
                terms.append((self.flag + 2 * limb - 1, 1))
            if limb + 1 < len(self.starts):
                carry = self.flag + 2 * limb + 1
                square = carry + 1
                self.rows.append(([(carry, 1)], [(carry, 1)], [(square, 1)]))
                self.rows.append(([(carry, 1)], [(square, 1), (0, -1)], []))
                terms.append((carry, -base))
            self.rows.append((terms, [(0, 1)], []))

    def witness(self, parent, tweak):
        flag, child = divmod(parent + tweak, N)
        values = [1]
        for word in (parent, tweak, child):
            values.extend((word >> j) & 1 for j in range(256))
        values.append(flag)
        carry = 0
        for limb, start in enumerate(self.starts):
            base = 1 << min(self.width, 256 - start)
            a, t, y, n = [(word >> start) % base for word in (parent, tweak, child, N)]
            carry, remainder = divmod(a + t - y - flag * n + carry, base)
            require(remainder == 0 and abs(carry) <= 1, 'honest carry')
            if limb + 1 < len(self.starts):
                values.extend((carry % P, carry * carry))
        require(carry == 0, 'terminal carry')
        return values

    def accepts(self, values):
        def evaluate(terms):
            return sum(values[i] * coefficient for i, coefficient in terms) % P
        return all((evaluate(l) * evaluate(r) - evaluate(o)) % P == 0 for l, r, o in self.rows)

    def encoding(self):
        data = bytearray(b'SR1-BB-ADD\x01')
        for v in (P, self.width, len(self.rows)):
            data.extend(v.to_bytes(4, 'little'))
        for row in self.rows:
            for form in row:
                data.extend(len(form).to_bytes(2, 'little'))
                for index, coefficient in sorted(form):
                    data.extend(index.to_bytes(2, 'little'))
                    data.extend((coefficient % P).to_bytes(4, 'little'))
        return bytes(data)


def profile(width, pairs):
    circuit = Addition(width)
    controls = 0
    flags = set()
    for parent, tweak in pairs:
        require(0 < parent < N and 0 <= tweak < N and (parent + tweak) % N != 0, 'fixture domain')
        values = circuit.witness(parent, tweak)
        require(circuit.accepts(values), 'honest rows')
        flags.add(values[circuit.flag])
        for wire in (513, 768, circuit.flag):
            changed = values.copy()
            changed[wire] ^= 1
            require(not circuit.accepts(changed), 'changed child or reduction accepted')
            controls += 1
        for wire in range(circuit.flag + 1, len(values), 2):
            changed = values.copy()
            changed[wire:wire + 2] = [2, 4]
            require(not circuit.accepts(changed), 'invalid signed carry accepted')
            controls += 1
    require(flags == {0, 1}, 'reduction coverage')
    linear = sum(right == [(0, 1)] for _, right, _ in circuit.rows)
    binary = circuit.encoding()
    require((len(circuit.rows) - linear, linear) == {16: (31, 16), 29: (17, 9)}[width], 'row accounting')
    return {'multiplication_rows': len(circuit.rows) - linear, 'linear_rows': linear,
            'encoded_system_bytes': len(binary), 'system_sha256': sha(binary),
            'accepted_vectors': len(pairs), 'rejected_changes': controls, 'z3': formal(width)}


def replays(work):
    # Older release checks can append to their local draft. Isolate those writes.
    mirror = work / 'repo'
    for folder in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / folder, mirror / folder, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
    if (ROOT / 'site/data').is_dir():
        shutil.copytree(ROOT / 'site/data', mirror / 'site/data')
    records = {}
    for path, expected in ((SLH, SLH_HASH), (PARITY, PARITY_HASH)):
        require(sha((mirror / path).read_bytes()) == expected, 'replay source changed ' + path)
        run = subprocess.run([sys.executable, path], cwd=mirror, capture_output=True, text=True, timeout=90)
        require(run.returncode == 0, path + '\n' + (run.stdout + run.stderr)[-1800:])
        records[path] = {'source_sha256': expected, 'exit': run.returncode}
        if path == PARITY:
            report = json.loads(run.stdout.strip())
            system = report['systems']['parity']
            require(report['status'] == 'PASS' and system['total_rows'] == 3607 and system['encoded_system_bytes'] == 665480 and system['system_sha256'] == SYSTEM_HASH, 'Turn 1230 reproduction')
            records[path].update(rows=3607, encoded_bytes=665480, system_sha256=SYSTEM_HASH)
    return records


def archive(profiles, work):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// sr1-babybear-hardened-add-v1'
    small, large = profiles[16], profiles[29]
    section = (f'\n{marker}\n== Hardened wallet addition in the BabyBear proof field\n\n'
               f'For one BIP-32 child, the wallet supplies bits for the parent scalar, HMAC tweak and child scalar. The circuit checks their addition modulo the secp256k1 group order using BabyBear arithmetic. A bit selects subtraction of the group order. Each limb passes a signed carry from minus one to one, with zero carry at both ends.\n\n'
               f'The 16-bit implementation used {small["multiplication_rows"]} multiplication rows and {small["linear_rows"]} linear rows per addition. The 29-bit implementation used {large["multiplication_rows"]} and {large["linear_rows"]}. Both passed {large["accepted_vectors"]} fixture additions, including all three hardened steps for each of 16 synthetic seeds. Z3 checked that an accepted limb equality lifts to an exact integer equality and that an honest integral carry fits the signed range. Summing the limb equalities with their positional weights cancels every internal carry.\n\n'
               'These counts assume Boolean inputs and canonical scalars. The complete recovery circuit must also enforce the BIP-32 validity checks, authenticate the HMAC outputs and bind the derived key to the payment. Proof size and verifier latency remain open.\n')
    addition = section.encode('utf-8')
    directory = os.open(draft.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        old = draft.read_bytes()
        if marker.encode() in old:
            require(old.count(marker.encode()) == 1 and addition in old, 'archived section differs')
            return 'verified existing section'
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            preview = Path(f.name)
        try:
            preview.write_bytes(old + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(work / 'preview.pdf')], cwd=ROOT, check=True, timeout=75)
            require(draft.read_bytes() == old, 'archive changed during preview')
            os.chmod(preview, stat.S_IMODE(draft.stat().st_mode))
            os.replace(preview, draft)
        finally:
            preview.unlink(missing_ok=True)
    finally:
        os.close(directory)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha(release.read_bytes()) == PUBLIC, 'published PDF digest')
    pairs, path_digest = fixtures()
    profiles = {width: profile(width, pairs) for width in (16, 29)}
    with tempfile.TemporaryDirectory(prefix='sr1-babybear-add-') as temp:
        work = Path(temp)
        replay = replays(work)
        archival = archive(profiles, work) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'field': P, 'z3_version': z3.get_version_string(),
                      'profiles': profiles, 'fixture_path_sha256': path_digest, 'replays': replay,
                      'archive': archival, 'public_v07_sha256': PUBLIC,
                      'scope': 'Scalar addition with supplied canonical bits. Encoded bytes describe public rows. End-to-end private proof and carrier weight remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
