"""Measure first-fold transport for the public SR-1 Booleanity component."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import thread_time_ns

import z3


ROOT = Path(__file__).resolve().parents[2]
N = 32768
TRACE_BITS = 30408
QUERIES = 32
P = 2**251 + 17 * 2**192 + 1
ODD = (P - 1) >> 192
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FORMAL = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def digest(data):
    return hashlib.sha256(data).digest()


def field(value):
    return value.to_bytes(32, 'big')


def check(ok, message):
    if not ok:
        raise ValueError(message)


# Proth certificate for this modulus. The same witness yields a generator
# of the full 2-power subgroup and a shift outside the evaluation domain.
SHIFT = next(a for a in range(2, 256) if pow(a, (P - 1) // 2, P) == P - 1)
check(ODD % 2 == 1 and ODD < 2**192, 'Proth preconditions')
OMEGA = pow(SHIFT, (P - 1) // (4 * N), P)
IOTA = pow(OMEGA, N, P)
check(IOTA * IOTA % P == P - 1, 'domain order')
INV4 = pow(4, -1, P)


def prove_identities():
    # These polynomial identities over Z also hold after reduction modulo P.
    a, b, x, y, q = z3.Ints('a b x y q')
    f = lambda t: a*t*t + b*t
    identities = [
        f(x) - f(y) == (x-y)*(a*(x+y)+b),
        (2*a*x+b)**2 - (b*b+4*a*q) == 4*a*(f(x)-q),
    ]
    for identity in identities:
        solver = z3.Solver()
        solver.add(z3.Not(z3.simplify(identity, som=True)))
        check(solver.check() == z3.unsat, 'quadratic identity')
    s, t = z3.Ints('s t')
    solver = z3.Solver()
    solver.add(s > 0, s < P, t == P-s, s % 2 == t % 2)
    check(solver.check() == z3.unsat, 'canonical root parity')


def sqrt_field(value):
    if value == 0:
        return 0
    # Tonelli-Shanks. The loop also rejects nonsquares.
    u = pow(value, (ODD-1)//2, P)
    root = value*u % P
    residue = root*u % P
    c = pow(SHIFT, ODD, P)
    m = 192
    while residue != 1:
        v = residue
        for i in range(1, m):
            v = v*v % P
            if v == 1:
                break
        else:
            raise ValueError('nonsquare')
        factor = pow(c, 1 << (m-i-1), P)
        root = root*factor % P
        c = factor*factor % P
        residue = residue*c % P
        m = i
    check(root*root % P == value, 'square root')
    return root


def recover(a, b, q, selector):
    if a == 0:
        check(b != 0 and selector == 0, 'linear selector')
        return q*pow(b, -1, P) % P
    root = sqrt_field((b*b+4*a*q) % P)
    check(root != 0 or selector == 0, 'double-root selector')
    if root % 2 != selector:
        root = P-root
    return (root-b)*pow(2*a, -1, P) % P


def ntt(values, omega):
    out = list(values)
    n = len(out)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    width = 2
    while width <= n:
        half = width // 2
        step = pow(omega, n//width, P)
        for start in range(0, n, width):
            twiddle = 1
            for k in range(start, start+half):
                even = out[k]
                odd = out[k+half]*twiddle % P
                out[k] = (even+odd) % P
                out[k+half] = (even-odd) % P
                twiddle = twiddle*step % P
        width *= 2
    return out


def trace_coset():
    # Independent deterministic public fixture. No wallet or seed is input.
    raw = hashlib.shake_256(b'Sitoshi SR1 selector public fixture v1').digest(TRACE_BITS//8)
    bits = [(byte >> i) & 1 for byte in raw for i in range(8)] + [0]*(N-TRACE_BITS)
    omega_n = pow(OMEGA, 4, P)
    inv_n = pow(N, -1, P)
    coeff = [v*inv_n % P for v in ntt(bits, pow(omega_n, -1, P))]
    check(ntt(coeff, omega_n) == bits, 'trace interpolation')
    shift_power = 1
    for i, value in enumerate(coeff):
        coeff[i] = value*shift_power % P
        shift_power = shift_power*SHIFT % P
    return ntt(coeff + [0]*(3*N), OMEGA)


def tree(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([digest(b'M'+row[i]+row[i+1]) for i in range(0, len(row), 2)])
    return levels


def path_positions(indices):
    live = set(indices)
    for level in range(N.bit_length()-1):
        yield level, sorted(i ^ 1 for i in live if (i ^ 1) not in live)
        live = {i//2 for i in live}


def paths(levels, indices):
    return b''.join(levels[h][i] for h, siblings in path_positions(indices) for i in siblings)


def authenticate(leaves, take, expected):
    row = dict(leaves)
    for _, siblings in path_positions(leaves):
        for i in siblings:
            row[i] = take(32)
        row = {i//2: digest(b'M'+row[i]+row[i+1]) for i in row if i % 2 == 0}
    check(row == {0: expected}, 'Merkle root')


def trace_leaf(row):
    return digest(b'T'+b''.join(map(field, row)))


def challenges(root):
    return tuple(int.from_bytes(digest(tag+root), 'big') % P for tag in (b'beta', b'alpha'))


def queries(root, parent):
    chosen = set()
    counter = 0
    while len(chosen) < QUERIES:
        h = digest(b'pos'+root+parent+counter.to_bytes(4, 'big'))
        chosen.add(int.from_bytes(h[:2], 'big') % N)
        counter += 1
    return sorted(chosen)


def weights(ratio):
    # Evaluate the degree-three interpolant at alpha. The four nodes are
    # x*iota^k. Their Lagrange weights sum to one, even at a domain node.
    result = []
    for _ in range(4):
        result.append((1+ratio*(1+ratio*(1+ratio))) * INV4 % P)
        ratio = -ratio*IOTA % P
    return result


def pivot(w):
    return next(i for i in (3, 2, 1, 0) if w[i])


def fold(row, w, a):
    return sum(weight*(v+a*v*(v-1)) for v, weight in zip(row, w)) % P


def parameter(i, beta, alpha):
    x = SHIFT*pow(OMEGA, i, P) % P
    a = beta*pow((pow(x, N, P)-1) % P, -1, P) % P
    return weights(alpha*pow(x, -1, P) % P), a


def make_packets():
    values = trace_coset()
    rows = list(zip(*(values[k*N:(k+1)*N] for k in range(4))))
    top = tree([trace_leaf(row) for row in rows])
    root = top[-1][0]
    beta, alpha = challenges(root)
    scale = [parameter(i, beta, alpha)[1] for i in range(4)]
    ratio = alpha*pow(SHIFT, -1, P) % P
    step = pow(OMEGA, -1, P)
    parents = []
    for i, row in enumerate(rows):
        parents.append(fold(row, weights(ratio), scale[i % 4]))
        ratio = ratio*step % P
    bottom = tree([digest(b'F'+field(v)) for v in parents])
    parent = bottom[-1][0]
    ids = queries(root, parent)
    plain, compact = bytearray(), bytearray()
    selectors = 0
    for j, i in enumerate(ids):
        w, a = parameter(i, beta, alpha)
        k = pivot(w)
        row = rows[i]
        check(sum(w) % P == 1 and fold(row, w, a) == parents[i], 'fold parameter')
        s = (2*a*row[k]+1-a) % P
        if a:
            selectors |= (s % 2) << j
        plain.extend(b''.join(map(field, row)))
        compact.extend(b''.join(field(v) for m, v in enumerate(row) if m != k))
        for buf in (plain, compact):
            buf.extend(field(parents[i]))
    proof_paths = paths(top, ids)+paths(bottom, ids)
    return root, parent, bytes(plain)+proof_paths, selectors.to_bytes(4, 'little')+bytes(compact)+proof_paths


def verify(packet, compact, root, parent):
    offset = 0
    def take(n):
        nonlocal offset
        block = packet[offset:offset+n]
        check(len(block) == n, 'truncated packet')
        offset += n
        return block
    def read_field():
        v = int.from_bytes(take(32), 'big')
        check(v < P, 'noncanonical field')
        return v
    selectors = int.from_bytes(take(4), 'little') if compact else 0
    beta, alpha = challenges(root)
    trace_leaves, fold_leaves = {}, {}
    for j, i in enumerate(queries(root, parent)):
        w, a = parameter(i, beta, alpha)
        k = pivot(w)
        row = [0 if compact and m == k else read_field() for m in range(4)]
        y = read_field()
        if compact:
            q = (y-fold(row, w, a))*pow(w[k], -1, P) % P
            row[k] = recover(a, (1-a) % P, q, (selectors >> j) & 1)
        check(fold(row, w, a) == y, 'fold equation')
        trace_leaves[i] = trace_leaf(row)
        fold_leaves[i] = digest(b'F'+field(y))
    authenticate(trace_leaves, take, root)
    authenticate(fold_leaves, take, parent)
    check(offset == len(packet), 'trailing bytes')


def rejected(fn, label):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError(label)


def measure():
    prove_identities()
    check(recover(0, 1, 17, 0) == 17 and recover(1, 0, 0, 0) == 0, 'degenerate roots')
    check(pivot(weights(1)) == 0, 'zero-weight fallback')
    rejected(lambda: recover(0, 1, 17, 1), 'noncanonical linear selector')
    rejected(lambda: recover(1, 0, 0, 1), 'noncanonical double root')
    rejected(lambda: recover(1, 0, SHIFT, 0), 'nonsquare')
    root, parent, plain, compact = make_packets()
    check(len(plain)-len(compact) == 1020, 'wire delta')
    samples = {'full': [], 'selector': []}
    for trial in range(7):
        order = [('full', plain), ('selector', compact)]
        for label, packet in (order if trial % 2 == 0 else reversed(order)):
            start = thread_time_ns()
            verify(packet, label == 'selector', root, parent)
            elapsed = thread_time_ns()-start
            if trial:
                samples[label].append(elapsed)
    mutations = {
        'selector_flip': bytes([compact[0]^1])+compact[1:],
        'noncanonical_trace': compact[:4]+field(P)+compact[36:],
        'fold_value_flip': compact[:131]+bytes([compact[131]^1])+compact[132:],
        'merkle_path_flip': compact[:-1]+bytes([compact[-1]^1]),
        'truncated': compact[:-1], 'trailing': compact+b'\x00',
    }
    for label, packet in mutations.items():
        rejected(lambda: verify(packet, True, root, parent), label)
    return {'full_bytes': len(plain), 'selector_bytes': len(compact), 'saved_bytes': len(plain)-len(compact), 'trace_root': root.hex(), 'fold_root': parent.hex(), 'full_packet_sha256': digest(plain).hex(), 'selector_packet_sha256': digest(compact).hex(), 'thread_ns': samples, 'median_thread_ns': {k: median(v) for k, v in samples.items()}, 'rejected_wire_controls': sorted(mutations)}


def replay():
    receipts = {}
    for name, expected in FORMAL.items():
        path = Path(__file__).with_name(name)
        check(digest(path.read_bytes()).hex() == expected, name+' source')
        subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, timeout=240, stdout=subprocess.DEVNULL)
        receipts[name] = expected
    path = ROOT/'implementation/crypto/sr1_fri_boolean_trace_openings.py'
    out = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, capture_output=True, timeout=360)
    if out.returncode:
        raise RuntimeError((out.stderr or out.stdout)[-2000:])
    decoder = json.JSONDecoder()
    for pos, char in enumerate(out.stdout):
        if char != '{':
            continue
        try:
            data, _ = decoder.raw_decode(out.stdout[pos:])
        except ValueError:
            continue
        if isinstance(data, dict) and data.get('status') == 'PASS' and data.get('trace_coordinates') == TRACE_BITS:
            check(data['paired_bytes_saved'] == 28096 and data['query_positions'] == QUERIES and data['padded_domain'] == N, 'Turn 1163 byte replay')
            return receipts, {'source_sha256': digest(path.read_bytes()).hex(), 'paired_bytes_saved': data['paired_bytes_saved'], 'trace_root': data['public_trace_root']}
    raise ValueError('Turn 1163 receipt missing')


def archive(result):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    old = draft.read_bytes()
    marker = '// SR1 quadratic fold selector transport v1'
    t = result['median_thread_ns']
    text = f'''\n{marker}
== Reconstructing a trace opening from its FRI fold

Turn 1163 reproduced a 28,096-byte saving from shared authentication paths on its public Booleanity fixture. A separate matched experiment used 30,408 public bits, a padded domain of 32,768 points and 32 radix-four openings. Both encodings authenticated the same trace quartets and parent values. Sending a root selector for each quartet reduced the first-fold packet from {result['full_bytes']:,} to {result['selector_bytes']:,} bytes. The verifier recovered each omitted field element by solving a quadratic and checked both Merkle roots. Median verification took {t['full']/1e6:.3f} ms for full openings and {t['selector']/1e6:.3f} ms for selectors on one Python thread across six timed runs per encoding.

The fixtures use different packet layouts. Their savings require separate reporting. These timings cover one fold with public, unmasked inputs. HMAC transitions, privacy, spend binding, complete proof size and quantum soundness remain open under SR1-Q1.
'''
    if marker.encode() in old:
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(old+text.encode())
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'check.pdf')], cwd=ROOT, check=True, timeout=240)
        check(draft.read_bytes() == old, 'draft changed during compilation')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    public = ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(digest(public.read_bytes()).hex() == V07, 'public v0.7 digest')
    formal, prior = replay()
    result = measure()
    draft = archive(result) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'formal_replays': formal, 'turn_1163': prior, 'matched_first_fold': result, 'z3_version': z3.get_version_string(), 'public_v07_sha256': V07, 'draft': draft, 'complete_proof_bytes': None, 'quantum_soundness_bits': None}, sort_keys=True))


if __name__ == '__main__':
    main()
