'''Red-Team audit of the Turn 1032 Falcon first-disclosure radix formats.

Attack: SIT-BIP-0002 commits to the decoded Falcon public key, and the Falcon
signature covers the sighash, never the witness key item. If consensus accepts
more than one key encoding (standard 0x09, radix_triples 0xf1, radix_stream32
0xf2), a relayer who knows only the public key can re-encode a pending spend.
That changes the wtxid and the weight (up to 23 WU) without changing the txid.

Defense FD-1: under a given leaf version, accept only the 0xf2 stream32 frame.
Z3 shows that each stream32 decoder step can be uniquely inverted on the real
parameters. Backward induction from the fixed terminal state then gives
exactly one valid frame per key.

Z3 encoding: each digit is written with the division theorem
(s = Q*t + d, 0 <= d < Q) over unbounded integers instead of bitvector
UDiv/URem. The old bitvectors could not overflow (256*L < 2**32,
2**41 < 2**48), so the formulas mean the same thing. Every query is now linear
integer arithmetic with constant coefficients.

The Turn 1032 file is imported unmodified. Run from the repository root.
'''
import collections
import hashlib
import importlib.util
import json
import random
import tempfile
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'consensus' / 'falcon_first_disclosure_radix.py'
DATASET = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
SEED = 1036
KEYS = 32
MUTATIONS = 64
LENGTH_VECTORS = 2048
FLOOR_WU = 1446
BLOCK_WU = 4000000
TAG = 'Sitoshi/PQKeyCommit'
FORMATS = ('standard', 'radix_triples', 'radix_stream32')
TAG_BYTE = {9: 'standard', 0xf1: 'radix_triples', 0xf2: 'radix_stream32'}
Z3_TIMEOUT_MS = 30000
Z3_TIMES = {}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def load_target():
    spec = importlib.util.spec_from_file_location('fd_radix_target', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def tagged(tag, msg):
    h = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(h + h + msg).digest()


def dsha(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def cs(n):
    if n < 253:
        return bytes([n])
    require(n <= 65535, 'compactsize width')
    return bytes([253]) + n.to_bytes(2, 'little')


def ser_tx(items, with_witness):
    version = (2).to_bytes(4, 'little')
    txin = bytes(range(32)) + (0).to_bytes(4, 'little') + bytes([0]) + bytes.fromhex('fdffffff')
    txout = (50000).to_bytes(8, 'little') + bytes([34, 0x51, 0x20]) + bytes(32)
    body = bytes([1]) + txin + bytes([1]) + txout
    lock = bytes(4)
    if not with_witness:
        return version + body + lock
    wit = cs(len(items)) + b''.join(cs(len(x)) + x for x in items)
    return version + bytes([0, 1]) + body + wit + lock


def tx_profile(items):
    stripped = ser_tx(items, False)
    full = ser_tx(items, True)
    return {'txid': dsha(stripped)[::-1].hex(), 'wtxid': dsha(full)[::-1].hex(),
            'weight': 3 * len(stripped) + len(full)}


def solve(name, *facts, want_model=False):
    solver = z3.Solver()
    solver.set('timeout', Z3_TIMEOUT_MS)
    solver.add(*facts)
    t0 = time.time()
    res = solver.check()
    ZS = round(time.time() - t0, 3)
    Z3_TIMES[name] = ZS
    require(res in (z3.sat, z3.unsat), 'z3 returned unknown for ' + name + ' (' + solver.reason_unknown() + ')')
    if want_model:
        return str(res), (solver.model() if res == z3.sat else None)
    return str(res)


def py_step(Q, L, s, bs):
    '''Plain-Python mirror of one native stream32 step: digit, then refill.'''
    d = s % Q
    st = s // Q
    used = 0
    while st < L:
        st = (st << 8) | bs[used]
        used += 1
    return d, st, used


def z3_stream(Q, L):
    def step(tag):
        t = z3.Int('t_' + tag)
        d = z3.Int('d_' + tag)
        b = [z3.Int('b%d_%s' % (j, tag)) for j in range(3)]
        s = Q * t + d
        dom = [t >= 0, d >= 0, d < Q, s >= L, s < 256 * L]
        dom += [z3.And(x >= 0, x < 256) for x in b]
        c1 = t < L
        s1 = z3.If(c1, t * 256 + b[0], t)
        c2 = s1 < L
        s2 = z3.If(c2, s1 * 256 + b[1], s1)
        c3 = s2 < L
        s3 = z3.If(c3, s2 * 256 + b[2], s2)
        return {'s': s, 't': t, 'b': b, 'dom': dom, 'd': d, 'next': s3, 'c': (c1, c2, c3)}

    a = step('a')
    b = step('b')
    differs = z3.Or(a['s'] != b['s'], a['c'][1] != b['c'][1], a['b'][0] != b['b'][0],
                    z3.And(a['c'][1], a['b'][1] != b['b'][1]))
    out = {
        'step_reads_no_byte': solve('step_reads_no_byte', *a['dom'], z3.Not(a['c'][0])),
        'step_reads_third_byte': solve('step_reads_third_byte', *a['dom'], a['c'][2]),
        'next_state_out_of_range': solve('next_state_out_of_range', *a['dom'],
                                         z3.Or(a['next'] < L, a['next'] >= 256 * L)),
        'step_alias_same_digit_same_next': solve('step_alias_same_digit_same_next', *a['dom'], *b['dom'],
                                                 a['d'] == b['d'], a['next'] == b['next'], differs),
    }
    res, model = solve('control_alias_without_digit_binding', *a['dom'], *b['dom'],
                       a['next'] == b['next'], differs, want_model=True)
    out['control_alias_without_digit_binding'] = res
    replay = False
    if model is not None:
        def val(e):
            return model.eval(e, model_completion=True).as_long()
        sa, sb = val(a['s']), val(b['s'])
        ba = [val(x) for x in a['b']]
        bb = [val(x) for x in b['b']]
        da, na, ua = py_step(Q, L, sa, ba)
        db, nb, ub = py_step(Q, L, sb, bb)
        replay = (na == nb and (sa, ba[:ua]) != (sb, bb[:ub]) and da != db
                  and na == val(a['next']) and nb == val(b['next']))
    return out, replay


def z3_triples(Q):
    out = {}
    for count, width in ((3, 41), (2, 28)):
        def rep(tag):
            ds = [z3.Int('d%d_%d_%s' % (j, count, tag)) for j in range(count)]
            top = z3.Int('top%d_%s' % (count, tag))
            v = sum(ds[j] * Q ** j for j in range(count)) + top * Q ** count
            dom = [z3.And(x >= 0, x < Q) for x in ds] + [top >= 0, v >= 0, v < (1 << width)]
            return v, ds, top, dom
        v, dv, tv, domv = rep('v')
        w, dw, tw, domw = rep('w')
        name = 'group%d_alias' % count
        out[name] = solve(name, *domv, *domw, tv == 0, tw == 0,
                          *[x == y for x, y in zip(dv, dw)], v != w)
    return out


def main():
    start = time.time()
    mod = load_target()
    Q, N, L = mod.Q, mod.N, mod.LOWER
    require(L == Q * 1024 and 256 * L < 2 ** 32, 'decoder parameters')
    rng = random.Random(SEED)
    profile_id = {'radix_triples': 1, 'radix_stream32': 2}
    encoders = {'radix_triples': mod.encode_triples, 'radix_stream32': mod.encode_stream}

    with tempfile.TemporaryDirectory() as folder:
        native = mod.build_native(folder)
        controls = mod.codec_controls(native)

        def to_key(src, frame):
            if src == 'standard':
                if len(frame) != mod.KEY_BYTES or frame[0] != 9:
                    return None
                try:
                    mod.unpack_key(frame)
                except RuntimeError:
                    return None
                return frame
            return mod.restored(native, profile_id[src], frame)

        def from_key(dst, key):
            if dst == 'standard':
                return key
            return encoders[dst](mod.unpack_key(key))

        def any_rule(frame, commit):
            src = TAG_BYTE.get(frame[0]) if frame else None
            if src is None:
                return False
            key = to_key(src, frame)
            return key is not None and tagged(TAG, key) == commit

        def fd1_rule(frame, commit):
            if not frame or frame[0] != 0xf2:
                return False
            key = to_key('radix_stream32', frame)
            return key is not None and tagged(TAG, key) == commit

        script = bytes([0x20]) + bytes(32) + bytes([0xc0])
        control = bytes([0xc0]) + bytes(32)
        conversions = 0
        conversions_verified = 0
        any_variants = []
        fd1_variants = []
        txid_counts = []
        wtxid_counts = []
        weights = {f: [] for f in FORMATS}
        item_bytes = {f: set() for f in FORMATS}
        accepted = {'radix_triples': 0, 'radix_stream32': 0}
        alias = {'radix_triples': 0, 'radix_stream32': 0}
        with mod.oqs.Signature(mod.MECHANISM) as signer, mod.oqs.Signature(mod.MECHANISM) as verifier:
            for i in range(KEYS):
                pk = signer.generate_keypair()
                msg = hashlib.sha256(b'Sitoshi FD-1 audit' + i.to_bytes(4, 'big')).digest()
                sig = signer.sign(msg)
                require(len(sig) == mod.SIG_BYTES and verifier.verify(msg, sig, pk), 'liboqs positive control')
                require(not verifier.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk), 'liboqs negative control')
                commit = tagged(TAG, pk)
                frames = {f: from_key(f, pk) for f in FORMATS}
                for src in FORMATS:
                    key = to_key(src, frames[src])
                    require(key == pk, 'decode to enrolled key')
                    for dst in FORMATS:
                        if dst == src:
                            continue
                        out = from_key(dst, key)
                        conversions += 1
                        back = to_key(dst, out)
                        if back == pk and tagged(TAG, back) == commit and verifier.verify(msg, sig, back):
                            conversions_verified += 1
                any_variants.append(sum(1 for f in FORMATS if any_rule(frames[f], commit)))
                fd1_variants.append(sum(1 for f in FORMATS if fd1_rule(frames[f], commit)))
                profs = {f: tx_profile([sig, frames[f], script, control]) for f in FORMATS}
                txid_counts.append(len({p['txid'] for p in profs.values()}))
                wtxid_counts.append(len({p['wtxid'] for p in profs.values()}))
                for f in FORMATS:
                    weights[f].append(profs[f]['weight'])
                    item_bytes[f].add(len(cs(len(frames[f])) + frames[f]))
                for f in ('radix_triples', 'radix_stream32'):
                    fr = frames[f]
                    for _ in range(MUTATIONS):
                        pos = rng.randrange(1, len(fr))
                        mutated = bytearray(fr)
                        mutated[pos] ^= rng.randrange(1, 256)
                        k = to_key(f, bytes(mutated))
                        if k is not None:
                            accepted[f] += 1
                            if k == pk:
                                alias[f] += 1

    vectors = [[0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2), [i % Q for i in range(N)],
               [(Q - 1 - i) % Q for i in range(N)]]
    vectors += [[rng.randrange(Q) for _ in range(N)] for _ in range(LENGTH_VECTORS)]
    stream_lengths = collections.Counter(len(mod.encode_stream(v)) for v in vectors)
    triples_lengths = collections.Counter(len(mod.encode_triples(v)) for v in vectors[:64])

    zs, control_replayed = z3_stream(Q, L)
    zt = z3_triples(Q)

    if DATASET.exists():
        data = json.loads(DATASET.read_text())
        base_ns = data['profiles']['standard']['median_cpu_ns_per_payment']
        extra_ns = data['profiles']['radix_stream32']['median_paired_extra_cpu_ns_per_payment']
        cpu_source = str(DATASET.relative_to(ROOT))
    else:
        base_ns, extra_ns = 37813.6328125, 1570.4453125
        cpu_source = 'Turn 1032 printed receipt (dataset absent)'
    w_stream = max(weights['radix_stream32'])
    w_std = min(weights['standard'])
    checks_radix = BLOCK_WU // w_stream
    load_radix = checks_radix * (base_ns + extra_ns) / base_ns
    floor_checks = BLOCK_WU // FLOOR_WU

    checks = {
        'target_codec_controls': controls == 35,
        'all_conversions_verify': conversions == KEYS * 6 and conversions_verified == conversions,
        'one_txid_three_wtxids': set(txid_counts) == {1} and set(wtxid_counts) == {3},
        'any_rule_three_variants': set(any_variants) == {3},
        'fd1_one_variant': set(fd1_variants) == {1},
        'no_same_key_mutant': alias['radix_triples'] == 0 and alias['radix_stream32'] == 0,
        'z3_stream_step_unique': zs['step_alias_same_digit_same_next'] == 'unsat' and zs['control_alias_without_digit_binding'] == 'sat',
        'z3_control_model_replays_in_python': control_replayed,
        'z3_stream_invariants': zs['step_reads_no_byte'] == 'unsat' and zs['step_reads_third_byte'] == 'unsat' and zs['next_state_out_of_range'] == 'unsat',
        'z3_triples_unique': all(v == 'unsat' for v in zt.values()),
        'triples_fixed_length': set(triples_lengths) == {876},
        'radix_load_below_floor_bound': load_radix < floor_checks,
    }
    for name, ok in checks.items():
        require(ok, name)
    malleation_wu = w_std - min(weights['radix_stream32'])
    print(json.dumps({
        'status': 'PASS',
        'target': str(TARGET.relative_to(ROOT)),
        'target_sha256': hashlib.sha256(TARGET.read_bytes()).hexdigest(),
        'seed': SEED,
        'keys': KEYS,
        'checks': checks,
        'attack': {
            'public_key_only_conversions': conversions,
            'conversions_verified': conversions_verified,
            'txids_per_spend': sorted(set(txid_counts)),
            'wtxids_per_spend': sorted(set(wtxid_counts)),
            'witness_item_bytes': {f: sorted(item_bytes[f]) for f in FORMATS},
            'modelled_tx_weight': {f: sorted(set(weights[f])) for f in FORMATS},
            'max_relayer_inflation_wu': malleation_wu,
            'feerate_drop_pct': round(100.0 * malleation_wu / w_std, 3),
        },
        'fd1': {
            'rule': 'Falcon first-disclosure key item valid iff tag 0xf2 and the stream32 decoder accepts; 0x09 and 0xf1 invalid under that leaf version',
            'valid_variants_any_rule': sorted(set(any_variants)),
            'valid_variants_fd1': sorted(set(fd1_variants)),
        },
        'mutation_fuzz': {'per_format': KEYS * MUTATIONS, 'accepted_other_key': accepted, 'same_key_alias': alias},
        'stream32_frame_length_histogram': {str(k): v for k, v in sorted(stream_lengths.items())},
        'z3_encoding': 'Unbounded Int linear arithmetic with explicit quotient/remainder (s = Q*t + d, 0 <= d < Q; v = sum d_j*Q^j + top*Q^count). Same meaning as the earlier bitvector UDiv/URem queries, which could not overflow.',
        'z3_timeout_ms_per_query': Z3_TIMEOUT_MS,
        'z3_solve_seconds': Z3_TIMES,
        'z3_stream32': zs,
        'z3_triples': zt,
        'cpu_bound': {
            'source': cpu_source,
            'base_ns': base_ns,
            'extra_ns': extra_ns,
            'radix_disclosure_checks_per_block': checks_radix,
            'radix_equivalent_standard_checks': round(load_radix, 1),
            'floor_bound_checks': floor_checks,
        },
        'scope': 'Real liboqs Falcon-padded-512 keys and signatures; Turn 1032 native decoders imported unmodified. Commitment modelled as a tagged SHA-256 of the 897-byte key; the tapleaf script and control block are 34/33-byte placeholders, so the absolute weights are modelled while the deltas are exact. No Bitcoin Core relay test. The CPU bound is arithmetic from Turn 1032 medians, not a new measurement.',
        'elapsed_s': round(time.time() - start, 2),
    }, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
