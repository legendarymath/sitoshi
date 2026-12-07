'''RT-RX1: is the 870-byte in-band-tag Falcon relay codec (T2575) a bijection?

Attack surface: a relay peer rewrites the 870-byte public-key record. If two
distinct accepted wires decode to the same key, or an accepted wire does not
re-encode to itself, the codec is malleable. The codec is imported unchanged
from implementation/formal/release_falcon_inband_radix_tag_z3.py and its
SHA-256 is recorded. 0 consensus bytes; relay-only.
'''
import collections
import hashlib
import importlib.util
import json
import math
import random
import sys
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation/formal/release_falcon_inband_radix_tag_z3.py'
KEYS = 4
RANDOM_WIRES = 6000
SEED = 0x52583131
ALG = 'Falcon-padded-512'


def load_target():
    spec = importlib.util.spec_from_file_location('t2575_inband', TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


M = load_target()
ROWS, PREFIX, SIZE = M.ROWS, M.PREFIX, M.SIZE
TAG, TAG_SHIFT, ROOT_BASE = M.TAG, M.TAG_SHIFT, M.ROOT_BASE
Q, N = M.Q, M.N


def try_decode(wire):
    try:
        return M.decode(wire)
    except ValueError as exc:
        return str(exc)


def z3_levels():
    out = []
    for i, (count, base, width, scale, pb) in enumerate(ROWS):
        p, l = z3.Ints(f'p{i} l{i}')
        v = p * scale + l
        r, a = v / base, v % base
        dom = [p >= 0, p < pb, l >= 0, l < scale]
        s = z3.Solver(); s.set(timeout=15000)
        s.add(*dom, r < base, z3.Or((a + base * r) / scale != p, (a + base * r) % scale != l))
        reenc = str(s.check())
        p2, l2 = z3.Ints(f'q{i} m{i}')
        s = z3.Solver(); s.set(timeout=15000)
        s.add(*dom, p2 >= 0, p2 < pb, l2 >= 0, l2 < scale, p2 * scale + l2 == v, z3.Or(p2 != p, l2 != l))
        inj = str(s.check())
        s = z3.Solver(); s.set(timeout=15000)
        s.add(*dom, r >= base)
        unused = str(s.check())
        slack = pb * scale - base * base
        out.append({'level': i, 'pairs': count, 'base': base, 'width': width, 'scale': scale,
                    'parent_base': pb, 'slack': slack, 'reencode': reenc, 'injective': inj,
                    'unused_rank': unused})
    return out


def inject(i):
    count, base, width, scale, pb = ROWS[i]
    v = base * base
    if v // scale >= pb:
        return None
    tail, vals = bytearray(), []
    for c in [v] + [0] * (count - 1):
        hi, lo = divmod(c, scale)
        tail += lo.to_bytes(width, 'little')
        vals.append(hi)
    for _, b2, w2, s2, _ in ROWS[i + 1:]:
        nxt = []
        for a, b in zip(vals[::2], vals[1::2]):
            hi, lo = divmod(a + b2 * b, s2)
            tail += lo.to_bytes(w2, 'little')
            nxt.append(hi)
        vals = nxt
    pre = sum(c * w for c, _, w, _, _ in ROWS[:i])
    wire = bytes(pre) + bytes(tail) + (vals[0] | (TAG << TAG_SHIFT)).to_bytes(2, 'little')
    return wire


def bitflip_panel():
    stats = collections.Counter()
    reasons = collections.Counter()
    distinct_ok = True
    for k in range(KEYS):
        digest = hashlib.sha256(b'Sitoshi/RT-RX1/' + k.to_bytes(4, 'big')).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(digest)
        rec = M.encode(pk)
        if len(rec) != SIZE or M.decode(rec) != pk:
            raise RuntimeError('baseline roundtrip')
        stats['roundtrip_ok'] += 1
        seen, acc_k = set(), 0
        with oqs.Signature(ALG) as ver:
            if not ver.verify(digest, sig, pk):
                raise RuntimeError('baseline verify')
            for pos in range(SIZE):
                for bit in range(8):
                    w = bytearray(rec); w[pos] ^= 1 << bit; w = bytes(w)
                    res = try_decode(w)
                    stats['flips'] += 1
                    if isinstance(res, str):
                        stats['rejected'] += 1
                        reasons[res] += 1
                        if pos == SIZE - 1 and bit >= 6:
                            stats['tag_bit_rejected'] += 1
                        continue
                    stats['accepted'] += 1
                    acc_k += 1
                    if pos == SIZE - 1 and bit >= 6:
                        stats['tag_bit_accepted'] += 1
                    if res == pk:
                        stats['alias_to_original'] += 1
                    if M.encode(res) != w:
                        stats['reencode_mismatch'] += 1
                    seen.add(res)
                    if ver.verify(digest, sig, res):
                        stats['mutant_verifies_original_sig'] += 1
        distinct_ok &= len(seen) == acc_k
    return dict(stats), dict(reasons), distinct_ok


def random_panel():
    rng = random.Random(SEED)
    acc = mism = 0
    for _ in range(RANDOM_WIRES):
        w = rng.randbytes(SIZE)
        res = try_decode(w)
        if isinstance(res, str):
            continue
        acc += 1
        if M.encode(res) != w:
            mism += 1
    log2p = N * math.log2(Q) - 8 * SIZE
    p = 2.0 ** log2p
    exp = RANDOM_WIRES * p
    sd = math.sqrt(RANDOM_WIRES * p * (1 - p))
    return {'wires': RANDOM_WIRES, 'accepted': acc, 'reencode_mismatch': mism, 'log2_p': round(log2p, 4),
            'p': round(p, 6), 'expected': round(exp, 2), 'sd': round(sd, 2),
            'z': round((acc - exp) / sd, 3)}


def vectors_v3_scan():
    hits = []
    for base in (ROOT / 'specs/drafts', ROOT / 'implementation'):
        if not base.exists():
            continue
        for f in base.rglob('*.json'):
            try:
                with open(f, 'rb') as fh:
                    if b'sit-falcon-e1-vectors/3' in fh.read(4096):
                        hits.append(str(f.relative_to(ROOT)))
            except OSError:
                pass
    return sorted(hits)


def main():
    t0 = time.time()
    checks = {}
    checks['layout_868_14161_870'] = (PREFIX, ROOT_BASE, SIZE) == (868, 14161, 870) and len(ROWS) == 9
    levels = z3_levels()
    checks['z3_reencode_unsat_all_levels'] = all(r['reencode'] == 'unsat' for r in levels)
    checks['z3_injective_unsat_all_levels'] = all(r['injective'] == 'unsat' for r in levels)
    checks['z3_unused_rank_sat_iff_slack'] = all((r['unused_rank'] == 'sat') == (r['slack'] > 0) for r in levels)
    inj = {}
    for i, r in enumerate(levels):
        w = inject(i)
        if w is None:
            inj[i] = 'no_slack'
            continue
        if len(w) != SIZE:
            inj[i] = 'bad_len'
            continue
        inj[i] = try_decode(w) if isinstance(try_decode(w), str) else 'ACCEPTED'
    slack_levels = [i for i, r in enumerate(levels) if r['slack'] > 0]
    checks['some_levels_have_slack'] = len(slack_levels) > 0
    checks['unused_rank_rejected_every_slack_level'] = all(inj[i] == 'unused inner rank' for i in slack_levels)
    checks['no_slack_levels_match_z3'] = all((inj[i] == 'no_slack') == (levels[i]['slack'] == 0) for i in range(len(levels)))
    flips, reasons, distinct_ok = bitflip_panel()
    checks['roundtrip_fresh_keys'] = flips.get('roundtrip_ok', 0) == KEYS
    checks['bitflips_all_tried'] = flips.get('flips', 0) == KEYS * SIZE * 8
    checks['bitflip_zero_alias'] = flips.get('alias_to_original', 0) == 0
    checks['bitflip_zero_reencode_mismatch'] = flips.get('reencode_mismatch', 0) == 0
    checks['bitflip_accepted_keys_distinct'] = distinct_ok
    checks['tag_bit_flips_all_rejected'] = flips.get('tag_bit_rejected', 0) == 2 * KEYS and flips.get('tag_bit_accepted', 0) == 0
    checks['mutant_keys_never_verify_original_sig'] = flips.get('mutant_verifies_original_sig', 0) == 0
    checks['some_flips_accepted_some_rejected'] = flips.get('accepted', 0) > 0 and flips.get('rejected', 0) > 0
    rnd = random_panel()
    checks['random_reencode_identical'] = rnd['reencode_mismatch'] == 0
    checks['random_acceptance_matches_bijection_5sd'] = abs(rnd['z']) <= 5.0
    v3 = vectors_v3_scan()
    failures = [k for k, v in checks.items() if not v]
    token = 'RT_RX1_INBAND_RADIX_BIJECTIVE_NO_RELAY_MALLEABILITY' if not failures else 'RT_RX1_FAIL'
    out = {
        'target': str(TARGET.relative_to(ROOT)),
        'target_sha256': hashlib.sha256(TARGET.read_bytes()).hexdigest(),
        'levels': levels,
        'slack_levels': slack_levels,
        'injection_results': inj,
        'bitflip_stats': flips,
        'bitflip_reject_reasons': reasons,
        'random_panel': rnd,
        'rt_h21a_vectors_v3_present': v3,
        'credit': 'T2575 in-band-tag codec: bijective on Z_q^512 under Z3 per-level lemmas, all-level unused-rank injection, exhaustive single-bit flips and random-wire acceptance rate. No relay-key malleability.',
        'demands': {
            'RT-RX1a': 'Any relay codec revision must rerun this gate unchanged (target hash recorded).',
            'RT-H2.1a': 'Open unless rt_h21a_vectors_v3_present is non-empty: fold the 48 +-2047/+-2048/+-2175 vectors into sit-falcon-e1-vectors/3.'
        },
        'scope': 'Relay-only public-key codec; witness/consensus uses the stock 897-byte key. One x86_64 liboqs build. 0 consensus bytes; FA 1630 / FE-1 1817 WU unchanged.',
        'veto_effect': 'T2575 codec cleared; R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records and RT-H2.1a.',
        'checks': checks,
        'checks_passed': sum(checks.values()),
        'checks_total': len(checks),
        'failures': failures,
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=False, default=str))
    print(f"{'PASS' if not failures else 'FAIL'}: RT-RX1 | {token} | slack_levels={slack_levels} | flips acc={flips.get('accepted', 0)} rej={flips.get('rejected', 0)} alias={flips.get('alias_to_original', 0)} sigok={flips.get('mutant_verifies_original_sig', 0)} | random acc={rnd['accepted']}/{rnd['wires']} z={rnd['z']} | v3={bool(v3)} | {out['checks_passed']}/{out['checks_total']} checks")
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
