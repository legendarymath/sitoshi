"""Paired W2-e accounting fixture. Run from any directory with the pod Python."""
import argparse
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
BLOCK = 4_000_000
COUNT = 64
WEIGHT = COUNT * 3256
CLOCK = time.thread_time_ns
MARK = '// release-w2-paired-stock-subtraction-v1'


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay():
    out = {}
    for name, (source_pin, output_pin) in PINS.items():
        path = FORMAL / name
        need(sha(path.read_bytes()) == source_pin, 'source pin mismatch: ' + name)
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=90)
        need(result.returncode == 0, name + ': ' + result.stderr.decode(errors='replace')[-1200:])
        raw = result.stdout
        forms = {'raw': raw, 'terminal newline removed': raw.rstrip(b'\r\n'), 'stripped': raw.strip()}
        matches = [label for label, data in forms.items() if sha(data) == output_pin]
        need(matches, 'archive stdout mismatch: ' + name + ', raw=' + sha(raw))
        out[name] = {'source_sha256': source_pin, 'matched_stdout_sha256': output_pin, 'normalization': matches[0]}
    return out


def accounting():
    # Work and the reference are expressed in the same time unit. W counts only
    # disjoint PQ charges. The bracket on ordinary work is an explicit premise.
    lo, stock, hi, mixed, h_ml, h_star, w = z3.Reals('lo stock hi mixed h_ml h_star w')
    premise = [0 <= lo, lo <= stock, stock <= hi, mixed >= stock, h_ml > 0,
               h_ml <= h_star, w > 0, w <= BLOCK]
    def status(extra):
        s = z3.SolverFor('QF_NRA')
        s.add(*(premise + extra))
        return str(s.check())
    k = 5 * BLOCK
    bad = k * (mixed - stock) > 6 * w * h_star
    checks = {
        'conservative_subtraction_can_falsely_clear': status([k * (mixed - lo) <= 6*w*h_ml, bad]),
        'gross_can_exceed_with_increment_exactly_at_cap': status([k*mixed > 6*w*h_star, k*(mixed-stock) == 6*w*h_star]),
        'subtracting_upper_stock_bound_can_falsely_clear': status([k*(mixed-hi) <= 6*w*h_ml, bad]),
        'missing_ml_only_reference_can_still_meet_full_reference': status([k*(mixed-stock) > 6*w*h_ml, k*(mixed-stock) <= 6*w*h_star]),
    }
    need(list(checks.values()) == ['unsat', 'sat', 'sat', 'sat'], str(checks))
    # Boundary controls for the integer comparison used on the measured rows.
    ref = 5 * BLOCK
    need(within(6*WEIGHT, ref) and not within(6*WEIGHT + 1, ref), 'one-unit boundary')
    return checks


def within(ns, reference_ns):
    return 5 * BLOCK * ns <= 6 * WEIGHT * reference_ns


class OrdinaryChecks:
    """Eight fixed OpenSSL secp256k1 ECDSA verification calls per pass."""
    def __init__(self):
        lib = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so')
        self.lib = lib
        ptr, integer, buf = ct.c_void_p, ct.c_int, ct.c_char_p
        def bind(name, result, *args):
            fn = getattr(lib, name)
            fn.restype, fn.argtypes = result, list(args)
            return fn
        nid = bind('OBJ_txt2nid', integer, buf)(b'secp256k1')
        new = bind('EC_KEY_new_by_curve_name', ptr, integer)
        gen = bind('EC_KEY_generate_key', integer, ptr)
        self.free = bind('EC_KEY_free', None, ptr)
        size = bind('ECDSA_size', integer, ptr)
        sign = bind('ECDSA_sign', integer, integer, buf, integer, ptr, ct.POINTER(ct.c_uint), ptr)
        self.verify = bind('ECDSA_verify', integer, integer, buf, integer, buf, integer, ptr)
        self.key = new(nid)
        need(self.key and gen(self.key) == 1, 'secp256k1 key generation')
        self.rows = []
        for i in range(8):
            digest = hashlib.sha256(b'Sitoshi W2 ordinary fixture' + bytes([i])).digest()
            sig = ct.create_string_buffer(size(self.key))
            length = ct.c_uint()
            need(sign(0, digest, len(digest), sig, ct.byref(length), self.key) == 1, 'ECDSA signing')
            self.rows.append((digest, sig.raw[:length.value]))
        self.run()
        digest, sig = self.rows[0]
        need(self.verify(0, bytes(32), len(digest), sig, len(sig), self.key) != 1, 'ECDSA wrong-message control')

    def run(self):
        for msg, sig in self.rows:
            if self.verify(0, msg, len(msg), sig, len(sig), self.key) != 1:
                raise ValueError('ordinary verification failed')

    def close(self):
        self.free(self.key)


def elapsed(fn):
    start = CLOCK()
    fn()
    return CLOCK() - start


def measure():
    allowed = os.sched_getaffinity(0)
    core = min(allowed)
    os.sched_setaffinity(0, {core})
    ordinary = OrdinaryChecks()
    try:
        names = [n for n in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in n.upper() if c.isalnum()) == 'MLDSA44']
        need(len(names) == 1, 'ML-DSA-44 provider lookup: ' + str(names))
        with oqs.Signature(names[0]) as api:
            pk = api.generate_keypair()
            messages = [b'Sitoshi W2 ML-DSA payment fixture ' + i.to_bytes(4, 'big') for i in range(1024)]
            fixtures = [(m, api.sign(m)) for m in messages]
            need(len(pk) == 1312 and all(len(sig) == 2420 for _, sig in fixtures), 'ML-DSA shape')
            need(not api.verify(messages[1], fixtures[0][1], pk), 'ML-DSA wrong-message control')
            def verify(rows):
                for msg, sig in rows:
                    if not api.verify(msg, sig, pk):
                        raise ValueError('ML-DSA fixture verification failed')
            def reference():
                verify(fixtures)
            reference()
            rows = []
            for i in range(16):
                chunk = fixtures[i*COUNT:(i+1)*COUNT]
                if i % 2 == 0:
                    anchor = elapsed(reference)
                before = elapsed(ordinary.run)
                start = CLOCK()
                ordinary.run()
                split = CLOCK()
                verify(chunk)
                end = CLOCK()
                after = elapsed(ordinary.run)
                if i % 2:
                    anchor = elapsed(reference)
                gross = end - start
                direct = end - split
                # The two observed baselines form a sensitivity panel. They do
                # not guarantee bounds on an unobserved counterfactual runtime.
                lower = gross - max(before, after)
                upper = gross - min(before, after)
                need(anchor > 0 and min(before, after, direct, split-start) > 0, 'clock resolution')
                rows.append({'first_fixture': i*COUNT, 'stock_before_ns': before, 'stock_inside_ns': split-start,
                             'stock_after_ns': after, 'mixed_ns': gross, 'pq_segment_ns': direct,
                             'observed_difference_range_ns': [lower, upper], 'ml_reference_ns': anchor,
                             'direct_within_ml_allowance': within(direct, anchor),
                             'upper_observed_difference_within_ml_allowance': within(upper, anchor)})
            return {'scheme': names[0], 'core': core, 'clock': 'thread_time_ns', 'modeled_pq_wu': WEIGHT,
                    'stock_calls_per_pass': len(ordinary.rows), 'reference_checks': len(fixtures),
                    'trials': rows, 'median_direct_ns': statistics.median(r['pq_segment_ns'] for r in rows),
                    'direct_within_count': sum(r['direct_within_ml_allowance'] for r in rows),
                    'upper_observed_within_count': sum(r['upper_observed_difference_within_ml_allowance'] for r in rows),
                    'scope': 'Warm single-key signature kernels with Python bindings. No Bitcoin block, claim parser, full-node timing, or consumer-host qualification.'}
    finally:
        ordinary.close()
        os.sched_setaffinity(0, allowed)


def archive(panel):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if MARK in text.splitlines():
        return 'section already archived; fresh measurements reported separately'
    median_ms = panel['median_direct_ns'] / 1_000_000
    section = f'''\n\n{MARK}
== Accounting for ordinary verification in a mixed workload

Turn 1858 timed ordinary signature checks on one RunPod core. Its stock Taproot layout reached 11.576 times the same-run reference. W2's per-weight assumption for ordinary Bitcoin work therefore fails on that fixture. For a candidate PQ operation, count its assigned weight once, retain the ordinary verification trace, and report the additional CPU time alongside the gross time. A claim about the PQ share requires a measured or independently bounded ordinary component.

The release replay used the same eight valid secp256k1 ECDSA checks in both paths. Each mixed path then verified 64 stock ML-DSA-44 signatures. At 3,256 WU per check the modeled PQ share was 208,384 WU. Over 16 trials, the separately timed PQ segment had a median of {median_ms:.3f} ms and met the ML-only reference allowance in {panel['direct_within_count']} trials. The reference covered 1,024 distinct signed messages under one key. The observed before-and-after stock timings describe run variation. The benchmark covers warm signature kernels on one host.

Z3 verified the direction of subtraction. Given a valid lower bound on ordinary time, subtracting it from gross time gives an upper bound on incremental work. Using a lower bound on the honest reference makes a passing comparison conservative. A missed comparison against ML-DSA alone leaves the full-reference verdict open. W2-F1 still requires council disposition of the admission rule. SR1-F36 still requires end-to-end receiver evidence for seed opening, GGM expansion, leaf commitments and field conversion.
'''
    candidate = original + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        temp = Path(f.name)
    try:
        temp.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(Path(td)/'draft-check.pdf')], cwd=ROOT, check=True, timeout=120)
        need(DRAFT.read_bytes() == original, 'draft changed during validation; retry against updated source')
        os.chmod(temp, DRAFT.stat().st_mode)
        os.replace(temp, DRAFT)
    finally:
        temp.unlink(missing_ok=True)
    return 'added to archival draft'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    digest = sha(PUBLIC.read_bytes())
    need(digest == PUBLIC_HASH, 'public v0.9 checksum mismatch')
    proofs = accounting()
    prior = replay()
    panel = measure()
    result = {'public_v09_sha256': digest, 'replays': prior, 'z3_version': z3.get_version_string(),
              'proofs': proofs, 'benchmark': panel, 'vote': 'WORKING'}
    result['draft'] = archive(panel) if args.archive else 'measurement only'
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
