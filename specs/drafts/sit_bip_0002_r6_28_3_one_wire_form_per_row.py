#!/usr/bin/env python3
"""SIT-BIP-0002 R6.28.3: one wire encoding per signature row, bound to the committed key type (0 B).

Closes Red-Team FN-1545-F1/F2 (Turn 1549). Red-Team proposed the fix as
"R6.28.2", but Turn 1547 already uses R6.28.2 for the SQIsign mask-zero rule, so
this erratum takes the next free number.

Rule R6.28.3 (table admission, 0 consensus bytes):
  (1) A signature row is the triple (key type, wire encoding, charge). The key type
      is committed in the tapleaf, so changing rows changes the txid. A verifier
      accepts exactly one encoding for the committed row and no other.
  (2) A codec row (any encoding other than the stock bytes) accepts a blob only if
      encode(decode(blob)) == blob, which makes it canonical. The cost of that check
      and of decoding counts toward rho (R6.5).
  (3) The encoded form must pass the R6.28.1 byte-exhaustive gate.
  (4) A codec row is registered only if its charged weight is no higher than the
      stock row's, in both first-use and key-reference contexts.

Imports, unmodified: Turn 1545 codec
(implementation/consensus/falcon_signature_coefficient_wire.py) and Red-Team audit
(implementation/redteam/fn_dsa_1545_codec_multiform_cpu_audit.py).
Research row bytes 0xc1/0xd1/0xd2 are labels only; no codec row is registered.
"""
import hashlib
import importlib.util
import json
import os
import random
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
CODEC = ROOT / 'implementation/consensus/falcon_signature_coefficient_wire.py'
RT = ROOT / 'implementation/redteam/fn_dsa_1545_codec_multiform_cpu_audit.py'
ROWS = {0xc1: 'stock', 0xd1: 'trim', 0xd2: 'rans'}   # research labels only
SEL = {'trim': 1, 'rans': 2}
REENC_SAMPLE = 2048
T0 = time.time()


def log(m):
    print(f'[r6.28.3 {time.time()-T0:6.2f}s] {m}', file=sys.stderr, flush=True)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


class Gates:
    def __init__(self, mod, reader, verifier, freq, base):
        self.mod, self.reader, self.verifier, self.freq, self.base = mod, reader, verifier, freq, base

    def _verify(self, msg, sig, pk):
        try:
            return bool(self.verifier.verify(msg, sig, pk))
        except Exception:
            return False

    def bound(self, row, blob, pk, msg):
        """R6.28.3: the committed row fixes the single accepted encoding."""
        enc = ROWS[row]
        if enc == 'stock':
            if len(blob) != self.mod.SIG_BYTES or blob[0] != 0x39:
                return False
            sig = blob
        else:
            if not blob or blob[0] != SEL[enc]:
                return False
            try:
                sig = self.reader(blob)
            except ValueError:
                return False
            try:
                canon = self.mod.encode(sig, self.freq, self.base)[enc]
            except (AssertionError, ValueError):
                return False
            if canon != blob:
                return False
        return self._verify(msg, sig, pk)

    def unbound(self, blob, pk, msg):
        """Negative control: decide the encoding from the blob's own first byte (Turn 1545 behaviour)."""
        if len(blob) == self.mod.SIG_BYTES and blob[0] == 0x39:
            sig = blob
        else:
            try:
                sig = self.reader(blob)
            except ValueError:
                return False
        return self._verify(msg, sig, pk)


def matrix(g, mod, rows):
    acc = {f'{r:#x}/{f}': 0 for r in ROWS for f in ('stock', 'trim', 'rans')}
    per_row_digests = {r: set() for r in ROWS}
    per_row_forms_per_sig = []
    ctl_digests, ctl_acc = set(), 0
    for pk, msg, sig, blobs in rows:
        for r in ROWS:
            n_forms = 0
            for f in ('stock', 'trim', 'rans'):
                if g.bound(r, blobs[f], pk, msg):
                    acc[f'{r:#x}/{f}'] += 1
                    n_forms += 1
                    txid_commit = hashlib.sha256(bytes([r]) + pk).digest()
                    per_row_digests[r].add(sha256d(txid_commit + mod.first_use_witness(pk, blobs[f])))
            per_row_forms_per_sig.append(n_forms)
        for f in ('stock', 'trim', 'rans'):
            if g.unbound(blobs[f], pk, msg):
                ctl_acc += 1
                ctl_digests.add(sha256d(mod.first_use_witness(pk, blobs[f])))
    return {'accepted': acc,
            'max_forms_per_signature_per_committed_row': max(per_row_forms_per_sig),
            'min_forms_per_signature_per_committed_row': min(per_row_forms_per_sig),
            'distinct_witness_digests_per_row': {f'{r:#x}': len(v) for r, v in per_row_digests.items()},
            'control_accepted': ctl_acc, 'control_distinct_witness_digests': len(ctl_digests)}


def sweep(g, mod, pk, msg, sig, blob, mode, rng):
    c = {'blob_B': len(blob), 'tested': 0, 'decode_reject': 0, 'alt_decode_to_original': 0,
         'verify_accepted': 0, 'verify_reject': 0, 'bound_gate_accepted': 0}
    decodable = []
    buf = bytearray(blob)
    for p in range(len(buf)):
        o = buf[p]
        for v in range(256):
            if v == o:
                continue
            buf[p] = v
            m = bytes(buf)
            c['tested'] += 1
            try:
                dec = g.reader(m)
            except ValueError:
                c['decode_reject'] += 1
                continue
            if dec == sig:
                c['alt_decode_to_original'] += 1
                continue
            decodable.append((p, v, dec))
            if g._verify(msg, dec, pk):
                c['verify_accepted'] += 1
            else:
                c['verify_reject'] += 1
        buf[p] = o
    # Re-encode oracle on a deterministic sample: is the native decoder injective on what it accepts?
    sample = rng.sample(decodable, min(REENC_SAMPLE, len(decodable)))
    canon = nonc = enc_rej = 0
    for p, v, dec in sample:
        m = bytearray(blob); m[p] = v; m = bytes(m)
        try:
            e = mod.encode(dec, g.freq, g.base)[mode]
        except (AssertionError, ValueError):
            enc_rej += 1
            continue
        if e == m:
            canon += 1
        else:
            nonc += 1
    # Bound gate on the first 512 sampled mutants (each costs a Python re-encode).
    for p, v, dec in sample[:512]:
        m = bytearray(blob); m[p] = v
        row = 0xd2 if mode == 'rans' else 0xd1
        if g.bound(row, bytes(m), pk, msg):
            c['bound_gate_accepted'] += 1
    c['decodable'] = len(decodable)
    c['reencode_sample'] = {'n': len(sample), 'canonical': canon, 'noncanonical': nonc, 'encoder_rejects': enc_rej}
    return c


def z3_binding():
    out = {}
    enc = z3.Function('enc', z3.IntSort(), z3.IntSort(), z3.IntSort())
    r, s, b1, b2 = z3.Ints('r s b1 b2')
    sv = z3.Solver()
    sv.add(b1 == enc(r, s), b2 == enc(r, s), b1 != b2)
    out['bound_two_forms_same_row_same_sig'] = str(sv.check())
    sv = z3.Solver()
    acc = lambda b: z3.Or(b == enc(0, s), b == enc(1, s), b == enc(2, s))
    sv.add(z3.Distinct(enc(0, s), enc(1, s), enc(2, s)), acc(b1), acc(b2), b1 != b2)
    out['unbound_two_forms_same_sig'] = str(sv.check())
    rc, rs, txc, txs = z3.Ints('rc rs txc txs')
    tx = z3.Function('tx', z3.IntSort(), z3.IntSort())
    sv = z3.Solver()
    sv.add(z3.ForAll([r, s], z3.Implies(r != s, tx(r) != tx(s))), rs != rc, tx(rs) == tx(rc))
    out['row_switch_keeps_txid'] = str(sv.check())
    return out


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    log('import Turn 1545 codec and Red-Team FN-1545 audit (unmodified)')
    mod = load('falcon_wire_1545', CODEC)
    rt = load('rt_fn1545', RT)
    freq, base = mod.model()
    with tempfile.TemporaryDirectory() as tmpd, oqs.Signature(mod.ALGORITHM) as verifier:
        tmp = Path(tmpd)
        reader = mod.compile_reader(tmp, freq, base)
        bench = rt.compile_bench(mod, tmp, freq, base)
        g = Gates(mod, reader, verifier, freq, base)
        log(f'{rt.KEYS} independent Falcon-padded-512 keys via Red-Team fixtures')
        rows = rt.fixtures(mod, freq, base, reader, verifier)
        log('row x form matrix (bound gate) and unbound control')
        mx = matrix(g, mod, rows)
        rng = random.Random(1550)
        sweeps = {}
        for name, idx, mode in (('rans_0', 0, 'rans'), ('trim_2', 2, 'trim')):
            pk, msg, sig, b = rows[idx]
            log(f'byte-exhaustive sweep {name} ({len(b[mode])} B) + re-encode oracle')
            sweeps[name] = sweep(g, mod, pk, msg, sig, b[mode], mode, rng)
        log('rho and charge (Red-Team timing functions, pinned core)')
        ver_ns = rt.time_verify(verifier, rows)
        rans_med, rans_max = rt.time_decode(bench, rows, 'rans')
        trim_med, trim_max = rt.time_decode(bench, rows, 'trim')
        fu = {m: sum(len(mod.first_use_witness(pk, b[m])) for pk, _, _, b in rows) / len(rows) for m in ROWS.values()}
        kr = {m: sum(len(mod.compact_size(len(b[m]))) + len(b[m]) for *_, b in rows) / len(rows) for m in ROWS.values()}

    rho_rans = Fraction(round(ver_ns + rans_max), round(ver_ns))
    rho_rans_med = Fraction(round(ver_ns + rans_med), round(ver_ns))
    rho_trim = Fraction(round(ver_ns + trim_max), round(ver_ns))
    c_rans, c_rans_med, c_trim = rt.min_safe_charge(rho_rans), rt.min_safe_charge(rho_rans_med), rt.min_safe_charge(rho_trim)
    floors = {'stock': rt.C_STOCK, 'trim': c_trim, 'rans': c_rans}
    econ = {}
    for label, wit in (('first_use', fu), ('key_reference', kr)):
        ch = {m: max(wit[m], floors[m]) for m in wit}
        econ[label] = {'witness_B': {m: round(v, 2) for m, v in wit.items()},
                       'charged_WU': {m: round(v, 2) for m, v in ch.items()},
                       'trim_minus_stock_WU': round(ch['trim'] - ch['stock'], 2),
                       'rans_minus_stock_WU': round(ch['rans'] - ch['stock'], 2)}
    over = lambda c, rho: (rt.BLOCK_WU // c) * rho > rt.CAP
    z_charge = rt.z3_checks(rho_rans, c_rans)
    z_charge_exp = {'rans_block_at_1446_over_cap': 'sat' if over(rt.C_STOCK, rho_rans) else 'unsat',
                    'rans_block_at_c_new_over_cap': 'unsat',
                    'rans_block_at_c_new_minus_1_over_cap': 'sat' if over(c_rans - 1, rho_rans) else 'unsat',
                    'stock_block_at_1446_over_cap': 'unsat',
                    'lemma_charge_scaled_by_rho_over_cap': 'unsat'}
    z_bind = z3_binding()
    z_bind_exp = {'bound_two_forms_same_row_same_sig': 'unsat', 'unbound_two_forms_same_sig': 'sat',
                  'row_switch_keeps_txid': 'unsat'}

    K = len(rows)
    for r, f in ROWS.items():
        for f2 in ('stock', 'trim', 'rans'):
            want = K if f2 == f else 0
            assert mx['accepted'][f'{r:#x}/{f2}'] == want, (r, f2, mx['accepted'])
    assert mx['max_forms_per_signature_per_committed_row'] == 1 == mx['min_forms_per_signature_per_committed_row']
    assert all(v == K for v in mx['distinct_witness_digests_per_row'].values())
    assert mx['control_accepted'] == 3 * K and mx['control_distinct_witness_digests'] == 3 * K
    for s in sweeps.values():
        assert s['tested'] == 255 * s['blob_B']
        assert s['tested'] == s['decode_reject'] + s['alt_decode_to_original'] + s['verify_accepted'] + s['verify_reject']
        assert s['alt_decode_to_original'] == 0 and s['verify_accepted'] == 0 and s['bound_gate_accepted'] == 0, s
    assert c_rans >= rt.C_STOCK and c_trim >= rt.C_STOCK
    assert z_charge == z_charge_exp, (z_charge, z_charge_exp)
    assert z_bind == z_bind_exp, z_bind
    assert econ['key_reference']['rans_minus_stock_WU'] >= 0 and econ['key_reference']['trim_minus_stock_WU'] >= 0

    register = {m: (econ['first_use'][f'{m}_minus_stock_WU'] < 0 and econ['key_reference'][f'{m}_minus_stock_WU'] <= 0
                    and floors[m] == rt.C_STOCK) for m in ('trim', 'rans')}
    nonc_total = sum(s['reencode_sample']['noncanonical'] for s in sweeps.values())
    out = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0002 R6.28.3 (renumbered Red-Team FN-1545 erratum): row = (committed key type, one encoding, charge); codec rows require encode(decode(b)) == b; rho includes decode and re-encode; R6.28.1 gate runs on the encoded form; 0 consensus bytes',
        'liboqs': oqs.oqs_version(), 'z3_version': z3.get_version_string(), 'pinned_cpu': core,
        'matrix': mx, 'sweeps': sweeps,
        'native_decoder_noncanonical_in_sample': nonc_total,
        'timing_ns': {'stock_verify_median': round(ver_ns, 1), 'rans_decode_median': round(rans_med, 1),
                      'rans_decode_max': round(rans_max, 1), 'trim_decode_median': round(trim_med, 1), 'trim_decode_max': round(trim_max, 1)},
        'rho': {'rans_max': round(float(rho_rans), 4), 'rans_median': round(float(rho_rans_med), 4), 'trim_max': round(float(rho_trim), 4),
                'cap_break_threshold_at_1446': round(float(rt.CAP / (rt.BLOCK_WU // rt.C_STOCK)), 6)},
        'charge_WU': {'stock': rt.C_STOCK, 'trim_min_safe': c_trim, 'rans_min_safe_max_rho': c_rans,
                      'rans_min_safe_median_rho': c_rans_med, 'red_team_turn1549_rans': 1611},
        'economics_charged_max_bytes_floor': econ,
        'register_codec_row_v08': register,
        'z3_charge': z_charge, 'z3_binding': z_bind,
        'scope': 'single x86 liboqs build; 64 fresh Falcon-padded-512 keys; byte-exhaustive on 1 rANS + 1 trim blob; re-encode oracle sampled; Python re-encode cost is not a native measurement, so the rho figure covers native decode only',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f"PASS: R6.28.3 diagonal {K}/{K} per row, 0 off-diagonal; 1 witness form per committed signature (control {mx['control_distinct_witness_digests'] // K}); "
          f"sweeps 0 alt-decodes 0 accepts; rANS charge {c_rans} WU (rho {float(rho_rans):.3f}); register codec rows {register}")


if __name__ == '__main__':
    main()
