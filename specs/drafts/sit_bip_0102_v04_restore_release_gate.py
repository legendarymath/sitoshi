#!/usr/bin/env python3
'''SIT-BIP-0102 v0.4 integration gate: seed-only restore, signature re-release, offline fee approval.

SIT-BIP-0102 stays frozen at R5. Its proposal entry still lists integrated restoration and durable
signature release as open. This file changes no rule. It drives R5's fixture validator and R5's
independent blind validator (stock liboqs-python verify) through the whole wallet path.

  A  Seed-only restore. A wallet holds 14 deposits (13 at indexes below 1,024 and one at 1,500)
     among foreign coins and signs a sweep of the 13. A fresh wallet object holding only the seed
     re-derives the ML-DSA-44 key and receive tree, scans indexes 0..1,023, orders inputs by
     (index, outpoint), compresses aligned runs, and must rebuild the same stripped transaction,
     witness and wtxid. Chain order or no compression stay valid but change txid or wtxid.
  B  Re-release. The signer logs (txid, digest, fee shown, outpoints) before it releases a signature.
     Deterministic FIPS 204 signing (rnd = 0^32) re-releases identical bytes after a crash. A fee bump
     needs a new log entry and spends the same outpoints, so at most the larger fee is paid. Stock
     liboqs hedged signing is measured separately: same txid, possibly a different wtxid.
  C  Offline fee approval. The device computes the fee from the prevout amounts it signs. A host
     that under- or over-reports one input by 50,000 sat gets 'signature'. A mutant signer that
     omits prevouts from the digest is still rejected by the frozen rule, but a validator that also
     drops prevouts accepts it and pays the hidden 51,000-sat fee.

Scope: synthetic outpoints, R5 fixture wire, seeded ML-DSA-44 via native liboqs. No bitcoind, no device.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import statistics
import struct
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
R5_PATH = HERE / 'sit_bip_0102_r5_frozen_gate.py'
TAG = b'Sitoshi/SIT-BIP-0102/v04-restore/'
SEED = b'v0.4-restore-wallet'
OTHER = b'v0.4-restore-other'
WINDOW, FULL = 1024, 4096
IN_WINDOW = list(range(8, 16)) + [20, 21, 33, 33, 500]
OUT_OF_WINDOW = 1500
FEE, BUMP, HIDDEN = 1_000, 2_000, 50_000


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.4 restore gate: ' + str(msg))
    sys.exit(1)


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R5 = load('sit_bip_0102_r5_for_v04_restore', R5_PATH)
S, RT = R5.S, R5.RT
with warnings.catch_warnings():
    warnings.simplefilter('ignore')
    import oqs  # noqa: E402
EXT = R5.P2WPKH


def u32(i):
    return struct.pack('<I', i)


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def txid(tx):
    return sha256d(tx.stripped())[::-1].hex()


def wtxid(tx, w):
    st = tx.stripped()
    wb = b''.join(S.stack(x) for x in w)
    return sha256d(st[:4] + bytes([0, 1]) + st[4:-4] + wb + st[-4:])[::-1].hex()


def fee_of(tx, coins):
    return sum(coins[p][0] for p in tx.points) - sum(a for a, _ in tx.outputs)


class Wallet:
    def __init__(self, det, seed):
        det.reset(seed)
        det.xi = lambda i: hashlib.sha256(TAG + seed + b'/ml-dsa-44/' + u32(i)).digest()
        self.pk, self.sk = det.keypair()
        self.root = hashlib.sha256(TAG + seed + b'/receive-tree').digest()
        self.kh = S.tagged('key', self.pk)
        self.det = det

    def spk(self, ix):
        return S.script(self.kh, S.wallet_node(self.root, ix, 0))

    def scan(self, chain, window):
        table = {self.spk(ix): ix for ix in range(window)}
        return sorted(((table[s], p, a, s) for p, a, s in chain if s in table), key=lambda r: (r[0], r[1]))

    def sweep(self, rows, fee, compress=True, claimed=None, bind_prevouts=True):
        pts = tuple(r[1] for r in rows)
        coins = {r[1]: (r[2], r[3]) for r in rows}
        seen = coins if claimed is None else claimed
        total = sum(seen[p][0] for p in pts)
        tx = S.Tx(pts, (0xfffffffd,) * len(pts), ((70_000, EXT[0]), (total - 70_000 - fee, EXT[1])))
        recs = S.wallet_records(self.root, [r[0] for r in rows], compress)
        if bind_prevouts:
            msg = S.message(tx, seen, recs)
        else:
            msg = S.tagged('spend', tx.stripped() + b''.join(S.field(r if r is not None else b'') for r in recs))
        return tx, coins, recs, msg

    def witness(self, msg, recs):
        return S.make_witness(self.pk, self.det.sign(self.sk, msg), recs)


class Signer:
    '''Writes (txid, digest, fee shown, outpoints) to its log before releasing a signature.'''

    def __init__(self, wallet, log):
        self.wallet, self.log = wallet, log

    def release(self, tx, seen, recs, msg):
        entry = {'txid': txid(tx), 'digest': msg.hex(), 'fee_shown': fee_of(tx, seen),
                 'outpoints': sorted(p.hex() for p in tx.points)}
        if entry not in self.log:
            self.log.append(entry)
        return self.wallet.witness(msg, recs)


EXPECTED = {
    'A1.original_sweep_13_inputs': 'accept',
    'A2.seed_only_restore_rebuild': 'accept',
    'A3.index_1500_in_1024_window': 'not found',
    'A4.index_1500_in_4096_window': 'found',
    'A5.other_seed_scan_sees_our_deposits': '0 of 13',
    'A6.other_seed_key_signs_our_sweep': 'deposit',
    'A7.our_key_other_tree_openings': 'deposit',
    'A8.restore_in_chain_order': 'accept, different txid',
    'A9.restore_without_compression': 'accept, same txid, different wtxid',
    'B1.rerelease_after_crash': 'identical witness, 1 log entry',
    'B2.fee_bump_fresh_approval': 'accept',
    'B3.fee_bump_old_approval': 'signature',
    'B4.bump_conflicts_with_original': 'same outpoints, max fee 2000 sat',
    'C1.host_understates_input_50000': 'signature',
    'C2.host_overstates_input_50000': 'signature',
    'C3.unbound_signer_frozen_validator': 'signature',
    'C4.unbound_signer_unbound_validator': 'accept, realized fee 51000 sat',
}


def main():
    t0 = time.time()
    r5_sha = hashlib.sha256(R5_PATH.read_bytes()).hexdigest()
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        ver = oqs.Signature('ML-DSA-44')

    def verify(m, s, p):
        try:
            return bool(ver.verify(m, s, p))
        except Exception:
            return False

    det = RT.Det()

    def both(rid, tx, coins, w):
        try:
            S.validate(tx, coins, w, det)
            a = 'accept'
        except S.Invalid as exc:
            a = str(exc)
        b = R5.b_validate(R5.ser(rid, tx, coins, w), verify)
        if a != b:
            fail('%s: fixture validator %r, blind validator %r' % (rid, a, b))
        return a

    out, weights, timing = {}, {}, {}
    det.install()
    try:
        orig = Wallet(det, SEED)
        other = Wallet(det, OTHER)
        labels = IN_WINDOW + [OUT_OF_WINDOW]
        store = []
        for k, ix in enumerate(labels):
            store.append((ix, S.tagged('v04-restore-utxo', u32(k)) + u32(k), 100_000 + 7 * k, orig.spk(ix)))
        foreign = [other.spk(ix) for ix in (8, 9, 600)] + list(EXT)
        chain = [(p, a, s) for _, p, a, s in store]
        for k, s in enumerate(foreign, len(labels)):
            chain.append((S.tagged('v04-restore-utxo', u32(k)) + u32(k), 100_000 + 7 * k, s))
        chain.sort(key=lambda r: r[0])
        orig_rows = sorted((r for r in store if r[0] < WINDOW), key=lambda r: (r[0], r[1]))

        tx0, c0, rec0, m0 = orig.sweep(orig_rows, FEE)
        w0 = orig.witness(m0, rec0)
        out['A1.original_sweep_13_inputs'] = both('A1', tx0, c0, w0)
        weights['canonical_compressed_WU'] = S.wire_cost(tx0, w0)[1]
        openings = sum(r is not None for r in rec0)

        t = time.perf_counter_ns()
        rest = Wallet(det, SEED)
        found = rest.scan(chain, WINDOW)
        tx1, c1, rec1, m1 = rest.sweep(found, FEE)
        w1 = rest.witness(m1, rec1)
        timing['restore_keygen_scan1024_sign_ns'] = time.perf_counter_ns() - t
        if rest.pk != orig.pk or found != orig_rows:
            fail('restored wallet found %r' % [r[0] for r in found])
        if tx1.stripped() != tx0.stripped() or w1 != w0 or wtxid(tx1, w1) != wtxid(tx0, w0):
            fail('seed-only restore did not rebuild identical bytes')
        out['A2.seed_only_restore_rebuild'] = both('A2', tx1, c1, w1)

        out['A3.index_1500_in_1024_window'] = 'found' if OUT_OF_WINDOW in [r[0] for r in found] else 'not found'
        full = rest.scan(chain, FULL)
        out['A4.index_1500_in_4096_window'] = 'found' if OUT_OF_WINDOW in [r[0] for r in full] else 'not found'
        for name, win in (('scan_1024_median_ns', WINDOW), ('scan_4096_median_ns', FULL)):
            runs = []
            for _ in range(5):
                t = time.perf_counter_ns()
                rest.scan(chain, win)
                runs.append(time.perf_counter_ns() - t)
            timing[name] = int(statistics.median(runs))

        theirs = other.scan(chain, WINDOW)
        ours = {r[3] for r in orig_rows}
        if len(theirs) != 3:
            fail('other seed found %d deposits, expected its own 3' % len(theirs))
        out['A5.other_seed_scan_sees_our_deposits'] = '%d of %d' % (sum(r[3] in ours for r in theirs), len(orig_rows))
        out['A6.other_seed_key_signs_our_sweep'] = both('A6', tx0, c0, other.witness(m0, rec0))
        rec_b = S.wallet_records(other.root, [r[0] for r in orig_rows], True)
        out['A7.our_key_other_tree_openings'] = both('A7', tx0, c0, orig.witness(S.message(tx0, c0, rec_b), rec_b))

        rows8 = sorted(found, key=lambda r: r[1])
        tx8, c8, rec8, m8 = rest.sweep(rows8, FEE)
        w8 = rest.witness(m8, rec8)
        v8 = both('A8', tx8, c8, w8)
        out['A8.restore_in_chain_order'] = v8 + (', different txid' if txid(tx8) != txid(tx0) else ', same txid')
        weights['chain_order_WU'] = S.wire_cost(tx8, w8)[1]
        tx9, c9, rec9, m9 = rest.sweep(found, FEE, compress=False)
        w9 = rest.witness(m9, rec9)
        v9 = both('A9', tx9, c9, w9)
        same_txid = txid(tx9) == txid(tx0)
        diff_wtxid = wtxid(tx9, w9) != wtxid(tx0, w0)
        out['A9.restore_without_compression'] = (v9 + (', same txid' if same_txid else ', different txid')
                                                 + (', different wtxid' if diff_wtxid else ', same wtxid'))
        weights['uncompressed_WU'] = S.wire_cost(tx9, w9)[1]

        log = []
        wb1 = Signer(orig, log).release(tx0, c0, rec0, m0)
        durable = json.loads(json.dumps(log))
        wb2 = Signer(Wallet(det, SEED), durable).release(tx0, c0, rec0, m0)
        out['B1.rerelease_after_crash'] = (('identical witness' if wb1 == wb2 == w0 else 'different witness')
                                           + ', %d log entry' % len(durable))
        txb, cb, recb, mb = rest.sweep(found, BUMP)
        wbb = Signer(rest, durable).release(txb, cb, recb, mb)
        out['B2.fee_bump_fresh_approval'] = both('B2', txb, cb, wbb)
        out['B3.fee_bump_old_approval'] = both('B3', txb, cb, w0)
        if len(durable) != 2:
            fail('log holds %d entries after the bump' % len(durable))
        same_pts = durable[0]['outpoints'] == durable[1]['outpoints']
        paid = max(e['fee_shown'] for e in durable) if same_pts else sum(e['fee_shown'] for e in durable)
        out['B4.bump_conflicts_with_original'] = ('same outpoints' if same_pts else 'disjoint outpoints') + ', max fee %d sat' % paid

        last = orig_rows[-1][1]
        cases = {}
        for rid, key, delta in (('C1', 'C1.host_understates_input_50000', -HIDDEN),
                                ('C2', 'C2.host_overstates_input_50000', HIDDEN)):
            claimed = dict(c0)
            claimed[last] = (c0[last][0] + delta, c0[last][1])
            txc, cc, recc, mc = orig.sweep(orig_rows, FEE, claimed=claimed)
            logc = []
            wc = Signer(orig, logc).release(txc, claimed, recc, mc)
            cases[rid] = {'fee_shown_sat': logc[0]['fee_shown'], 'fee_on_chain_sat': fee_of(txc, cc)}
            out[key] = both(rid, txc, cc, wc)
        if cases['C1'] != {'fee_shown_sat': FEE, 'fee_on_chain_sat': FEE + HIDDEN}:
            fail('C1 fee accounting %r' % cases['C1'])
        under = dict(c0)
        under[last] = (c0[last][0] - HIDDEN, c0[last][1])
        txm, cm, recm, mm = orig.sweep(orig_rows, FEE, claimed=under, bind_prevouts=False)
        wm = orig.witness(mm, recm)
        out['C3.unbound_signer_frozen_validator'] = both('C3', txm, cm, wm)
        vm = R5.b_validate(R5.ser('C4', txm, cm, wm), verify, frozenset(['prevouts']))
        out['C4.unbound_signer_unbound_validator'] = '%s, realized fee %d sat' % (vm, fee_of(txm, cm))
    finally:
        det.restore()

    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        stock = oqs.Signature('ML-DSA-44', secret_key=orig.sk)
        s1, s2 = stock.sign(m0), stock.sign(m0)
    h1, h2 = S.make_witness(orig.pk, s1, rec0), S.make_witness(orig.pk, s2, rec0)
    hv = [both('H1', tx0, c0, h1), both('H2', tx0, c0, h2)]
    hedged = {'verdicts': hv, 'signatures_differ': s1 != s2, 'txid_unchanged': True,
              'wtxids_differ': wtxid(tx0, h1) != wtxid(tx0, h2),
              'first_matches_deterministic': s1 == w0[0][1]}
    if hv != ['accept', 'accept'] or hedged['signatures_differ'] != hedged['wtxids_differ']:
        fail('hedged re-release %r' % hedged)

    bad = {k: (out.get(k), v) for k, v in EXPECTED.items() if out.get(k) != v}
    if bad or set(out) != set(EXPECTED):
        fail('outcomes differ: %r' % bad)
    digest = hashlib.sha256(json.dumps(out, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'sitoshi/sit-bip-0102-v04-restore-release-gate/1',
        'rule_change': False, 'frozen_revision': 'R5', 'r5_source_sha256': r5_sha,
        'outcomes': out, 'outcomes_sha256': digest, 'vectors': len(out),
        'sweep': {'inputs': len(orig_rows), 'openings': openings, 'fee_sat': FEE, 'bump_fee_sat': BUMP,
                  'txid': txid(tx0), 'wtxid': wtxid(tx0, w0)},
        'weights_WU': weights, 'timing_ns': timing, 'fee_cases': cases,
        'hedged_rerelease': hedged,
        'wallet_rules': [
            'restore: scan indexes 0..1,023 of the receive tree, order inputs by (index, outpoint), compress aligned runs; the rebuild is byte-identical',
            'release: log (txid, digest, fee shown, outpoints) before releasing; sign deterministically (rnd = 0^32) or store the released signature so a re-release keeps the wtxid',
            'fee approval: display the fee computed from the prevout amounts inside the signed digest, never a host-supplied total'],
        'residuals': [
            'deposits at index >= 1,024 need an extended scan (the 4,096 scan found index 1,500); same window as SIT-BIP-0103 S22',
            'canonical order and compression are wallet conventions, not consensus: other orders stay valid but change txid or wtxid',
            'no bitcoind and no hardware signer in this run'],
        'handoff': ['Red-Team: try to make a seed-only restore sign different bytes, or display a fee other than the on-chain fee, without a C-row rejection',
                    'Benchmarker: replay A2/B2/C1 against bitcoind once a 0102 carrier exists on regtest'],
        'scope': 'R5 fixture wire and validators; seeded ML-DSA-44 via native liboqs; stock liboqs-python for blind verify and hedged signing; synthetic outpoints. No bitcoind, no device.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0102 v0.4 restore/release gate: %d outcomes (%s); seed-only restore rebuilt txid %s with identical wtxid; '
          '%d inputs, %d openings, %d WU (uncompressed %d WU, chain order %d WU); scan 1024/4096 median %d/%d ns; '
          'hedged re-release signatures differ=%s; C4 unbound validator realizes %d sat'
          % (len(out), digest[:16], txid(tx0)[:16], len(orig_rows), openings, weights['canonical_compressed_WU'],
             weights['uncompressed_WU'], weights['chain_order_WU'], timing['scan_1024_median_ns'],
             timing['scan_4096_median_ns'], hedged['signatures_differ'], FEE + HIDDEN))


if __name__ == '__main__':
    main()
