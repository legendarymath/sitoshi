"""SIT-BIP-0413 R8.9: stateless escape leaf + one-digest OTS journal (closes Red-Team FS-1).

Normative rule text (wallet/output policy; 0 consensus bytes changed):

R8.9a  Output shape. Every SIT-BIP-0413 epoch output commits (BIP-360 P2MR, or a P2TR
       script tree with a NUMS internal key) to exactly two leaves:
         L_ots = PUSH32(ots_root) OP_CHECKOTS        (one-time fixed-sum/OTS check, SIGHASH_OTS)
         L_slh = PUSH32(slh_pk)   OP_CHECKSLH        (SLH-DSA-SHA2-128s, stateless, many-time)
       slh_pk is derived from the wallet seed at a fixed hardened path per epoch
       (FIPS 205 keygen_internal on HMAC-derived SK.seed/SK.prf/PK.seed), so a seed
       restore regenerates it without any state.
R8.9b  One-digest journal. Before releasing any L_ots signature for epoch e, the signer
       durably records (e, digest). A request for the same digest returns the identical
       stored signature. A request for any different digest (RBF fee bump, changed
       outputs) MUST be served through L_slh. A second L_ots signature is never produced.
R8.9c  Restore quarantine. A restored signer marks every epoch funded before the restore
       height UNKNOWN; UNKNOWN epochs are spendable only through L_slh. Epochs first
       funded after the restore, beyond the R8.5/R8.7 scan horizon, start FRESH.
R8.9d  Fee bumping of an L_ots spend uses CPFP on the R8.2 change anchor or an L_slh
       replacement. Both keep the one-time key at one published signature.

Opcode bytes 0xbb/0xbc and leaf version 0xc0 are research fixture placeholders.
"""
import hashlib
import importlib.util
import json
import math
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
RT_PATH = ROOT / 'implementation' / 'redteam' / 'fixed_sum_ots_two_signature_forgery_audit.py'
START = time.time()
H = hashlib.sha256


def log(message):
    print('[r8.9 %6.2fs] %s' % (time.time() - START, message), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


log('import')
RT = load(RT_PATH, 'rt_fs1_for_r89')
FS = RT.FS
N, LINK = FS.N, FS.LINK
BITS = 0
CAP, TOTAL = FS.profile(BITS)
PARAMS = (CAP, TOTAL)
OP_OTS, OP_SLH = 0xbb, 0xbc
LEAF_VER = 0xc0


def tagged(tag, data):
    t = H(tag.encode()).digest()
    return H(t + t + data).digest()


def compact(n):
    return 1 if n < 253 else 3 if n <= 0xffff else 5


def witness_bytes(items):
    return compact(len(items)) + sum(compact(len(x)) + len(x) for x in items)


def leaf_hash(script):
    return tagged('TapLeaf', bytes([LEAF_VER, len(script)]) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def slh_name(oqs):
    enabled = list(oqs.get_enabled_sig_mechanisms())
    for cand in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if cand in enabled:
            return cand
    for m in enabled:
        u = m.upper().replace('-', '_')
        if 'SHA2_128S' in u and 'PREHASH' not in u:
            return m
    raise RuntimeError('no SLH-DSA-SHA2-128s mechanism enabled')


class OtsKey:
    def __init__(self, e):
        self.seed = H(b'SIT0413/R8.9/seed' + bytes([e])).digest()[:12]
        secret = H(b'SIT0413/R8.9/secret' + bytes([e])).digest()
        self.starts = b''.join(H(b'SFS1' + secret + bytes([i])).digest()[:LINK] for i in range(N))
        ends = FS.reference_walk(BITS, self.seed, self.starts, [0] * N, [CAP] * N)
        self.root = FS.commitment(BITS, self.seed, ends)

    def sign(self, digest):
        counter = bytes(4)
        rank = FS.eligible_rank(FS.digest_prefix(BITS, self.root, digest, self.seed), counter, BITS)
        remaining = FS.unrank(rank, N, TOTAL, CAP)
        wire = self.seed + counter + FS.reference_walk(BITS, self.seed, self.starts, [0] * N, [CAP - r for r in remaining])
        return wire, remaining


class Slh:
    def __init__(self, oqs, name):
        self.signer = oqs.Signature(name)
        self.pk = self.signer.generate_keypair()

    def sign(self, digest):
        return self.signer.sign(digest)


class Epoch:
    def __init__(self, e, slh):
        self.e, self.ots, self.slh = e, OtsKey(e), slh
        if len(slh.pk) != 32:
            raise RuntimeError('unexpected SLH pk length %d' % len(slh.pk))
        self.s_ots = b'\x20' + self.ots.root + bytes([OP_OTS])
        self.s_slh = b'\x20' + slh.pk + bytes([OP_SLH])
        self.h_ots, self.h_slh = leaf_hash(self.s_ots), leaf_hash(self.s_slh)
        self.program = branch(self.h_ots, self.h_slh)

    def control(self, which):
        return bytes([LEAF_VER]) + (self.h_slh if which == 'ots' else self.h_ots)


def verify_spend(program, witness, digest, oqs, name):
    if len(witness) != 3:
        return False
    sig, script, control = witness
    if len(control) < 1 or (len(control) - 1) % 32 or len(control) > 1 + 32 * 8:
        return False
    if control[0] & 0xfe != LEAF_VER or len(script) != 34 or script[0] != 0x20:
        return False
    h = leaf_hash(script)
    for i in range(1, len(control), 32):
        h = branch(h, control[i:i + 32])
    if h != program:
        return False
    key, op = script[1:33], script[33]
    if op == OP_OTS:
        return FS.verify(FS.reference_walk, BITS, PARAMS, key, digest, sig)
    if op == OP_SLH:
        try:
            with oqs.Signature(name) as v:
                return bool(v.verify(digest, sig, key))
        except Exception:
            return False
    return False


class Signer:
    def __init__(self, mode, epochs):
        self.mode, self.epochs = mode, epochs
        self.journal, self.unknown = {}, set()

    def restored(self, funded_before_restore):
        s = Signer(self.mode, self.epochs)
        if self.mode == 'r89':
            s.unknown = set(funded_before_restore)
        return s

    def _ots(self, ep, wire):
        return [wire, ep.s_ots, ep.control('ots')]

    def _slh(self, ep, digest, why):
        return 'slh', [ep.slh.sign(digest), ep.s_slh, ep.control('slh')], None, why

    def spend(self, e, digest):
        ep = self.epochs[e]
        if self.mode == 'r89':
            if e in self.unknown:
                return self._slh(ep, digest, 'unknown_after_restore')
            if e in self.journal:
                d, wire, rem = self.journal[e]
                if d == digest:
                    return 'ots', self._ots(ep, wire), rem, 'journal_replay'
                return self._slh(ep, digest, 'second_digest')
            wire, rem = ep.ots.sign(digest)
            self.journal[e] = (digest, wire, rem)  # durable write precedes release
            return 'ots', self._ots(ep, wire), rem, 'fresh'
        wire, rem = ep.ots.sign(digest)
        self.journal[e] = (digest, wire, rem)
        return 'ots', self._ots(ep, wire), rem, 'baseline_sign'


def tx(tag):
    return H(b'SIT0413/R8.9/tx/' + tag).digest()


def run_scenarios(mode, epochs):
    pub = []
    box = [Signer(mode, epochs)]

    def emit(e, tag, label):
        path, wit, rem, why = box[0].spend(e, tx(tag))
        pub.append({'e': e, 'path': path, 'digest': tx(tag), 'witness': wit, 'rem': rem, 'why': why, 'label': label})

    emit(0, b'pay0', 'pay')
    emit(0, b'pay0', 'rebroadcast')
    emit(1, b'pay1', 'pay')
    emit(1, b'pay1-bump', 'rbf_bump')
    emit(2, b'pay2', 'pay_unconfirmed')
    box[0] = box[0].restored({0, 1, 2})
    emit(2, b'pay2-resend', 'stale_restore_resend')
    emit(3, b'pay3', 'post_restore_fresh_epoch')
    return pub


def forge_work(rems):
    bounds = [max(col) for col in zip(*rems)]
    tables = RT.bounded_tables(bounds, TOTAL)
    reach = RT.dominated_below(bounds, TOTAL, CAP, 1 << 256, tables)
    return 256 - math.log2(reach)


def analyse(pub):
    per = {}
    for p in pub:
        if p['path'] == 'ots':
            per.setdefault(p['e'], {})[p['digest']] = p['rem']
    out = {}
    for e, by_digest in sorted(per.items()):
        rems = list(by_digest.values())
        out[str(e)] = {'distinct_ots_digests': len(rems), 'log2_forgery_work': round(forge_work(rems), 3)}
    return out


def mc(mode, trials, seed):
    rng = random.Random(seed)
    E = 6
    reuse = ots = slh = restores = 0
    for _ in range(trials):
        funded, spent, bcast = set(), set(), set()
        journal, unknown = {}, set()
        pub = {e: set() for e in range(E)}
        for _ in range(14):
            r = rng.random()
            e = rng.randrange(E)
            if r < 0.30:
                funded.add(e)
            elif r < 0.75 or r >= 0.90:
                if e not in funded or e in spent:
                    continue
                dig = rng.getrandbits(64)
                crash = r >= 0.90
                if mode == 'r89':
                    if e in unknown or (e in journal and journal[e] != dig):
                        slh += 1
                        bcast.add(e)
                        continue
                    journal[e] = dig
                    if crash and rng.random() < 0.5:
                        continue
                    pub[e].add(dig)
                    ots += 1
                    bcast.add(e)
                else:
                    if not crash:
                        journal[e] = dig
                    pub[e].add(dig)
                    ots += 1
                    bcast.add(e)
            elif r < 0.83:
                journal = {}
                restores += 1
                if mode == 'r89':
                    unknown |= funded - spent
            else:
                if e in bcast:
                    spent.add(e)
        if any(len(v) >= 2 for v in pub.values()):
            reuse += 1
    return {'trials': trials, 'histories_with_reused_key': reuse, 'ots_spends': ots, 'escape_spends': slh, 'restores': restores}


def bmc(mode, T=8):
    s = z3.Solver()
    s.set('timeout', 30000)
    F = [z3.Bool('F%d' % i) for i in range(T + 1)]
    U = [z3.Bool('U%d' % i) for i in range(T + 1)]
    R = [z3.Int('R%d' % i) for i in range(T + 1)]
    P = [z3.Int('P%d' % i) for i in range(T + 1)]
    W = [z3.Bool('W%d' % i) for i in range(T + 1)]
    s.add(z3.Not(F[0]), z3.Not(U[0]), R[0] == -1, P[0] == -1, z3.Not(W[0]))
    use_unk = mode in ('r89', 'no_wal_order')
    use_rec = mode != 'baseline'
    wal = mode in ('r89', 'journal_only')
    for i in range(T):
        a, d, p = z3.Int('a%d' % i), z3.Int('d%d' % i), z3.Bool('p%d' % i)
        s.add(a >= 0, a <= 3, d >= 0, d <= 3)
        sign, restore, crash, fund = a == 0, a == 1, a == 2, a == 3
        ok = [F[i]]
        if use_unk:
            ok.append(z3.Not(U[i]))
        if use_rec:
            ok.append(z3.Or(R[i] == -1, R[i] == d))
        ots_ok = z3.And(ok)
        pub = z3.And(ots_ok, z3.Or(sign, z3.And(crash, p)))
        record = z3.And(ots_ok, z3.Or(sign, crash)) if wal else z3.And(ots_ok, sign)
        s.add(R[i + 1] == z3.If(restore, -1, z3.If(record, d, R[i])))
        if use_unk:
            s.add(U[i + 1] == z3.If(restore, z3.Or(U[i], F[i]), U[i]))
        else:
            s.add(z3.Not(U[i + 1]))
        s.add(F[i + 1] == z3.Or(F[i], fund))
        s.add(P[i + 1] == z3.If(z3.And(pub, P[i] == -1), d, P[i]))
        s.add(W[i + 1] == z3.Or(W[i], z3.And(pub, P[i] != -1, P[i] != d)))
    s.add(W[T])
    return str(s.check())


def median_ns(fn, reps=5):
    times = []
    for _ in range(reps):
        t0 = time.perf_counter_ns()
        if not fn():
            raise RuntimeError('timed verify failed')
        times.append(time.perf_counter_ns() - t0)
    return statistics.median(times)


def main():
    import oqs
    name = slh_name(oqs)
    checks = {}
    log('keys (%s, fixed-sum cap=%d sum=%d)' % (name, CAP, TOTAL))
    epochs = [Epoch(e, Slh(oqs, name)) for e in range(4)]

    log('scenarios')
    results = {}
    for mode in ('baseline', 'r89'):
        pub = run_scenarios(mode, epochs)
        ok = all(verify_spend(epochs[p['e']].program, p['witness'], p['digest'], oqs, name) for p in pub)
        results[mode] = {'pub': pub, 'verify_all': ok, 'keys': analyse(pub)}
        checks['%s_all_witnesses_verify' % mode] = ok
    r89, base = results['r89'], results['baseline']
    rp = {p['label']: p for p in r89['pub'] if p['label'] != 'rebroadcast'}
    reb = [p for p in r89['pub'] if p['e'] == 0]
    checks['r89_rebroadcast_identical_bytes'] = reb[0]['path'] == reb[1]['path'] == 'ots' and reb[0]['witness'][0] == reb[1]['witness'][0] and reb[1]['why'] == 'journal_replay'
    checks['r89_rbf_uses_escape'] = rp['rbf_bump']['path'] == 'slh' and rp['rbf_bump']['why'] == 'second_digest'
    checks['r89_restore_uses_escape'] = rp['stale_restore_resend']['path'] == 'slh' and rp['stale_restore_resend']['why'] == 'unknown_after_restore'
    checks['r89_post_restore_fresh_epoch_uses_ots'] = rp['post_restore_fresh_epoch']['path'] == 'ots'
    checks['r89_max_ots_digests_per_key_1'] = max(v['distinct_ots_digests'] for v in r89['keys'].values()) == 1
    checks['r89_forgery_work_256_all_keys'] = all(v['log2_forgery_work'] == 256.0 for v in r89['keys'].values())
    reused = [k for k, v in base['keys'].items() if v['distinct_ots_digests'] >= 2]
    checks['baseline_reuses_keys_1_and_2'] = sorted(reused) == ['1', '2']
    checks['baseline_reused_forgery_below_2^64'] = all(base['keys'][k]['log2_forgery_work'] < 64 for k in reused)

    log('mutations')
    ots_p = rp['pay']
    slh_p = rp['rbf_bump']
    e0, e1 = epochs[ots_p['e']], epochs[slh_p['e']]
    muts = []
    def flip(b, i):
        x = bytearray(b); x[i] ^= 1; return bytes(x)
    w = ots_p['witness']
    muts.append(('ots_control_sibling', e0.program, [w[0], w[1], flip(w[2], 5)], ots_p['digest']))
    muts.append(('ots_sig_byte', e0.program, [flip(w[0], 100), w[1], w[2]], ots_p['digest']))
    muts.append(('ots_wrong_digest', e0.program, w, tx(b'other')))
    muts.append(('ots_other_epoch_program', epochs[3].program, w, ots_p['digest']))
    muts.append(('ots_extra_path_node', e0.program, [w[0], w[1], w[2] + bytes(32)], ots_p['digest']))
    v = slh_p['witness']
    muts.append(('slh_wrong_digest', e1.program, v, tx(b'other')))
    muts.append(('slh_sig_byte', e1.program, [flip(v[0], 7), v[1], v[2]], slh_p['digest']))
    muts.append(('slh_sig_under_ots_leaf', e1.program, [v[0], e1.s_ots, e1.control('ots')], slh_p['digest']))
    muts.append(('ots_sig_under_slh_leaf', e0.program, [w[0], e0.s_slh, e0.control('slh')], ots_p['digest']))
    rejected = {m[0]: not verify_spend(m[1], m[2], m[3], oqs, name) for m in muts}
    checks['mutations_rejected_all'] = all(rejected.values())

    log('weights and timing')
    ots_sig, slh_sig = w[0], v[0]
    script = e0.s_ots
    weights = {
        'ots_sig_B': len(ots_sig), 'slh_sig_B': len(slh_sig), 'leaf_script_B': len(script),
        'p2mr_one_leaf_ots_spend_WU': witness_bytes([ots_sig, script, bytes(1)]),
        'p2mr_two_leaf_ots_spend_WU': witness_bytes([ots_sig, script, bytes(33)]),
        'p2tr_one_leaf_ots_spend_WU': witness_bytes([ots_sig, script, bytes(33)]),
        'p2tr_two_leaf_ots_spend_WU': witness_bytes([ots_sig, script, bytes(65)]),
        'p2mr_escape_spend_WU': witness_bytes([slh_sig, e0.s_slh, bytes(33)]),
        'p2tr_escape_spend_WU': witness_bytes([slh_sig, e0.s_slh, bytes(65)]),
    }
    weights['two_leaf_overhead_WU'] = weights['p2mr_two_leaf_ots_spend_WU'] - weights['p2mr_one_leaf_ots_spend_WU']
    checks['two_leaf_overhead_32_wu'] = weights['two_leaf_overhead_WU'] == 32 and weights['p2tr_two_leaf_ots_spend_WU'] - weights['p2tr_one_leaf_ots_spend_WU'] == 32
    checks['ots_sig_660_slh_sig_7856'] = len(ots_sig) == 660 and len(slh_sig) == 7856
    timing = {
        'ots_leaf_spend_python_verify_median_us': round(median_ns(lambda: verify_spend(e0.program, w, ots_p['digest'], oqs, name)) / 1e3, 1),
        'slh_leaf_spend_verify_median_us': round(median_ns(lambda: verify_spend(e1.program, v, slh_p['digest'], oqs, name)) / 1e3, 1),
    }

    log('monte carlo')
    mc_r89 = mc('r89', 20000, 0x0413)
    mc_base = mc('baseline', 20000, 0x0413)
    checks['mc_r89_zero_reuse'] = mc_r89['histories_with_reused_key'] == 0
    checks['mc_baseline_reuse_positive'] = mc_base['histories_with_reused_key'] > 0

    log('z3')
    z3_out = {m: bmc(m) for m in ('r89', 'baseline', 'journal_only', 'no_wal_order')}
    z3_expected = {'r89': 'unsat', 'baseline': 'sat', 'journal_only': 'sat', 'no_wal_order': 'sat'}
    checks['z3_matches_expected'] = z3_out == z3_expected

    def strip(res):
        return [{'e': p['e'], 'label': p['label'], 'path': p['path'], 'why': p['why'], 'sig_B': len(p['witness'][0])} for p in res['pub']]
    status = 'PASS' if all(checks.values()) else 'FAIL'
    report = {
        'spec': 'SIT-BIP-0413 R8.9: two-leaf output (OTS + SLH-DSA-128s escape), one-digest durable journal, restore quarantine; closes Red-Team FS-1',
        'status': status, 'slh_mechanism': name, 'fixed_sum_profile': {'bits': BITS, 'chain_cap': CAP, 'layer_sum': TOTAL},
        'scenarios': {'baseline': {'spends': strip(base), 'keys': base['keys']}, 'r89': {'spends': strip(r89), 'keys': r89['keys']}},
        'mutations_rejected': rejected, 'weights': weights, 'timing': timing,
        'monte_carlo': {'r89': mc_r89, 'baseline': mc_base},
        'z3_bmc_8_steps': z3_out, 'z3_expected': z3_expected,
        'checks': checks, 'consensus_bytes_changed': 0,
        'scope': 'Fixed-sum OTS from Turn 1409 (bits=0, pure-Python walk) and liboqs SLH-DSA-SHA2-128s; P2MR-style hash-only commitment (no EC tweak); opcode/leaf bytes are research placeholders. SLH keys use liboqs random keygen in this fixture; seed derivation is normative text. Forgery work uses Red-Team FS-1 exact counting. Dual live signers remain governed by R8.5.',
        'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    log('done')
    if status != 'PASS':
        print('FAIL: ' + ', '.join(k for k, ok in checks.items() if not ok))
        sys.exit(1)
    print('PASS: R8.9 keeps every OTS key at <= 1 published signature (forgery 2^256) across rebroadcast, RBF and stale restore; baseline reuses keys %s with forgery work %s bits; +%d WU per OTS spend; escape spend %d WU; MC reuse r89=%d baseline=%d; Z3 %s.' % (
        reused, [base['keys'][k]['log2_forgery_work'] for k in reused], weights['two_leaf_overhead_WU'], weights['p2mr_escape_spend_WU'],
        mc_r89['histories_with_reused_key'], mc_base['histories_with_reused_key'], z3_out))


if __name__ == '__main__':
    main()
