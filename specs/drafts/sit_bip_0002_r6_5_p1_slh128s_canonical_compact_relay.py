#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-P1: canonical compact relay for same-key SLH-DSA-SHA2-128s payments.

RT-PSN (T2250) showed that a peer can flip one bit in a shared top-tree entry
of a compact same-key SLH-DSA-128s packet and make >=32 of 64 honest payments
decode to invalid signatures. A receiver that caches failures by txid or by the
announced wtxid then censors those honest payments. This draft turns PSN1-PSN3
into wire and receiver rules and tests a receiver written from the rule text:

  P1.1 Wire: n (1..64); for each level h=0..9 (h<9: 16-byte top auth node at
       height h, h=9: 560-byte top WOTS+ signature) a 1-byte count and the
       distinct entries in first-reference order; then per payment its
       7,152-byte prefix and 10 one-byte refs. A packet is decodable only if
       encode(decode(packet)) == packet; otherwise it is a peer fault: disconnect,
       0 verifies.
  P1.2 (PSN1) Identity and the reject cache use wtxid over the decoded canonical
       FIPS 205 bytes only; never txid, never the announced wtxid.
  P1.3 (PSN3) announced != decoded: the payment is neither verified nor cached; it
       is refetched in canonical form from another peer; the sender is
       disconnected after the packet.
  P1.4 decoded == announced but the signature is invalid: the sender committed to
       those bytes; reject-cache the decoded wtxid and disconnect.
  P1.5 (PSN2) No group/fused Merkle-root verdict sits on the relay path: each
       payment is verified individually with stock FIPS 205 until a fused verifier
       has its own timing + per-payment fallback receipt.
  P1.6 Relay-only: 0 consensus bytes; weight/txid/wtxid over canonical bytes;
       frozen v1.2 SLH-DSA charge 28,105 WU unchanged.
'''
import hashlib, json, os, random, statistics, sys, time, warnings
from collections import Counter
from multiprocessing import Pool
warnings.filterwarnings('ignore')
import oqs
from z3 import (DeclareSort, Function, IntSort, Const, Consts, ForAll, Implies,
                And, Solver, unsat, sat, get_version_string)

N = 64
MAX_N = 64
SIG_B = 7856
NB = 16
HP = 9
LEVELS = HP + 1
WOTS_B = 35 * NB
LAYER_B = WOTS_B + HP * NB
TOP_OFF = SIG_B - LAYER_B
AUTH_OFF = SIG_B - HP * NB
REPS = 7
FUZZ = 3000
DECODE_BUDGET = 0.2
AMP_BUDGET = 1.2
T0 = time.time()
failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
    return cond


def pick_alg():
    en = list(oqs.get_enabled_sig_mechanisms())
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    for m in en:
        u = m.upper().replace('-', '_')
        if 'PURE' in u and u.endswith('SHA2_128S'):
            return m
    print('FAIL: no SLH-DSA-SHA2-128s mechanism enabled')
    sys.exit(1)


_G = {}


def _init(alg, sk):
    _G['s'] = oqs.Signature(alg, sk)


def _sign(msg):
    return bytes(_G['s'].sign(msg))


def sha(*parts):
    d = hashlib.sha256()
    for p in parts:
        d.update(p)
    return d.digest()


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpus[-1]})
        return cpus[-1]
    except Exception:
        return None


def fsize(h):
    return NB if h < HP else WOTS_B


def field(s, h):
    if h < HP:
        return s[AUTH_OFF + NB * h: AUTH_OFF + NB * (h + 1)]
    return s[TOP_OFF:AUTH_OFF]


def replace_field(s, h, v):
    if h < HP:
        return s[:AUTH_OFF + NB * h] + v + s[AUTH_OFF + NB * (h + 1):]
    return s[:TOP_OFF] + v + s[AUTH_OFF:]


class PeerFault(Exception):
    pass


def build_lists(sigs):
    lists = [[] for _ in range(LEVELS)]
    idx = [{} for _ in range(LEVELS)]
    refs = []
    for s in sigs:
        r = []
        for h in range(LEVELS):
            v = field(s, h)
            if v not in idx[h]:
                idx[h][v] = len(lists[h])
                lists[h].append(v)
            r.append(idx[h][v])
        refs.append(r)
    return lists, refs


def encode(sigs):
    n = len(sigs)
    if not 1 <= n <= MAX_N or any(len(s) != SIG_B for s in sigs):
        raise ValueError('bad payment set')
    lists, refs = build_lists(sigs)
    out = bytearray([n])
    for h in range(LEVELS):
        out.append(len(lists[h]))
        out += b''.join(lists[h])
    for s, r in zip(sigs, refs):
        out += s[:TOP_OFF]
        out += bytes(r)
    return bytes(out)


def decode(pkt):
    L = len(pkt)
    pos = [0]

    def take(k):
        p = pos[0]
        if p + k > L:
            raise PeerFault('truncated')
        pos[0] = p + k
        return pkt[p:p + k]

    n = take(1)[0]
    if not 1 <= n <= MAX_N:
        raise PeerFault('payment_count')
    lists = []
    for h in range(LEVELS):
        c = take(1)[0]
        if not 1 <= c <= n:
            raise PeerFault('list_size')
        sz = fsize(h)
        blob = take(c * sz)
        lists.append([blob[k * sz:(k + 1) * sz] for k in range(c)])
    sigs = []
    for _ in range(n):
        pre = take(TOP_OFF)
        r = take(LEVELS)
        for h in range(LEVELS):
            if r[h] >= len(lists[h]):
                raise PeerFault('ref_range')
        sigs.append(pre + lists[HP][r[HP]] + b''.join(lists[h][r[h]] for h in range(HP)))
    if pos[0] != L:
        raise PeerFault('trailing')
    if encode(sigs) != pkt:
        raise PeerFault('noncanonical')
    return sigs


class Receiver:
    '''mode: P1 (rule text), txid (P0 control), announced (P0 control).'''

    def __init__(self, verify_fn, mode):
        self.verify = verify_fn
        self.mode = mode
        self.reject = set()
        self.accepted = set()
        self.verifies = 0

    def on_packet(self, pkt, txids, msgs, announced):
        out = {'verifies': 0, 'mismatch': [], 'failed': [], 'disconnect': False, 'reason': None}
        try:
            sigs = decode(pkt)
            if len(sigs) != len(announced):
                raise PeerFault('announce_count')
        except PeerFault as e:
            out.update(disconnect=True, reason='peer_fault:' + str(e))
            return out
        for i, s in enumerate(sigs):
            dw = sha(txids[i], s)
            if self.mode == 'P1':
                if dw != announced[i]:
                    out['mismatch'].append(i)
                    continue
                key = dw
            elif self.mode == 'txid':
                key = txids[i]
            else:
                key = announced[i]
            if key in self.reject or dw in self.accepted:
                continue
            out['verifies'] += 1
            self.verifies += 1
            if self.verify(msgs[i], s):
                self.accepted.add(dw)
            else:
                self.reject.add(key)
                out['failed'].append(i)
        if out['mismatch']:
            out.update(disconnect=True, reason='announced_decoded_mismatch')
        elif out['failed'] and self.mode == 'P1':
            out.update(disconnect=True, reason='invalid_committed_payment')
        return out

    def on_canonical(self, txid, msg, sig):
        dw = sha(txid, sig)
        key = txid if self.mode == 'txid' else dw
        if key in self.reject:
            return 'censored'
        if dw in self.accepted:
            return 'already'
        self.verifies += 1
        if self.verify(msg, sig):
            self.accepted.add(dw)
            return 'accepted'
        self.reject.add(key)
        return 'rejected'


def z3_cache_lemma():
    Tx = DeclareSort('Tx')
    Wit = DeclareSort('Wit')
    H = Function('H', Tx, Wit, IntSort())
    t1, t2 = Consts('t1 t2', Tx)
    w1, w2 = Consts('w1 w2', Wit)
    inj = ForAll([t1, w1, t2, w2], Implies(H(t1, w1) == H(t2, w2), And(t1 == t2, w1 == w2)))
    t = Const('t', Tx)
    wh, wd = Consts('wh wd', Wit)
    s = Solver()
    s.add(inj, wh != wd, H(t, wh) == H(t, wd))
    r1 = s.check()
    s2 = Solver()
    s2.add(wh != wd, H(t, wh) == H(t, wd))
    r2 = s2.check()
    return r1, r2


def main():
    alg = pick_alg()
    kg = oqs.Signature(alg)
    pk = bytes(kg.generate_keypair())
    sk = bytes(kg.export_secret_key())
    check(len(pk) == 32, 'public key length %d' % len(pk))
    msgs = [sha(b'SIT0002-P1/payment/', i.to_bytes(2, 'big')) for i in range(N)]
    workers = max(1, min(16, os.cpu_count() or 1))
    t = time.time()
    with Pool(workers, initializer=_init, initargs=(alg, sk)) as p:
        sigs = p.map(_sign, msgs)
    sign_s = time.time() - t
    V = oqs.Signature(alg)

    def ver(m, s):
        return bool(V.verify(m, s, pk))

    check(all(len(s) == SIG_B for s in sigs), 'signature length is not 7856')
    check(all(ver(m, s) for m, s in zip(msgs, sigs)), 'honest liboqs control failed')
    txids = [sha(b'tx', m) for m in msgs]
    wtx = [sha(txids[i], sigs[i]) for i in range(N)]

    pkt = encode(sigs)
    check(decode(pkt) == sigs, 'honest packet did not decode byte-identically')
    lists, refs = build_lists(sigs)
    counts = [len(x) for x in lists]
    raw_B = N * SIG_B
    compact_B = len(pkt)
    rt_psn_compact_B = N * TOP_OFF + sum(counts[h] * fsize(h) for h in range(LEVELS)) + N * LEVELS * 2
    check(compact_B < raw_B, 'compact packet not smaller than raw')

    # honest packet through the P1 receiver
    rx = Receiver(ver, 'P1')
    r = rx.on_packet(pkt, txids, msgs, wtx)
    check(r['verifies'] == N and not r['failed'] and not r['disconnect'], 'honest packet not accepted cleanly')
    check(len(rx.accepted) == N, 'honest packet accepted %d' % len(rx.accepted))

    # poisoning at every level
    def poisoned(h):
        vals = [field(s, h) for s in sigs]
        c = Counter(vals)
        target = max(c, key=lambda v: (c[v], -vals.index(v)))
        fan = [i for i, v in enumerate(vals) if v == target]
        nv = bytearray(target)
        nv[0] ^= 1
        nv = bytes(nv)
        ps = [replace_field(s, h, nv) if field(s, h) == target else s for s in sigs]
        return encode(ps), ps, fan

    scen = {}
    worst_wasted, worst_verifies, worst_refetch = 0, 0, 0
    fan_by_level = {}
    for h in range(LEVELS):
        name = 'W' if h == HP else 'h%d' % h
        ppkt, psigs, fan = poisoned(h)
        fan_by_level[name] = len(fan)
        check(decode(ppkt) == psigs, '%s poisoned packet not canonical' % name)
        for announce in ('honest', 'decoded'):
            ann = wtx if announce == 'honest' else [sha(txids[i], psigs[i]) for i in range(N)]
            for mode in ('P1', 'txid', 'announced'):
                if mode == 'txid' and announce == 'honest':
                    pass
                rx = Receiver(ver, mode)
                r = rx.on_packet(ppkt, txids, msgs, ann)
                censored = 0
                for i in range(N):
                    if wtx[i] not in rx.accepted:
                        if rx.on_canonical(txids[i], msgs[i], sigs[i]) == 'censored':
                            censored += 1
                final = len(rx.accepted & set(wtx))
                key = '%s/%s/%s' % (name, announce, mode)
                scen[key] = {'fan': len(fan), 'packet_verifies': r['verifies'], 'mismatch': len(r['mismatch']),
                             'failed': len(r['failed']), 'disconnect': r['disconnect'], 'reason': r['reason'],
                             'censored_honest': censored, 'final_honest_accepted': final}
                if mode == 'P1':
                    check(censored == 0, '%s: P1 censored %d honest' % (key, censored))
                    check(final == N, '%s: P1 final accepted %d' % (key, final))
                    check(r['disconnect'], '%s: P1 did not disconnect' % key)
                    check(r['verifies'] <= N, '%s: verifies > N' % key)
                    if announce == 'honest':
                        check(r['mismatch'] == fan, '%s: mismatch set != fan-out set' % key)
                        check(not r['failed'], '%s: verified a mismatched payment' % key)
                    else:
                        check(r['failed'] == fan, '%s: liboqs failure set != fan-out set' % key)
                        check(not r['mismatch'], '%s: spurious mismatch' % key)
                    worst_wasted = max(worst_wasted, len(r['failed']))
                    worst_verifies = max(worst_verifies, r['verifies'])
                    worst_refetch = max(worst_refetch, len(r['mismatch']) * SIG_B)
                elif mode == 'txid' and announce == 'decoded':
                    check(censored == len(fan), '%s: txid control censored %d != fan %d' % (key, censored, len(fan)))
                elif mode == 'announced' and announce == 'honest':
                    check(censored == len(fan), '%s: announced control censored %d != fan %d' % (key, censored, len(fan)))
    f_top = fan_by_level['h%d' % (HP - 1)]
    check(f_top >= N // 2, 'pigeonhole: top-node fan-out %d < %d' % (f_top, N // 2))

    # an attacker may corrupt every payment: wasted verifies <= N per connection
    amp_worst = (N / compact_B) / (N / raw_B)
    check(amp_worst <= AMP_BUDGET, 'worst CPU amplification per attacker byte %.4f > %.1f' % (amp_worst, AMP_BUDGET))

    # structural fuzz of the canonical decoder
    rng = random.Random(0x51700)
    list_off, off = [], 1
    for h in range(LEVELS):
        list_off.append(off + 1)
        off += 1 + counts[h] * fsize(h)
    pay_base = off
    stride = TOP_OFF + LEVELS
    check(pay_base + N * stride == compact_B, 'layout offsets wrong')
    reasons = Counter()
    accepted_mut, accepted_without_mismatch, identical = 0, 0, 0
    for _ in range(FUZZ):
        m = bytearray(pkt)
        kind = rng.randrange(6)
        if kind == 0:
            o = rng.randrange(pay_base)
            m[o] ^= 1 << rng.randrange(8)
        elif kind == 1:
            i, h = rng.randrange(N), rng.randrange(LEVELS)
            o = pay_base + i * stride + TOP_OFF + h
            m[o] = rng.randrange(256) if rng.random() < 0.5 else (m[o] + 1) % 256
        elif kind == 2:
            i = rng.randrange(N)
            o = pay_base + i * stride + rng.randrange(TOP_OFF)
            m[o] ^= 1 << rng.randrange(8)
        elif kind == 3:
            del m[rng.randrange(1, len(m)):]
        elif kind == 4:
            m += bytes(rng.randrange(256) for _ in range(rng.randrange(1, 33)))
        else:
            h = rng.randrange(LEVELS)
            if counts[h] >= 2:
                a, b = rng.sample(range(counts[h]), 2)
                sz = fsize(h)
                oa, ob = list_off[h] + a * sz, list_off[h] + b * sz
                ea, eb = bytes(m[oa:oa + sz]), bytes(m[ob:ob + sz])
                m[oa:oa + sz] = eb
                m[ob:ob + sz] = ea
            else:
                m[0] ^= 0x80
        mb = bytes(m)
        if mb == pkt:
            identical += 1
            continue
        try:
            d = decode(mb)
        except PeerFault as e:
            reasons[str(e)] += 1
            continue
        except Exception as e:
            failures.append('decoder raised %r' % (e,))
            continue
        accepted_mut += 1
        check(encode(d) == mb, 'accepted mutant does not re-encode')
        mism = sum(1 for i in range(len(d)) if i >= N or sha(txids[i], d[i]) != wtx[i])
        if mism == 0:
            accepted_without_mismatch += 1
    check(accepted_without_mismatch == 0, '%d accepted mutants decoded with no mismatch' % accepted_without_mismatch)

    # timing: decode + wtxid vs liboqs verify on one pinned core
    cpu = pin()
    dec_t, ver_t = [], []
    for rep in range(REPS):
        def run_dec():
            t = time.perf_counter_ns()
            d = decode(pkt)
            for i in range(N):
                sha(txids[i], d[i])
            dec_t.append((time.perf_counter_ns() - t) / N)

        def run_ver():
            t = time.perf_counter_ns()
            for i in range(N):
                V.verify(msgs[i], sigs[i], pk)
            ver_t.append((time.perf_counter_ns() - t) / N)
        if rep % 2 == 0:
            run_dec(); run_ver()
        else:
            run_ver(); run_dec()
    md, mv = statistics.median(dec_t), statistics.median(ver_t)
    ratio = md / mv
    check(ratio <= DECODE_BUDGET, 'decode/verify %.4f > %.2f' % (ratio, DECODE_BUDGET))

    r1, r2 = z3_cache_lemma()
    check(r1 == unsat, 'z3: decoded-wtxid cache can censor honest bytes (%s)' % r1)
    check(r2 == sat, 'z3 control without collision resistance not sat (%s)' % r2)

    p1 = {k: v for k, v in scen.items() if k.endswith('/P1')}
    out = {
        'draft': 'SIT-BIP-0002 R6.5-P1',
        'alg': alg,
        'payments': N,
        'sign_s_parallel': round(sign_s, 2),
        'rules': [
            'P1.1 canonical packet: decode only if encode(decode(packet)) == packet; else peer fault, disconnect, 0 verifies',
            'P1.2 (PSN1) reject cache and identity keyed on wtxid of decoded canonical FIPS 205 bytes only',
            'P1.3 (PSN3) announced != decoded: not verified, not cached, refetched canonically elsewhere; sender disconnected',
            'P1.4 decoded == announced but invalid: cache decoded wtxid, disconnect sender',
            'P1.5 (PSN2) no fused/group verdict on the relay path until a fused verifier has its own timing + fallback receipt',
            'P1.6 relay-only: 0 consensus bytes; SLH-DSA charge 28,105 WU unchanged'
        ],
        'bytes': {'raw_B': raw_B, 'p1_compact_B': compact_B, 'rt_psn_2B_ref_model_B': rt_psn_compact_B,
                  'saving_vs_raw_B': raw_B - compact_B, 'distinct_per_level': counts},
        'fan_by_level': fan_by_level,
        'top_node_fanout': f_top,
        'p1_scenarios': p1,
        'controls': {k: v['censored_honest'] for k, v in scen.items()
                     if k.endswith('decoded/txid') or k.endswith('honest/announced')},
        'per_connection_bound': {'max_packet_verifies': worst_verifies, 'max_wasted_verifies_observed': worst_wasted,
                                 'max_wasted_verifies_any_attack': N, 'max_refetch_B': worst_refetch,
                                 'cpu_amp_per_attacker_byte_worst': round(amp_worst, 4)},
        'fuzz': {'mutations': FUZZ, 'identical_skipped': identical, 'peer_faults': dict(reasons),
                 'accepted_mutants': accepted_mut, 'accepted_without_mismatch': accepted_without_mismatch},
        'timing': {'pinned_cpu': cpu, 'decode_plus_wtxid_ns_per_payment': round(md, 1),
                   'liboqs_verify_ns': round(mv, 1), 'ratio': round(ratio, 5), 'budget': DECODE_BUDGET},
        'z3': {'version': get_version_string(), 'decoded_cache_censors_honest': str(r1),
               'control_without_collision_resistance': str(r2)},
        'failures': failures,
        'verdict': 'SIT0002_P1_CANONICAL_COMPACT_SLH_RELAY_PSN_CLOSED' if not failures else 'SIT0002_P1_GATE_FAILED',
        'scope': 'liboqs SLH-DSA-SHA2-128s, 64 payments under one key, Python canonical codec and receiver state machine written from P1 rule text; txid/wtxid are sha256 proxies. Fused verifier excluded from relay (P1.5). Relay layer only: 0 consensus bytes, frozen v1.2 table unchanged. No Core P2P test.',
        'runtime_s': round(time.time() - T0, 2)
    }
    print(json.dumps(out, indent=1))
    if failures:
        print('FAIL: SIT-BIP-0002 R6.5-P1 | ' + '; '.join(failures[:8]))
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R6.5-P1 | %s | packet %d B vs raw %d B | top fan-out %d/%d | P1 censored 0 in %d scenarios | controls censor fan-out | fuzz %d accepted mutants, all disconnect | decode %.0f ns = %.4fx verify %.0f ns | amp %.3f | z3 unsat/sat' % (
        out['verdict'], compact_B, raw_B, f_top, N, len(p1), accepted_mut, md, ratio, mv, amp_worst))


if __name__ == '__main__':
    main()
