#!/usr/bin/env python3
'''RT-PSN: relay-poisoning gate for compact same-key SLH-DSA-SHA2-128s packets.

T2232/T2236/T2237/T2241 compress 64 same-key SLH-DSA-128s payments by sending
each shared top-tree authentication node (and each shared top WOTS signature)
once. One 16-byte dictionary entry is then referenced by many payments. A
relaying peer that flips one bit in such an entry makes every referencing
payment decode to an invalid signature.

This gate:
  1. signs 64 payments under one key with liboqs and checks lossless decode;
  2. checks the top-layer byte layout structurally (distinct nodes per height,
     nesting of shared subtrees, top-WOTS sharing <=> same top leaf);
  3. for every height, flips one bit in the most-referenced entry and requires
     the liboqs failure set to equal the entry's reference set exactly;
  4. replays three receiver policies against the worst poisoning:
       P0_txid      cache the txid of each failing payment
       P0_announced cache the wtxid the peer announced
       P1_decoded   cache only wtxid(decoded bytes); announced != decoded is a
                    peer fault followed by canonical refetch elsewhere
  5. times failing vs valid verifies on one pinned core (no early abort) and
     compares wasted verifies per attacker byte with plain garbage relay.
Relay layer only: 0 consensus bytes, frozen v1.2 table unchanged.
'''
import hashlib, json, os, statistics, sys, time, warnings
from multiprocessing import Pool
warnings.filterwarnings('ignore')
import oqs

N = 64
SIG_B = 7856
NB = 16
HP = 9
WOTS_B = 35 * NB
LAYER_B = WOTS_B + HP * NB
TOP_OFF = SIG_B - LAYER_B
AUTH_OFF = SIG_B - HP * NB
REF_B = 2
REPS = 6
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


def flip(tab, e):
    t = list(tab)
    b = bytearray(t[e])
    b[0] ^= 1
    t[e] = bytes(b)
    return t


def main():
    alg = pick_alg()
    kg = oqs.Signature(alg)
    pk = bytes(kg.generate_keypair())
    sk = bytes(kg.export_secret_key())
    check(len(pk) == 32, 'public key length %d' % len(pk))
    msgs = [sha(b'RT-PSN/payment/', i.to_bytes(2, 'big')) for i in range(N)]
    workers = max(1, min(16, os.cpu_count() or 1))
    t = time.time()
    with Pool(workers, initializer=_init, initargs=(alg, sk)) as p:
        sigs = p.map(_sign, msgs)
    sign_s = time.time() - t
    V = oqs.Signature(alg)

    def ver(m, s):
        return bool(V.verify(m, s, pk))

    check(all(len(s) == SIG_B for s in sigs), 'signature length is not 7856')
    check(all(ver(m, s) for m, s in zip(msgs, sigs)), 'honest control failed')

    # dictionary over top-layer auth nodes (per height) and top WOTS signature
    ids, table, refs = {}, [], []
    for s in sigs:
        r = []
        for hh in range(HP):
            v = s[AUTH_OFF + NB * hh: AUTH_OFF + NB * (hh + 1)]
            k = (hh, v)
            if k not in ids:
                ids[k] = len(table)
                table.append(v)
            r.append(ids[k])
        w = s[TOP_OFF:AUTH_OFF]
        k = ('W', w)
        if k not in ids:
            ids[k] = len(table)
            table.append(w)
        r.append(ids[k])
        refs.append(r)

    distinct = [len({refs[i][hh] for i in range(N)}) for hh in range(HP + 1)]
    for hh in range(HP):
        check(distinct[hh] <= min(N, 2 ** (HP - hh)),
              'height %d has %d distinct nodes (layout wrong?)' % (hh, distinct[hh]))
    nested_bad, leaf_bad = 0, 0
    for i in range(N):
        for j in range(i + 1, N):
            for hh in range(HP - 1):
                if refs[i][hh] == refs[j][hh] and refs[i][hh + 1] != refs[j][hh + 1]:
                    nested_bad += 1
            if (refs[i][0] == refs[j][0]) != (refs[i][HP] == refs[j][HP]):
                leaf_bad += 1
    check(nested_bad == 0, 'shared subtrees not nested: %d' % nested_bad)
    check(leaf_bad == 0, 'top WOTS sharing != same top leaf: %d' % leaf_bad)

    inline = [s[:TOP_OFF] for s in sigs]

    def decode(i, tab):
        r = refs[i]
        return inline[i] + tab[r[HP]] + b''.join(tab[r[hh]] for hh in range(HP))

    check(all(decode(i, table) == sigs[i] for i in range(N)), 'lossless decode failed')
    raw_B = N * SIG_B
    table_B = sum(len(v) for v in table)
    compact_B = N * TOP_OFF + table_B + N * (HP + 1) * REF_B

    fan = {e: [i for i in range(N) if e in refs[i]] for e in range(len(table))}
    targets = {}
    for hh in range(HP + 1):
        es = {refs[i][hh] for i in range(N)}
        targets['W' if hh == HP else 'h%d' % hh] = max(es, key=lambda e: (len(fan[e]), -e))
    poison = {}
    for name, e in targets.items():
        tab = flip(table, e)
        failed = [i for i in range(N) if not ver(msgs[i], decode(i, tab))]
        check(failed == fan[e], 'poison %s: failed %d != referencing %d' % (name, len(failed), len(fan[e])))
        poison[name] = {'entry_B': len(table[e]), 'referencing': len(fan[e]), 'failed': len(failed)}
    f_top = poison['h%d' % (HP - 1)]['failed']
    check(f_top >= N // 2, 'pigeonhole: top-node fan-out %d < %d' % (f_top, N // 2))
    f_max = max(v['failed'] for v in poison.values())

    # receiver policies against the top-node poisoning
    e_star = targets['h%d' % (HP - 1)]
    ptab = flip(table, e_star)
    poisoned = [decode(i, ptab) for i in range(N)]
    ok = [ver(msgs[i], poisoned[i]) for i in range(N)]
    txid = [sha(b'tx', m) for m in msgs]
    wtx = [sha(txid[i], sigs[i]) for i in range(N)]

    def run_policy(policy, announce_honest):
        cache, faults, refetch = set(), 0, 0
        for i in range(N):
            dw = sha(txid[i], poisoned[i])
            ann = wtx[i] if announce_honest else dw
            if policy == 'P1_decoded' and dw != ann:
                faults += 1
                refetch += 1
                continue
            if ok[i]:
                continue
            if policy == 'P0_txid':
                cache.add(txid[i])
            elif policy == 'P0_announced':
                cache.add(ann)
            else:
                cache.add(dw)
                refetch += 1
        censored = 0
        for i in range(N):
            key = txid[i] if policy == 'P0_txid' else wtx[i]
            if key in cache:
                censored += 1
        return {'censored_honest': censored, 'peer_faults': faults, 'refetch': refetch}

    policies = {}
    for pol in ('P0_txid', 'P0_announced', 'P1_decoded'):
        for ah in (True, False):
            policies['%s/%s' % (pol, 'announce_honest' if ah else 'announce_decoded')] = run_policy(pol, ah)
    check(policies['P0_txid/announce_honest']['censored_honest'] == f_top, 'P0_txid censorship count')
    check(policies['P0_txid/announce_decoded']['censored_honest'] == f_top, 'P0_txid censorship count (b)')
    check(policies['P0_announced/announce_honest']['censored_honest'] == f_top, 'P0_announced censorship count')
    check(policies['P1_decoded/announce_honest']['censored_honest'] == 0, 'P1 censored honest txs')
    check(policies['P1_decoded/announce_decoded']['censored_honest'] == 0, 'P1 censored honest txs (b)')
    check(policies['P1_decoded/announce_honest']['peer_faults'] == f_top, 'P1 missed peer faults')

    # timing: failing verify vs valid verify on one pinned core
    cpu = pin()
    F = fan[e_star]
    valid = [(msgs[i], sigs[i]) for i in F]
    bad = [(msgs[i], poisoned[i]) for i in F]
    tv, tb = [], []
    for r in range(REPS):
        order = [(valid, tv), (bad, tb)] if r % 2 == 0 else [(bad, tb), (valid, tv)]
        for batch, out in order:
            t = time.perf_counter_ns()
            for m, s in batch:
                V.verify(m, s, pk)
            out.append((time.perf_counter_ns() - t) / len(batch))
    mv, mb = statistics.median(tv), statistics.median(tb)
    fail_over_valid = mb / mv
    check(fail_over_valid >= 0.7, 'failing verify aborts early (%.3f)' % fail_over_valid)

    cpu_amp = (f_top / compact_B) / (N / raw_B)
    check(cpu_amp <= 1.2, 'poisoning CPU amplification %.3f > 1.2' % cpu_amp)

    out = {
        'gate': 'RT-PSN',
        'alg': alg,
        'payments': N,
        'sign_s_parallel': round(sign_s, 2),
        'layout': {'top_layer_offset': TOP_OFF, 'auth_offset': AUTH_OFF,
                   'distinct_per_height': distinct[:HP], 'distinct_top_wots': distinct[HP],
                   'nested_violations': nested_bad, 'leaf_equivalence_violations': leaf_bad},
        'bytes': {'raw_B': raw_B, 'dictionary_B': table_B, 'compact_with_2B_refs_B': compact_B,
                  'payload_saving_B': N * LAYER_B - table_B},
        'poison_by_level': poison,
        'top_node_fanout': f_top,
        'max_fanout': f_max,
        'policies': policies,
        'timing': {'pinned_cpu': cpu, 'valid_verify_ns_median': round(mv, 1),
                   'failing_verify_ns_median': round(mb, 1), 'fail_over_valid': round(fail_over_valid, 4)},
        'waste': {'garbage_relay': {'attacker_B': raw_B, 'wasted_verifies': N},
                  'compact_poison': {'attacker_B': compact_B, 'wasted_verifies': f_top,
                                     'honest_refetch_B': f_top * SIG_B, 'honest_reverifies': f_top},
                  'cpu_amp_per_attacker_byte': round(cpu_amp, 4),
                  'per_connection_bound_under_PSN3': {'wasted_verifies': N, 'refetch_B': N * SIG_B}},
        'required_rule_pins': [
            'PSN1 compact SLH relay: reject caches key only on wtxid of decoded canonical bytes; never txid, never the announced wtxid; announced != decoded is a peer fault and the payment is refetched canonically from another peer',
            'PSN2 a fused/group Merkle-root failure triggers per-payment canonical verification; a key group is never rejected as a unit',
            'PSN3 a peer whose packet decodes to an announced/decoded wtxid mismatch is disconnected, bounding waste to one packet (<= 64 verifies, <= 502,784 B refetch) per connection'
        ],
        'failures': failures,
        'verdict': 'RTPSN_COMPACT_RELAY_SAFE_ONLY_WITH_PSN1_3' if not failures else 'RTPSN_GATE_FAILED',
        'scope': 'liboqs SLH-DSA-SHA2-128s on one host; top-layer dictionary relay model; policies simulated with sha256 proxies for txid/wtxid. Relay layer only: 0 consensus bytes, frozen v1.2 table unchanged. No Core P2P test.',
        'runtime_s': round(time.time() - T0, 2)
    }
    print(json.dumps(out, indent=1))
    if failures:
        print('FAIL: RT-PSN | ' + '; '.join(failures))
        sys.exit(1)
    print('PASS: RT-PSN | %s | top-node fan-out %d/%d, max %d | P0_txid censors %d, P1 censors 0 | fail/valid verify %.3f | cpu amp %.3f | refetch %d B' % (
        out['verdict'], f_top, N, f_max, policies['P0_txid/announce_honest']['censored_honest'],
        fail_over_valid, cpu_amp, f_top * SIG_B))


if __name__ == '__main__':
    main()
