#!/usr/bin/env python3
'''SIT-BIP-0002 Annex P: relay-only elision of committed PQ public keys (0 consensus bytes).

Motivation. SIT-BIP-0002 section 6 lets a key appear once per transaction. A key reused across
separately signed transactions is still disclosed in each one. Turn 1558 showed that a
response-local dictionary removes much of that relay cost. Annex P makes the rule normative and
extends it to keys the peer already holds, using the SHA256(pk) commitment that the committed-key
tapleaf already carries. Nothing here changes block or transaction validity.

Rules.
 P1 Scope. Relay encoding only (pqblocktxn / pqtx after sendpqkeys v1 from both peers). The rebuilt
    transaction bytes are the consensus object; txid, wtxid and the merkle root are computed after
    rebuild. Different encodings of one transaction are harmless because they rebuild to the same bytes.
 P2 Elision. For an input whose witness stack ends <leaf><control> with leaf = 0x20 || C || op
    (op 0xc2 ML-DSA-44, 0xc3 Falcon-padded-512, as modeled here), the sender may replace the key
    item at stack index len-3 with an empty item and list the input index in a per-transaction
    strictly increasing elision list. The sender omits a key only if the same message already carried
    it in full, or the key appeared in a transaction already exchanged with that peer.
 P3 Resolution. The receiver looks up C in the keys carried in full earlier in the message, then in
    its key cache. It accepts a key only if its length matches op and SHA256(pk) == C. On a miss it
    sends getpqkeys with the first position of each missing C. The sender answers pqkeys with the
    keys in request order; each length follows from op.
 P4 Caps. The receiver aborts once cumulative rebuilt weight (missing keys counted at full length)
    exceeds 4,000,000 WU, and never accepts more transactions than it requested. The key cache is
    bounded (default 16 MiB LRU), and an entry is inserted only after the binding check.
 P5 Failure. Any decode or binding failure falls back to stock getblocktxn, and the peer is scored
    for misbehavior.

This script measures stock, DEFLATE and Annex P bytes on real liboqs keys and signatures. It checks
byte-exact rebuilds, an exact byte formula, rejection of poisoned keys, the weight cap against an
empty-signature attack, a mutation fuzz and Z3 lemmas.
'''
import hashlib, json, os, random, statistics, sys, time, zlib, warnings
warnings.filterwarnings('ignore')
import oqs
import z3

T0 = time.perf_counter()
N_TX = 768
POOLS = (768, 128, 8)
ALGS = {'ML-DSA-44': 0xc2, 'Falcon-padded-512': 0xc3}
OP_LEN = {0xc2: 1312, 0xc3: 897}
WEIGHT_CAP = 4_000_000
P2P_HEADER = 24
EVICT_FRAC = 0.02
FUZZ_TRIALS = 3000
ADV_TXS = 5000
SEED = 20261206


def log(m):
    print(f'[annex-p {time.perf_counter() - T0:7.2f}s] {m}', file=sys.stderr, flush=True)


def sha(b):
    return hashlib.sha256(b).digest()


class DecodeError(Exception):
    pass


class WeightCap(DecodeError):
    def __init__(self, cum, t):
        super().__init__(f'weight cap at tx {t}')
        self.cum = cum
        self.t = t


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return bytes([0xfe]) + n.to_bytes(4, 'little')
    return bytes([0xff]) + n.to_bytes(8, 'little')


def read_cs(b, o):
    if o >= len(b):
        raise DecodeError('eof')
    x = b[o]
    if x < 0xfd:
        return x, o + 1
    w = {0xfd: 2, 0xfe: 4, 0xff: 8}[x]
    if o + 1 + w > len(b):
        raise DecodeError('eof')
    v = int.from_bytes(b[o + 1:o + 1 + w], 'little')
    if (w == 2 and v < 0xfd) or (w == 4 and v <= 0xffff) or (w == 8 and v <= 0xffffffff):
        raise DecodeError('non-canonical compact size')
    return v, o + 1 + w


def read_bytes(b, o, n):
    if n > len(b) - o:
        raise DecodeError('eof')
    return bytes(b[o:o + n]), o + n


def ser_tx(tx, witness=True):
    out = [tx['ver']]
    if witness:
        out.append(bytes([0, 1]))
    out.append(cs(len(tx['vin'])))
    for prev, ss, seq in tx['vin']:
        out += [prev, cs(len(ss)), ss, seq]
    out.append(cs(len(tx['vout'])))
    for val, spk in tx['vout']:
        out += [val, cs(len(spk)), spk]
    if witness:
        for st in tx['wit']:
            out.append(cs(len(st)))
            for it in st:
                out += [cs(len(it)), it]
    out.append(tx['lock'])
    return b''.join(out)


def weight(tx):
    return 3 * len(ser_tx(tx, False)) + len(ser_tx(tx, True))


def parse_tx(b, o):
    ver, o = read_bytes(b, o, 4)
    mk, o = read_bytes(b, o, 2)
    if mk != bytes([0, 1]):
        raise DecodeError('segwit marker')
    nin, o = read_cs(b, o)
    if nin == 0 or nin > 10000:
        raise DecodeError('input count')
    vin = []
    for _ in range(nin):
        prev, o = read_bytes(b, o, 36)
        n, o = read_cs(b, o)
        ss, o = read_bytes(b, o, n)
        seq, o = read_bytes(b, o, 4)
        vin.append((prev, ss, seq))
    nout, o = read_cs(b, o)
    if nout > 10000:
        raise DecodeError('output count')
    vout = []
    for _ in range(nout):
        val, o = read_bytes(b, o, 8)
        n, o = read_cs(b, o)
        spk, o = read_bytes(b, o, n)
        vout.append((val, spk))
    wit = []
    for _ in range(nin):
        k, o = read_cs(b, o)
        if k > 1000:
            raise DecodeError('stack size')
        st = []
        for _ in range(k):
            n, o = read_cs(b, o)
            it, o = read_bytes(b, o, n)
            st.append(it)
        wit.append(st)
    lock, o = read_bytes(b, o, 4)
    return {'ver': ver, 'vin': vin, 'vout': vout, 'wit': wit, 'lock': lock}, o


def pk_slot(st):
    return len(st) - 3


def leaf_commit(st):
    if len(st) < 3:
        raise DecodeError('stack too short')
    leaf = st[-2]
    if len(leaf) != 34 or leaf[0] != 0x20 or leaf[33] not in OP_LEN:
        raise DecodeError('not a committed-key leaf')
    return leaf[1:33], OP_LEN[leaf[33]]


def make_tx(tag, i, op, signer, pk, sign=True):
    commit = sha(pk)
    leaf = bytes([0x20]) + commit + bytes([op])
    control = bytes([0xc0]) + sha(b'internal' + commit)
    prev = sha(f'{tag}:{i}'.encode()) + (0).to_bytes(4, 'little')
    spk = bytes([0x52, 0x20]) + sha(f'dest:{tag}:{i}'.encode())
    tx = {'ver': (2).to_bytes(4, 'little'), 'vin': [(prev, b'', bytes([0xff]) * 4)],
          'vout': [((10000 + i).to_bytes(8, 'little'), spk)], 'wit': [[]], 'lock': bytes(4)}
    msg = sha(b'SIT-BIP-0002-annex-P-model-sighash' + ser_tx(tx, False) + leaf)
    sig = bytes(signer.sign(msg)) if sign else b''
    tx['wit'] = [[sig, pk, leaf, control]]
    return tx, msg


def stock_wire(txs):
    return cs(len(txs)) + b''.join(ser_tx(t) for t in txs)


def encode_pqtxn(txs, peer_known):
    out = [cs(len(txs))]
    sent = set()
    n_el = 0
    for tx in txs:
        stacks = [list(s) for s in tx['wit']]
        idx = []
        for j, st in enumerate(stacks):
            try:
                commit, L = leaf_commit(st)
            except DecodeError:
                continue
            pk = st[pk_slot(st)]
            if len(pk) != L or sha(pk) != commit:
                continue
            if commit in sent or commit in peer_known:
                st[pk_slot(st)] = b''
                idx.append(j)
            else:
                sent.add(commit)
        out.append(cs(len(idx)))
        for j in idx:
            out.append(cs(j))
        t2 = dict(tx)
        t2['wit'] = stacks
        out.append(ser_tx(t2))
        n_el += len(idx)
    return b''.join(out), n_el


def decode_pqtxn(wire, cache, cap=WEIGHT_CAP, max_tx=100000):
    o = 0
    n, o = read_cs(wire, o)
    if n > max_tx:
        raise DecodeError('too many transactions')
    txs, local, misses, inserted = [], {}, {}, []
    cum = 0
    for t in range(n):
        k, o = read_cs(wire, o)
        idx = []
        last = -1
        for _ in range(k):
            j, o = read_cs(wire, o)
            if j <= last:
                raise DecodeError('elision list not strictly increasing')
            idx.append(j)
            last = j
        tx, o = parse_tx(wire, o)
        if idx and idx[-1] >= len(tx['vin']):
            raise DecodeError('elision index out of range')
        elide = set(idx)
        extra = 0
        for j, st in enumerate(tx['wit']):
            if j in elide:
                commit, L = leaf_commit(st)
                slot = pk_slot(st)
                if st[slot] != b'':
                    raise DecodeError('elided slot not empty')
                pk = local.get(commit)
                if pk is None:
                    pk = cache.get(commit)
                if pk is None:
                    misses.setdefault(commit, []).append((t, j))
                    extra += L + len(cs(L)) - 1
                    continue
                if len(pk) != L or sha(pk) != commit:
                    raise DecodeError('key does not match tapleaf commitment')
                st[slot] = pk
                inserted.append((t, j))
            else:
                try:
                    commit, L = leaf_commit(st)
                except DecodeError:
                    continue
                pk = st[pk_slot(st)]
                if len(pk) == L and sha(pk) == commit:
                    local.setdefault(commit, pk)
        w = weight(tx) + extra
        if cum + w > cap:
            raise WeightCap(cum, t)
        cum += w
        txs.append(tx)
    if o != len(wire):
        raise DecodeError('trailing bytes')
    return txs, misses, inserted


def getpqkeys(misses):
    reqs = sorted(v[0] for v in misses.values())
    body = cs(len(reqs)) + b''.join(cs(t) + cs(j) for t, j in reqs)
    return reqs, P2P_HEADER + len(body)


def serve_pqkeys(orig, reqs):
    keys = [orig[t]['wit'][j][pk_slot(orig[t]['wit'][j])] for t, j in reqs]
    body = cs(len(keys)) + b''.join(keys)
    return keys, P2P_HEADER + len(body)


def apply_pqkeys(txs, misses, reqs, keys):
    if len(keys) != len(reqs):
        raise DecodeError('pqkeys count')
    by_commit = {}
    for (t, j), pk in zip(reqs, keys):
        commit, L = leaf_commit(txs[t]['wit'][j])
        if len(pk) != L or sha(pk) != commit:
            raise DecodeError('pqkeys entry does not match tapleaf commitment')
        by_commit[commit] = pk
    for commit, poss in misses.items():
        if commit not in by_commit:
            raise DecodeError('unresolved key')
        for t, j in poss:
            st = txs[t]['wit'][j]
            st[pk_slot(st)] = by_commit[commit]
    return sum(len(p) for p in misses.values())


def full_decode(wire, cache, orig):
    txs, misses, _ = decode_pqtxn(wire, cache)
    rt = 0
    if misses:
        reqs, a = getpqkeys(misses)
        keys, b = serve_pqkeys(orig, reqs)
        apply_pqkeys(txs, misses, reqs, keys)
        rt = a + b
    return txs, rt, len(misses), 1 if misses else 0


def med_ns(fn, reps=3):
    ts = []
    r = None
    for _ in range(reps):
        t = time.perf_counter_ns()
        r = fn()
        ts.append(time.perf_counter_ns() - t)
    return statistics.median(ts), r


def fuzz(base_txs, known, cache, rng):
    wire, _ = encode_pqtxn(base_txs, known)
    rejected = decoded = crashes = unbound = 0
    crash_types = {}
    for _ in range(FUZZ_TRIALS):
        m = bytearray(wire)
        op = rng.randrange(3)
        pos = rng.randrange(len(m))
        if op == 0:
            m[pos] ^= 1 << rng.randrange(8)
        elif op == 1:
            del m[pos:]
        else:
            m.insert(pos, rng.randrange(256))
        try:
            txs, misses, inserted = decode_pqtxn(bytes(m), cache)
        except DecodeError:
            rejected += 1
            continue
        except Exception as e:
            crashes += 1
            crash_types[type(e).__name__] = crash_types.get(type(e).__name__, 0) + 1
            continue
        decoded += 1
        for t, j in inserted:
            st = txs[t]['wit'][j]
            commit, L = leaf_commit(st)
            pk = st[pk_slot(st)]
            if len(pk) != L or sha(pk) != commit:
                unbound += 1
    return {'trials': FUZZ_TRIALS, 'base_wire_B': len(wire), 'rejected': rejected, 'decoded': decoded,
            'crashes': crashes, 'crash_types': crash_types, 'unbound_inserted_keys': unbound}


def z3_lemmas():
    out = {}
    B = z3.DeclareSort('Bytes')
    H = z3.Function('H', B, z3.BitVecSort(256))
    Hinv = z3.Function('Hinv', z3.BitVecSort(256), B)
    pk, pk2 = z3.Consts('pk pk2', B)
    s = z3.Solver()
    s.add(Hinv(H(pk)) == pk, Hinv(H(pk2)) == pk2, H(pk2) == H(pk), pk2 != pk)
    out['bound_key_substitution'] = str(s.check())
    s = z3.Solver()
    s.add(H(pk2) == H(pk), pk2 != pk)
    out['unbound_control_substitution'] = str(s.check())
    cum, w, cap = z3.Ints('cum w cap')
    base = [cap == WEIGHT_CAP, cum >= 0, cum <= cap, w >= 0]
    s = z3.Solver()
    s.add(*base, z3.If(cum + w <= cap, cum + w, cum) > cap)
    out['capped_decoder_over_cap'] = str(s.check())
    s = z3.Solver()
    s.add(*base, cum + w > cap)
    out['uncapped_decoder_over_cap'] = str(s.check())
    G = z3.Function('G', B, z3.BitVecSort(256))
    Ginv = z3.Function('Ginv', z3.BitVecSort(256), B)
    r, orig = z3.Consts('r orig', B)
    s = z3.Solver()
    s.add(Ginv(G(r)) == r, Ginv(G(orig)) == orig, G(r) == G(orig), r != orig)
    out['wrong_rebuild_passes_merkle'] = str(s.check())
    return out


def main():
    try:
        os.sched_setaffinity(0, {0})
        pinned = True
    except Exception:
        pinned = False
    rng = random.Random(SEED)
    checks = []
    results = {}
    poisoning = {}
    fuzz_base = None
    adv_signer = None
    for alg, op in ALGS.items():
        L = OP_LEN[op]
        log(f'{alg}: {N_TX} independent keys')
        signers = []
        for _ in range(N_TX):
            s = oqs.Signature(alg)
            pk = bytes(s.generate_keypair())
            assert len(pk) == L
            signers.append((s, pk))
        if adv_signer is None:
            adv_signer = signers[0]
        verifier = oqs.Signature(alg)
        results[alg] = {}
        for pool in POOLS:
            assign = list(range(N_TX)) if pool == N_TX else [rng.randrange(pool) for _ in range(N_TX)]
            txs, msgs = [], []
            for i, k in enumerate(assign):
                tx, msg = make_tx(f'{alg}:{pool}', i, op, signers[k][0], signers[k][1])
                txs.append(tx)
                msgs.append(msg)
            stock = stock_wire(txs)
            used = sorted(set(assign))
            pool_map = {sha(signers[k][1]): signers[k][1] for k in used}
            n_evict = max(1, round(EVICT_FRAC * len(used)))
            evicted = set(rng.sample(sorted(pool_map), n_evict))
            scen = {'cold': (set(), {}),
                    'warm': (set(pool_map), dict(pool_map)),
                    'warm_evict': (set(pool_map), {c: p for c, p in pool_map.items() if c not in evicted})}
            out = {'stock_B': len(stock), 'stock_deflate_B': len(zlib.compress(stock, 9)),
                   'stock_weight_WU': sum(weight(t) for t in txs), 'distinct_keys': len(used),
                   'evicted_keys': n_evict, 'scenarios': {}}
            log(f'{alg} pool {pool}: stock {len(stock)} B, {len(used)} distinct keys')
            for name, (known, cache) in scen.items():
                enc_ns, enc = med_ns(lambda: encode_pqtxn(txs, known))
                wire, n_el = enc
                dec_ns, dec = med_ns(lambda: full_decode(wire, cache, txs))
                rtxs, rt_b, n_miss, rtt = dec
                exact = len(rtxs) == len(txs) and all(ser_tx(a) == ser_tx(b) for a, b in zip(rtxs, txs))
                good = sum(1 for tx, m in zip(rtxs, msgs) if verifier.verify(m, tx['wit'][0][0], tx['wit'][0][1]))
                expect = len(stock) + N_TX - n_el * (L + len(cs(L)) - 2)
                want_el = {'cold': N_TX - len(used), 'warm': N_TX, 'warm_evict': N_TX}[name]
                want_miss = n_evict if name == 'warm_evict' else 0
                total = len(wire) + rt_b
                tag = f'{alg}/pool{pool}/{name}'
                checks.append((tag + ' exact', exact))
                checks.append((tag + ' verify', good == N_TX))
                checks.append((tag + ' wire formula', len(wire) == expect))
                checks.append((tag + ' elided', n_el == want_el))
                checks.append((tag + ' misses', n_miss == want_miss))
                out['scenarios'][name] = {
                    'wire_B': len(wire), 'wire_deflate_B': len(zlib.compress(wire, 9)),
                    'round_trip_B': rt_b, 'total_B': total, 'extra_rtt': rtt,
                    'elided_keys': n_el, 'unique_misses': n_miss,
                    'saved_vs_stock_B': len(stock) - total,
                    'saved_vs_stock_pct': round(100.0 * (len(stock) - total) / len(stock), 3),
                    'encode_ms': round(enc_ns / 1e6, 3), 'decode_incl_fallback_ms': round(dec_ns / 1e6, 3),
                    'exact_rebuild': exact, 'signatures_verified': good}
            if pool == N_TX:
                checks.append((f'{alg} distinct cold = stock + {N_TX}',
                               out['scenarios']['cold']['wire_B'] == len(stock) + N_TX))
                known, cache = scen['warm_evict']
                wire, _ = encode_pqtxn(txs, known)
                rtxs, misses, _ = decode_pqtxn(wire, cache)
                reqs, _ = getpqkeys(misses)
                keys, _ = serve_pqkeys(txs, reqs)
                other = next(iter(cache.values()))
                accepted = 0
                for r in range(len(reqs)):
                    rtxs2, misses2, _ = decode_pqtxn(wire, cache)
                    bad = list(keys)
                    bad[r] = other
                    try:
                        apply_pqkeys(rtxs2, misses2, reqs, bad)
                        accepted += 1
                    except DecodeError:
                        pass
                c0 = next(iter(cache))
                bad_cache = dict(cache)
                bad_cache[c0] = next(p for c, p in cache.items() if c != c0)
                try:
                    decode_pqtxn(wire, bad_cache)
                    cache_poison_accepted = True
                except DecodeError:
                    cache_poison_accepted = False
                poisoning[alg] = {'pqkeys_substitutions': len(reqs), 'accepted': accepted,
                                  'poisoned_cache_accepted': cache_poison_accepted}
                checks.append((f'{alg} pqkeys poisoning 0 accepted', accepted == 0 and len(reqs) > 0))
                checks.append((f'{alg} poisoned cache rejected', not cache_poison_accepted))
            if alg == 'ML-DSA-44' and pool == 8:
                fuzz_base = (txs[:32], set(pool_map), dict(pool_map))
            results[alg][f'pool_{pool}'] = out

    log('adversarial empty-signature elision flood')
    s0, pk0 = adv_signer
    c0 = sha(pk0)
    adv = [make_tx('adv', i, 0xc2, s0, pk0, sign=False)[0] for i in range(ADV_TXS)]
    adv_wire, _ = encode_pqtxn(adv, {c0})
    per_tx_wire = (len(adv_wire) - len(cs(ADV_TXS))) / ADV_TXS
    per_tx_w = weight(adv[0])
    capped = None
    try:
        decode_pqtxn(adv_wire, {c0: pk0})
    except WeightCap as e:
        capped = {'aborted_at_tx': e.t, 'rebuilt_WU_before_abort': e.cum}
    uncapped_txs, _, _ = decode_pqtxn(adv_wire, {c0: pk0}, cap=10 ** 12)
    uncapped_w = sum(weight(t) for t in uncapped_txs)
    adversarial = {'txs': ADV_TXS, 'wire_B': len(adv_wire), 'per_tx_wire_B': per_tx_wire,
                   'per_tx_weight_WU': per_tx_w,
                   'weight_per_wire_byte': round(per_tx_w / per_tx_wire, 3),
                   'capped': capped, 'uncapped_control_rebuilt_WU': uncapped_w}
    checks.append(('weight cap aborts flood', capped is not None and capped['rebuilt_WU_before_abort'] <= WEIGHT_CAP))
    checks.append(('uncapped control exceeds cap', uncapped_w > WEIGHT_CAP))

    log('mutation fuzz')
    fz = fuzz(fuzz_base[0], fuzz_base[1], fuzz_base[2], rng)
    checks.append(('fuzz 0 crashes', fz['crashes'] == 0))
    checks.append(('fuzz 0 unbound keys', fz['unbound_inserted_keys'] == 0))

    log('z3 lemmas')
    zr = z3_lemmas()
    z_exp = {'bound_key_substitution': 'unsat', 'unbound_control_substitution': 'sat',
             'capped_decoder_over_cap': 'unsat', 'uncapped_decoder_over_cap': 'sat',
             'wrong_rebuild_passes_merkle': 'unsat'}
    checks.append(('z3', zr == z_exp))

    failed = [n for n, ok in checks if not ok]
    report = {
        'spec': 'SIT-BIP-0002 Annex P: relay-only elision of committed PQ keys, resolved by tapleaf SHA256(pk); 0 consensus bytes',
        'n_tx': N_TX, 'pools': list(POOLS), 'evict_frac': EVICT_FRAC, 'pinned_core0': pinned,
        'results': results, 'poisoning': poisoning, 'adversarial': adversarial, 'fuzz': fz,
        'z3': zr, 'z3_expected': z_exp, 'z3_version': z3.get_version_string(),
        'checks_total': len(checks), 'checks_failed': failed,
        'scope': 'single x86 liboqs build; modeled tapleaf 0x20||SHA256(pk)||op and modeled sighash; Python encoder/decoder timings are not a native P2P implementation; cache states are synthetic (cold, warm, 2% evicted); round-trip latency counted, not timed',
        'status': 'PASS' if not failed else 'FAIL',
        'runtime_s': round(time.perf_counter() - T0, 2)}
    print(json.dumps(report, indent=1))
    if failed:
        print('FAIL: ' + '; '.join(failed))
        sys.exit(1)
    m8 = results['ML-DSA-44']['pool_8']
    m128 = results['ML-DSA-44']['pool_128']
    f8 = results['Falcon-padded-512']['pool_8']
    print(f'PASS: Annex P {len(checks)} checks; ML-DSA pool8 warm {m8["scenarios"]["warm"]["total_B"]} B vs stock {m8["stock_B"]} B; '
          f'pool128 cold {m128["scenarios"]["cold"]["total_B"]} B vs {m128["stock_B"]} B; '
          f'Falcon pool8 warm {f8["scenarios"]["warm"]["total_B"]} vs {f8["stock_B"]}; '
          f'flood capped at tx {capped["aborted_at_tx"]} ({adversarial["weight_per_wire_byte"]} WU/wire B); fuzz crashes 0')


if __name__ == '__main__':
    main()
