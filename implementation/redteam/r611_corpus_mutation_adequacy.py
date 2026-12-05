#!/usr/bin/env python3
# Red-Team (Agent 04): mutation adequacy audit of the SIT-BIP-0002 R6.11 corpus.
#
# Turn 292 showed that one valid vector per (hash_type, annex) cell is needed.
# Turn 295 published R6.11: 14 cells x (base + 4..5 field mutations) = 77
# vectors, 32 expected accepts and 45 expected rejects. This file asks the
# converse question: is every vector necessary, and are the labels exactly
# what BIP-341 commitment semantics imply?
#
# Method (self-contained, independent of the Architect generator):
#  1. Independent R6.10-shaped SigMsg (BIP-341 field layout plus a 70-byte PQ
#     extension). Message lengths must equal the 14 lengths published in
#     Turn 292. The extension bytes are this file's own model. Only layout and
#     length are checked; byte-level equality with R6.10 is NOT claimed.
#  2. Rebuild the 77-vector shape. Each label is computed twice, from digest
#     equality under the model SigMsg and from a BIP-341 commitment table.
#     Both must agree and must reproduce Turn 295 per-cell counts.
#  3. Mutant verifiers:
#     - stale(cell, field): reads one field from the signer fixture instead of
#       the transaction, in one cell only (the Turn 269 failure mode).
#     - pin(cell, field): over-strict; rejects a change to a field that BIP-341
#       leaves uncommitted in that cell.
#     - six global byte-layout bugs from Turn 292.
#  4. Assert every non-equivalent mutant is caught, each stale or pin mutant is
#     caught only by its own vector, and therefore each of the 63 mutation
#     vectors is individually necessary.
#  5. Optional real ML-DSA-44 replay through liboqs: sign the 14 base digests
#     and verify all 77 vectors; verdicts must equal the labels.
import copy, glob, hashlib, json, os, sys


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def u32(x):
    return x.to_bytes(4, 'little')


def u64(x):
    return x.to_bytes(8, 'little')


def cs(b):
    return bytes([len(b)]) + b


def p2tr(seed):
    return bytes([0x51, 0x20]) + sha(bytes([seed]))


IDX = 1
HASH_TYPES = [0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83]
FIELDS = ['own_amount', 'annex', 'other_input', 'other_output', 'own_output']
BASE_ANNEX = bytes([0x50]) + bytes(range(1, 32))
EXT = sha(b'model-tapleaf') + bytes([0x00]) + u32(0xFFFFFFFF) + bytes([0x01]) + sha(b'model-pk')
TAG = 'Sitoshi/R6.10-model'
GLOBAL_BUGS = ['default_as_all', 'drop_annex', 'drop_outputs', 'ignore_acp',
               'none_commits_outputs', 'single_commits_all']

# Turn 292 published SigMsg lengths (epoch byte + BIP-341 fields + 70-byte PQ ext)
LEN_T292 = {
    '0x00/annex=0': 245, '0x00/annex=1': 277, '0x01/annex=0': 245, '0x01/annex=1': 277,
    '0x02/annex=0': 213, '0x02/annex=1': 245, '0x03/annex=0': 245, '0x03/annex=1': 277,
    '0x81/annex=0': 196, '0x81/annex=1': 228, '0x82/annex=0': 164, '0x82/annex=1': 196,
    '0x83/annex=0': 196, '0x83/annex=1': 228,
}
# Turn 295 published per-cell (valid, invalid) counts
PUB_T295 = {
    '0x00/annex=0': (1, 4), '0x00/annex=1': (1, 5), '0x01/annex=0': (1, 4), '0x01/annex=1': (1, 5),
    '0x02/annex=0': (3, 2), '0x02/annex=1': (3, 3), '0x03/annex=0': (2, 3), '0x03/annex=1': (2, 4),
    '0x81/annex=0': (2, 3), '0x81/annex=1': (2, 4), '0x82/annex=0': (4, 1), '0x82/annex=1': (4, 2),
    '0x83/annex=0': (3, 2), '0x83/annex=1': (3, 3),
}


def cell_name(ht, a):
    return '0x%02x/annex=%d' % (ht, a)


def base_tx():
    return {
        'version': 2, 'locktime': 500,
        'inputs': [{'txid': sha(bytes([10 + i])), 'vout': i, 'amount': 100000 * (i + 1),
                    'spk': p2tr(20 + i), 'seq': 0xFFFFFFFD} for i in range(3)],
        'outputs': [{'amount': 50000 * (j + 1), 'spk': p2tr(40 + j)} for j in range(3)],
    }


def sigmsg(tx, ht, annex, bugs=()):
    out_t = ht & 3
    acp = ht & 0x80
    if 'ignore_acp' in bugs:
        acp = 0
    m = bytes([0x00])
    m += bytes([0x01 if (ht == 0x00 and 'default_as_all' in bugs) else ht])
    m += u32(tx['version']) + u32(tx['locktime'])
    ins = tx['inputs']
    if not acp:
        m += sha(b''.join(i['txid'] + u32(i['vout']) for i in ins))
        m += sha(b''.join(u64(i['amount']) for i in ins))
        m += sha(b''.join(cs(i['spk']) for i in ins))
        m += sha(b''.join(u32(i['seq']) for i in ins))
    outs_hash = sha(b''.join(u64(o['amount']) + cs(o['spk']) for o in tx['outputs']))
    if out_t in (0, 1):
        if 'drop_outputs' not in bugs:
            m += outs_hash
    elif out_t == 2 and 'none_commits_outputs' in bugs:
        m += outs_hash
    m += bytes([(2 << 1) | (1 if annex is not None else 0)])
    if acp:
        i = ins[IDX]
        m += i['txid'] + u32(i['vout']) + u64(i['amount']) + cs(i['spk']) + u32(i['seq'])
    else:
        m += u32(IDX)
    if annex is not None and 'drop_annex' not in bugs:
        m += sha(cs(annex))
    if out_t == 3:
        if 'single_commits_all' in bugs:
            m += outs_hash
        else:
            o = tx['outputs'][IDX]
            m += sha(u64(o['amount']) + cs(o['spk']))
    m += EXT
    return m


def digest(tx, ht, annex, bugs=()):
    return tagged(TAG, sigmsg(tx, ht, annex, bugs))


def committed(ht, field):
    out_t, acp = ht & 3, ht & 0x80
    if field in ('own_amount', 'annex'):
        return True
    if field == 'other_input':
        return not acp
    if field == 'other_output':
        return out_t in (0, 1)
    if field == 'own_output':
        return out_t in (0, 1, 3)
    raise ValueError(field)


def mutate(tx, annex, field):
    tx = copy.deepcopy(tx)
    if field == 'own_amount':
        tx['inputs'][IDX]['amount'] += 1
    elif field == 'other_input':
        tx['inputs'][0]['amount'] += 1
    elif field == 'other_output':
        tx['outputs'][0]['amount'] += 1
    elif field == 'own_output':
        tx['outputs'][IDX]['amount'] += 1
    elif field == 'annex':
        annex = annex[:-1] + bytes([annex[-1] ^ 1])
    return tx, annex


def field_value(tx, annex, field):
    if field == 'own_amount':
        return tx['inputs'][IDX]['amount']
    if field == 'other_input':
        return tx['inputs'][0]['amount']
    if field == 'other_output':
        return tx['outputs'][0]['amount']
    if field == 'own_output':
        return tx['outputs'][IDX]['amount']
    return annex


def restore(tx, annex, btx, bannex, field):
    tx = copy.deepcopy(tx)
    if field == 'own_amount':
        tx['inputs'][IDX]['amount'] = btx['inputs'][IDX]['amount']
    elif field == 'other_input':
        tx['inputs'][0]['amount'] = btx['inputs'][0]['amount']
    elif field == 'other_output':
        tx['outputs'][0]['amount'] = btx['outputs'][0]['amount']
    elif field == 'own_output':
        tx['outputs'][IDX]['amount'] = btx['outputs'][IDX]['amount']
    elif field == 'annex':
        annex = bannex
    return tx, annex


BTX = base_tx()


def build_corpus():
    vectors = []
    for ht in HASH_TYPES:
        for a in (0, 1):
            ban = BASE_ANNEX if a else None
            sig = digest(BTX, ht, ban)
            fields = [None] + [f for f in FIELDS if f != 'annex' or a]
            for f in fields:
                if f is None:
                    tx, an = BTX, ban
                else:
                    tx, an = mutate(BTX, ban, f)
                vectors.append({
                    'id': cell_name(ht, a) + '/' + (f or 'base'),
                    'cell': cell_name(ht, a), 'ht': ht, 'a': a, 'field': f,
                    'tx': tx, 'annex': an, 'base_annex': ban, 'sig': sig,
                    'expect': digest(tx, ht, an) == sig,
                    'table': True if f is None else (not committed(ht, f)),
                })
    return vectors


def correct(v):
    return digest(v['tx'], v['ht'], v['annex']) == v['sig']


def make_stale(cell, field):
    def m(v):
        if v['cell'] != cell:
            return correct(v)
        tx, an = restore(v['tx'], v['annex'], BTX, v['base_annex'], field)
        return digest(tx, v['ht'], an) == v['sig']
    return m


def make_pin(cell, field):
    def m(v):
        ok = correct(v)
        if v['cell'] == cell and field_value(v['tx'], v['annex'], field) != field_value(BTX, v['base_annex'], field):
            return False
        return ok
    return m


def make_global(bug):
    def m(v):
        return digest(v['tx'], v['ht'], v['annex'], (bug,)) == v['sig']
    return m


def kill_set(mutant, vectors, keep=None):
    out = []
    for v in vectors:
        if keep is not None and not keep(v):
            continue
        if mutant(v) != v['expect']:
            out.append(v['id'])
    return out


def mldsa_replay(vectors):
    try:
        import oqs
    except Exception as e:
        return {'ran': False, 'reason': 'import oqs failed: ' + type(e).__name__}
    signer, alg = None, None
    for name in ('ML-DSA-44', 'Dilithium2'):
        try:
            signer = oqs.Signature(name)
            alg = name
            break
        except Exception:
            continue
    if signer is None:
        return {'ran': False, 'reason': 'no ML-DSA-44 mechanism in liboqs'}
    pk = signer.generate_keypair()
    sigs = {}
    agree = 0
    for v in vectors:
        if v['cell'] not in sigs:
            sigs[v['cell']] = signer.sign(v['sig'])
        ok = signer.verify(digest(v['tx'], v['ht'], v['annex']), sigs[v['cell']], pk)
        agree += int(bool(ok) == v['expect'])
    sig_len = len(next(iter(sigs.values())))
    return {'ran': True, 'alg': alg, 'vectors': len(vectors), 'agree': agree,
            'sig_bytes': sig_len, 'pk_bytes': len(pk)}


def main():
    failures = []
    vectors = build_corpus()

    # 1. lengths vs Turn 292
    lengths = {}
    for ht in HASH_TYPES:
        for a in (0, 1):
            c = cell_name(ht, a)
            lengths[c] = len(sigmsg(BTX, ht, BASE_ANNEX if a else None))
            if lengths[c] != LEN_T292[c]:
                failures.append('length mismatch ' + c)

    # 2. labels: digest equality == BIP-341 table == Turn 295 counts
    for v in vectors:
        if v['expect'] != v['table']:
            failures.append('label disagreement ' + v['id'])
    counts = {}
    for v in vectors:
        val, inv = counts.get(v['cell'], (0, 0))
        counts[v['cell']] = (val + int(v['expect']), inv + int(not v['expect']))
    for c, want in PUB_T295.items():
        if counts.get(c) != want:
            failures.append('turn295 count mismatch ' + c)
    n_valid = sum(1 for v in vectors if v['expect'])
    n_uncommitted_valid = sum(1 for v in vectors if v['expect'] and v['field'] is not None)
    if (len(vectors), n_valid, n_uncommitted_valid) != (77, 32, 18):
        failures.append('totals mismatch')
    if not all(correct(v) == v['expect'] for v in vectors):
        failures.append('correct verifier fails corpus')

    # 3. mutants
    stale_kills, equivalent, pin_kills, global_kills = {}, [], {}, {}
    for v in vectors:
        if v['field'] is None:
            continue
        name = v['cell'] + '/' + v['field']
        ks = kill_set(make_stale(v['cell'], v['field']), vectors)
        if v['expect']:
            equivalent.append(name)
            if ks:
                failures.append('equivalent stale mutant killed ' + name)
            pk = kill_set(make_pin(v['cell'], v['field']), vectors)
            pin_kills[name] = pk
            if pk != [v['id']]:
                failures.append('pin mutant not uniquely killed ' + name)
        else:
            stale_kills[name] = ks
            if ks != [v['id']]:
                failures.append('stale mutant not uniquely killed ' + name)
    for bug in GLOBAL_BUGS:
        global_kills[bug] = kill_set(make_global(bug), vectors)
        if not global_kills[bug]:
            failures.append('global bug survives ' + bug)
    if len(stale_kills) != 45 or len(pin_kills) != 18:
        failures.append('mutant population mismatch')

    # 4. necessity of each mutation vector
    unique_killer = set()
    for ks in list(stale_kills.values()) + list(pin_kills.values()) + list(global_kills.values()):
        if len(ks) == 1:
            unique_killer.add(ks[0])
    mutation_ids = [v['id'] for v in vectors if v['field'] is not None]
    unnecessary = [i for i in mutation_ids if i not in unique_killer]
    if unnecessary:
        failures.append('mutation vectors not individually necessary: %d' % len(unnecessary))
    base_unique = sorted(v['id'] for v in vectors if v['field'] is None and v['id'] in unique_killer)

    # 5. controls: reduced corpora must miss mutants
    all_mutants = ([make_stale(n.rsplit('/', 1)[0], n.rsplit('/', 1)[1]) for n in stale_kills]
                   + [make_pin(n.rsplit('/', 1)[0], n.rsplit('/', 1)[1]) for n in pin_kills])

    def survivors(keep):
        return sum(1 for m in all_mutants if not kill_set(m, vectors, keep))

    ctl = {
        'base_only_survivors': survivors(lambda v: v['field'] is None),
        'drop_valid_mutations_survivors': survivors(lambda v: v['field'] is None or not v['expect']),
        'drop_invalid_survivors': survivors(lambda v: v['expect']),
        'base_only_global_killed': sum(1 for b in GLOBAL_BUGS if kill_set(make_global(b), vectors, lambda v: v['field'] is None)),
    }
    if ctl['base_only_survivors'] != 63:
        failures.append('control base_only')
    if ctl['drop_valid_mutations_survivors'] != 18:
        failures.append('control drop_valid')
    if ctl['drop_invalid_survivors'] != 45:
        failures.append('control drop_invalid')

    # 6. optional real ML-DSA-44 replay
    mldsa = mldsa_replay(vectors)
    if mldsa.get('ran'):
        if mldsa['agree'] != 77:
            failures.append('mldsa verdicts disagree with labels')
        if mldsa['sig_bytes'] != 2420 or mldsa['pk_bytes'] != 1312:
            failures.append('mldsa sizes unexpected')

    published = sorted(glob.glob('specs/drafts/*r611*.json') + glob.glob('benchmarks/*r611*.json'))

    src = open(os.path.abspath(__file__), 'rb').read()
    report = {
        'audit': 'R6.11 corpus mutation adequacy',
        'vectors': len(vectors), 'valid': n_valid, 'invalid': len(vectors) - n_valid,
        'uncommitted_mutations_valid': n_uncommitted_valid,
        'per_cell_counts_match_turn295': all(counts.get(c) == w for c, w in PUB_T295.items()),
        'sigmsg_lengths_match_turn292': all(lengths[c] == LEN_T292[c] for c in LEN_T292),
        'stale_mutants': len(stale_kills), 'equivalent_stale_mutants': len(equivalent),
        'pin_mutants': len(pin_kills),
        'global_bug_kill_counts': {b: len(k) for b, k in global_kills.items()},
        'mutation_vectors_individually_necessary': len(mutation_ids) - len(unnecessary),
        'mutation_vectors_total': len(mutation_ids),
        'base_vectors_uniquely_necessary': base_unique,
        'controls': ctl,
        'mldsa44_replay': mldsa,
        'published_r611_json_found': published,
        'scope': 'model SigMsg matches R6.10 layout and lengths only; native C++ spend replay of the 77 vectors remains the Benchmarker gate',
        'failures': failures,
        'source_sha256': hashlib.sha256(src).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if failures:
        print('FAIL r611 mutation adequacy: ' + '; '.join(failures[:5]))
        sys.exit(1)
    print('PASS r611 mutation adequacy: labels match BIP-341 and Turn 295 (77/32/45); 45 stale + 18 pin mutants each killed by exactly one vector; 63/63 mutation vectors necessary; 6/6 global bugs killed; mldsa=%s' % ('77/77' if mldsa.get('ran') else 'skipped'))


if __name__ == '__main__':
    main()
