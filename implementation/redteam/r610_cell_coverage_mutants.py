#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0002 R6.10 conformance coverage.
# Claim under test (Turn 289): a verifier wrong in exactly one (hash_type, annex)
# cell passes every expected-digest vector outside that cell.
# Method: independent R6.10 SigMsg, 14 cell-gated mutants with realistic dispatch
# bugs, 6 global bugs, BIP-341 length cross-check, corpus coverage scan, and one
# candidate expected-digest vector per cell (unsigned; Architect signs with the
# canonical pk_commit).
import glob, hashlib, itertools, json, os, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
OUT = os.path.join(HERE, 'r610_cell_coverage_vectors.json')
HASH_TYPES = [0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83]
CELLS = [(h, a) for h in HASH_TYPES for a in (0, 1)]
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha(tag.encode())
    return sha(t + t + msg)


def cs(n):
    if n < 0xfd:
        return bytes([n])
    return bytes([0xfd]) + struct.pack('<H', n)


def u32(x):
    return struct.pack('<I', x)


def u64(x):
    return struct.pack('<Q', x)


def p2tr(seed):
    return bytes([0x51, 0x20]) + sha(seed)


def ser_out(o):
    return u64(o['amount']) + cs(len(o['spk'])) + o['spk']


def label(cell):
    return '0x%02x/annex=%d' % cell


TX = {
    'version': 2,
    'locktime': 0,
    'inputs': [
        {'txid': sha(b'r610-prev-a'), 'vout': 1, 'sequence': 0xfffffffd,
         'amount': 150000, 'spk': p2tr(b'r610-spk-a')},
        {'txid': sha(b'r610-prev-b'), 'vout': 0, 'sequence': 0xfffffffe,
         'amount': 90000, 'spk': p2tr(b'r610-spk-b')},
    ],
    'outputs': [
        {'amount': 120000, 'spk': p2tr(b'r610-out-a')},
        {'amount': 110000, 'spk': bytes([0x00, 0x14]) + sha(b'r610-out-b')[:20]},
    ],
}
ANNEX = bytes([0x50]) + b'sitoshi-r610-annex'
EXT = {
    'tapleaf_hash': tagged('TapLeaf', b'sitoshi-r610-leaf'),
    'key_version': 0,
    'codesep_pos': 0xffffffff,
    'alg_id': 0x01,
    'pk_commit': sha(b'sitoshi-r610-pk-fixture'),
}


def ser_ext():
    return (EXT['tapleaf_hash'] + bytes([EXT['key_version']]) + u32(EXT['codesep_pos'])
            + bytes([EXT['alg_id']]) + EXT['pk_commit'])


def sigmsg(ht, a, bug=None, idx=0):
    acp = bool(ht & 0x80)
    out_t = ht & 3
    ins = TX['inputs']
    hb = 0x01 if (bug == 'default_as_all' and ht == 0x00) else ht
    m = bytes([0x00, hb]) + u32(TX['version']) + u32(TX['locktime'])
    use_acp = acp and bug != 'ignore_acp'
    if not use_acp:
        m += sha(b''.join(i['txid'] + u32(i['vout']) for i in ins))
        m += sha(b''.join(u64(i['amount']) for i in ins))
        m += sha(b''.join(cs(len(i['spk'])) + i['spk'] for i in ins))
        m += sha(b''.join(u32(i['sequence']) for i in ins))
    commit_all = out_t not in (2, 3)
    single = out_t == 3
    if bug == 'drop_outputs':
        commit_all = False
    if bug == 'none_commits_outputs' and out_t == 2:
        commit_all = True
    if bug == 'single_commits_all' and out_t == 3:
        commit_all = True
        single = False
    if commit_all:
        m += sha(b''.join(ser_out(o) for o in TX['outputs']))
    m += bytes([2 * 2 + a])  # ext_flag = 2 -> spend_type 4 or 5
    if use_acp:
        i = ins[idx]
        m += i['txid'] + u32(i['vout']) + u64(i['amount']) + cs(len(i['spk'])) + i['spk'] + u32(i['sequence'])
    else:
        m += u32(idx)
    if a and bug != 'drop_annex':
        m += sha(cs(len(ANNEX)) + ANNEX)
    if single:
        m += sha(ser_out(TX['outputs'][idx]))
    return m + ser_ext()


def digest(ht, a, bug=None):
    return tagged('TapSighash', sigmsg(ht, a, bug))


DISPATCH = {0x00: 'default_as_all', 0x01: 'drop_outputs', 0x02: 'none_commits_outputs',
            0x03: 'single_commits_all', 0x81: 'ignore_acp', 0x82: 'ignore_acp', 0x83: 'ignore_acp'}
CELL_BUG = {}
for _h in HASH_TYPES:
    CELL_BUG[(_h, 0)] = DISPATCH[_h]
    CELL_BUG[(_h, 1)] = 'drop_annex'


def gated(cell):
    def verify(ht, a):
        return digest(ht, a, CELL_BUG[cell] if (ht, a) == cell else None)
    return verify


def corpus_coverage():
    seen = []
    for pat in ('**/*r610*.json', '**/*r6_10*.json', '**/*tx_digest*.json'):
        seen += glob.glob(os.path.join(REPO, pat), recursive=True)
    for path in sorted(set(seen)):
        if os.path.abspath(path) == OUT:
            continue
        try:
            with open(path) as fh:
                data = json.load(fh)
        except Exception:
            continue
        vecs = data.get('vectors') if isinstance(data, dict) else data
        if not isinstance(vecs, list):
            continue
        cells, valid = set(), 0
        for v in vecs:
            if not isinstance(v, dict) or 'hash_type' not in v:
                continue
            ok = v.get('valid') is True or ('verdict' in v and v['verdict'] is None)
            if not ok:
                continue
            ht = v['hash_type']
            if isinstance(ht, str):
                ht = int(ht, 16) if ht.lower().startswith('0x') else int(ht)
            a = 1 if (v.get('annex') or v.get('annex_hex')) else 0
            valid += 1
            cells.add((ht, a))
        if valid:
            return {'path': os.path.relpath(path, REPO), 'valid_vectors': valid,
                    'cells_covered': sorted(label(c) for c in cells), 'cell_set': cells}
    return None


def main():
    base = {c: digest(*c) for c in CELLS}
    check(len(set(base.values())) == 14, '14 cell digests not distinct')
    check(len(ser_ext()) == 70, 'PQ extension is not 70 bytes')

    lengths = {}
    for (h, a) in CELLS:
        acp, out_t = bool(h & 0x80), h & 3
        want = 1 + 174 - 49 * acp - 32 * (out_t == 2) + 32 * a + 70
        got = len(sigmsg(h, a))
        lengths[label((h, a))] = got
        check(got == want, 'length %s got %d want %d' % (label((h, a)), got, want))

    m0, m1 = sigmsg(0x00, 0), sigmsg(0x01, 0)
    diff = [i for i in range(len(m0)) if m0[i] != m1[i]]
    check(diff == [1], '0x00 vs 0x01 differ outside hash_type byte: %r' % diff)

    gated_matrix = {}
    for cell in CELLS:
        v = gated(cell)
        killers = [c for c in CELLS if v(*c) != base[c]]
        gated_matrix[label(cell)] = [label(c) for c in killers]
        check(killers == [cell], 'gated mutant %s killed by %r' % (label(cell), killers))

    global_bugs = sorted(set(CELL_BUG.values()))
    global_matrix = {}
    for b in global_bugs:
        global_matrix[b] = [c for c in CELLS if digest(c[0], c[1], b) != base[c]]
        check(global_matrix[b], 'global bug %s undetectable' % b)
    min_cover = None
    for k in range(1, 15):
        for combo in itertools.combinations(CELLS, k):
            s = set(combo)
            if all(s & set(cs_) for cs_ in global_matrix.values()):
                min_cover = [label(c) for c in combo]
                break
        if min_cover:
            break
    check(min_cover is not None and len(min_cover) == 3, 'global min cover %r' % min_cover)

    corpus = corpus_coverage()
    if corpus:
        covered = corpus.pop('cell_set')
        survivors = [label(c) for c in CELLS if c not in covered]
        corpus['surviving_gated_mutants'] = survivors
        corpus['surviving_count'] = len(survivors)
    else:
        corpus = {'path': None, 'note': 'no R6.10 corpus JSON stored in repo; using Turn 282 reported 4 valid vectors',
                  'valid_vectors_reported': 4, 'surviving_gated_mutants_lower_bound': 14 - 4,
                  'surviving_lower_bound_if_annex_forbidden': 7 - 4}

    fixture = {
        'version': TX['version'], 'locktime': TX['locktime'], 'input_index': 0,
        'inputs': [{'txid': i['txid'].hex(), 'vout': i['vout'], 'sequence': i['sequence'],
                    'amount': i['amount'], 'spk': i['spk'].hex()} for i in TX['inputs']],
        'outputs': [{'amount': o['amount'], 'spk': o['spk'].hex()} for o in TX['outputs']],
        'ext': {'tapleaf_hash': EXT['tapleaf_hash'].hex(), 'key_version': 0,
                'codesep_pos': EXT['codesep_pos'], 'alg_id': EXT['alg_id'],
                'pk_commit_fixture': EXT['pk_commit'].hex()},
        'annex': ANNEX.hex(),
    }
    vectors = [{'cell': label(c), 'hash_type': c[0], 'annex': bool(c[1]),
                'sigmsg_len': lengths[label(c)], 'expected_digest': base[c].hex()} for c in CELLS]
    supplement = {'spec': 'SIT-BIP-0002 R6.10', 'status': 'candidate, unsigned',
                  'fixture': fixture, 'vectors': vectors}
    blob = json.dumps(supplement, sort_keys=True, indent=1)
    with open(OUT, 'w') as fh:
        fh.write(blob)

    report = {
        'cells': 14, 'gated_mutants': 14, 'gated_kill_matrix': gated_matrix,
        'global_bug_kill_counts': {b: len(v) for b, v in global_matrix.items()},
        'global_min_cover': min_cover, 'sigmsg_lengths': lengths, 'corpus': corpus,
        'supplement_sha256': hashlib.sha256(blob.encode()).hexdigest(),
        'source_sha256': hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest(),
        'failures': FAIL,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if FAIL:
        print('FAIL r610 cell coverage: %d checks failed' % len(FAIL))
        sys.exit(1)
    print('PASS r610 cell coverage: 14/14 gated mutants killed only in-cell; global bugs coverable by %d vectors; '
          'BIP-341 lengths match; supplement written' % len(min_cover))


if __name__ == '__main__':
    main()
