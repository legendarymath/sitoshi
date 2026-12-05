#!/usr/bin/env python3
'''Red-Team check of the 520 B stack-item exemption for PQ operands.

BIP-342 rejects any stack item over 520 B. Every PQ candidate needs a larger
signature or key, so the draft must exempt something. This script compares two
candidate exemption rules by exhaustive search over short tapscripts.

  naive : the 520 B limit is lifted for every witness item.
  typed : a witness item over 520 B is allowed only if
          (R1) its length equals a PQ key or signature size,
          (R2) no opcode other than OP_PQCHECKSIG copies, hashes, sizes,
               drops or VERIFYs it (pure moves SWAP/TOALT/FROMALT allowed),
          (R3) none remains on either stack when the script ends.
          OP_PQCHECKSIG pops <sig> <pk> <commit32>, checks sha256(pk)==commit32
          internally and verifies sig, so leaf scripts never push over 520 B.

Both rules keep the Turn 8 pricing: each OP_PQCHECKSIG charges len(pk)+len(sig)
against the BIP-342 budget (50 + witness size).

This is a model. Items are tracked by kind and length, and signature validity
is represented by type matching. The search shows which byte flows each rule
permits. It does not measure CPU time.
'''
import json
import sys
import time

MAX_ITEM = 520
ALGS = {
    'ML-DSA-44': (1312, 2420),
    'Falcon-padded-512': (897, 666),
    'SLH-DSA-SHA2-128s': (32, 7856),
}
PQ_SIZES = {n for pair in ALGS.values() for n in pair if n > MAX_ITEM}
OPS = ['DUP', '2DUP', 'OVER', 'DROP', '2DROP', 'SWAP', 'SHA256', 'SIZE',
       'TOALT', 'FROMALT', 'PUSHC', 'PQCHECKSIG', 'VERIFY']
OP_BYTES = {op: 1 for op in OPS}
OP_BYTES['PUSHC'] = 33
CONTROL_BLOCK_B = 33
DERIVED = -1
TRUE = (DERIVED, 'bool', 1, 1)


def big(item):
    return item[3] > MAX_ITEM


def big_bytes(items):
    return sum(i[3] for i in items if big(i))


def truthy(item):
    if item[1] == 'bool':
        return item[2] == 1
    return item[3] > 0


def step(st, op, typed, alg):
    main, alt, ver, charged, hashed, peak, used = st
    if op in ('DUP', 'SIZE'):
        if not main or (typed and big(main[-1])):
            return None
        new = main[-1] if op == 'DUP' else (DERIVED, 'num', None, 2)
        main = main + (new,)
    elif op == '2DUP':
        if len(main) < 2 or (typed and (big(main[-1]) or big(main[-2]))):
            return None
        main = main + main[-2:]
    elif op == 'OVER':
        if len(main) < 2 or (typed and big(main[-2])):
            return None
        main = main + (main[-2],)
    elif op in ('DROP', 'VERIFY'):
        if not main or (typed and big(main[-1])):
            return None
        if op == 'VERIFY' and not truthy(main[-1]):
            return None
        main = main[:-1]
    elif op == '2DROP':
        if len(main) < 2 or (typed and (big(main[-1]) or big(main[-2]))):
            return None
        main = main[:-2]
    elif op == 'SWAP':
        if len(main) < 2:
            return None
        main = main[:-2] + (main[-1], main[-2])
    elif op == 'SHA256':
        if not main:
            return None
        if big(main[-1]):
            if typed:
                return None
            hashed += main[-1][3]
        main = main[:-1] + ((DERIVED, 'hash', None, 32),)
    elif op == 'TOALT':
        if not main:
            return None
        alt, main = alt + (main[-1],), main[:-1]
    elif op == 'FROMALT':
        if not alt:
            return None
        main, alt = main + (alt[-1],), alt[:-1]
    elif op == 'PUSHC':
        main = main + ((DERIVED, 'commit', alg, 32),)
    elif op == 'PQCHECKSIG':
        if len(main) < 3:
            return None
        sig, pk, com = main[-3], main[-2], main[-1]
        pk_len, sig_len = ALGS[alg]
        ok = (com[1] == 'commit' and com[2] == alg
              and pk[1] == 'pk' and pk[2] == alg and pk[3] == pk_len
              and sig[1] == 'sig' and sig[2] == alg and sig[3] == sig_len)
        if not ok:
            return None
        charged += pk_len + sig_len
        ver += 1
        used = used | frozenset((sig[0], pk[0]))
        main = main[:-3] + (TRUE,)
    peak = max(peak, big_bytes(main) + big_bytes(alt))
    return (main, alt, ver, charged, hashed, peak, used)


def witness_admissible(witness, typed):
    if not typed:
        return True
    return all(i[3] in PQ_SIZES for i in witness if big(i))


def accepts(st, script, witness, typed):
    main, alt, ver, charged, hashed, peak, used = st
    if len(main) != 1 or not truthy(main[0]):
        return False
    if typed and (big_bytes(main) or big_bytes(alt)):
        return False
    witness_b = sum(i[3] for i in witness)
    script_b = sum(OP_BYTES[o] for o in script)
    budget = 50 + witness_b + script_b + CONTROL_BLOCK_B
    return charged <= budget


def initial_state(witness):
    return (tuple(witness), (), 0, 0, 0, big_bytes(witness), frozenset())


def explore(alg, witness, typed, max_len):
    res = {'nodes': 0, 'accepted': 0, 'max_verifies': 0,
           'max_stuffed_B': 0, 'max_hashed_big_B': 0, 'max_copied_big_B': 0,
           'witness_rejected': False, 'examples': {}}
    if not witness_admissible(witness, typed):
        res['witness_rejected'] = True
        return res
    init_big = big_bytes(witness)
    todo = [(initial_state(witness), ())]
    while todo:
        st, script = todo.pop()
        res['nodes'] += 1
        if script and accepts(st, script, witness, typed):
            res['accepted'] += 1
            stuffed = sum(i[3] for i in witness if big(i) and i[0] not in st[6])
            copied = st[5] - init_big
            res['max_verifies'] = max(res['max_verifies'], st[2])
            for key, val in (('max_stuffed_B', stuffed),
                             ('max_hashed_big_B', st[4]),
                             ('max_copied_big_B', copied)):
                if val > res[key]:
                    res[key] = val
                    res['examples'][key] = ' '.join(script)
        if len(script) < max_len:
            for op in OPS:
                nxt = step(st, op, typed, alg)
                if nxt is not None:
                    todo.append((nxt, script + (op,)))
    return res


def run_script(script, witness, typed, alg):
    if not witness_admissible(witness, typed):
        return False
    st = initial_state(witness)
    for op in script:
        st = step(st, op, typed, alg)
        if st is None:
            return False
    return accepts(st, script, witness, typed)


def witnesses(alg):
    pk_len, sig_len = ALGS[alg]
    sig = (0, 'sig', alg, sig_len)
    pk = (1, 'pk', alg, pk_len)
    return {
        'honest': [sig, pk],
        'junk_same_size_as_sig': [(2, 'junk', None, sig_len), sig, pk],
        'junk_4000B': [(2, 'junk', None, 4000), sig, pk],
    }


def main():
    max_len = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    t0 = time.time()
    report = {'max_script_ops': max_len, 'opcode_alphabet': OPS,
              'max_item_B': MAX_ITEM, 'schemes': []}
    failures = []
    honest_leaf = ('PUSHC', 'PQCHECKSIG')
    for alg in ALGS:
        wits = witnesses(alg)
        entry = {'scheme': alg, 'pk_B': ALGS[alg][0], 'sig_B': ALGS[alg][1],
                 'configs': {}}
        for name, wit in wits.items():
            for policy in ('naive', 'typed'):
                key = name + '/' + policy
                entry['configs'][key] = explore(alg, wit, policy == 'typed', max_len)
        entry['honest_leaf_accepted_typed'] = run_script(honest_leaf, wits['honest'], True, alg)
        entry['honest_leaf_accepted_naive'] = run_script(honest_leaf, wits['honest'], False, alg)
        report['schemes'].append(entry)

        c = entry['configs']
        if not entry['honest_leaf_accepted_typed']:
            failures.append(alg + ': honest leaf rejected by typed rule')
        for key, r in c.items():
            if not key.endswith('/typed'):
                continue
            for m in ('max_stuffed_B', 'max_hashed_big_B', 'max_copied_big_B'):
                if r[m] != 0:
                    ex = r['examples'].get(m)
                    failures.append(f'{alg} {key}: {m}={r[m]} via [{ex}]')
            if r['max_verifies'] > 1:
                failures.append(f'{alg} {key}: {r["max_verifies"]} verifies of one pair')
        if not c['junk_4000B/typed']['witness_rejected']:
            failures.append(alg + ': typed rule admitted a 4000 B non-PQ-size item')
        if c['junk_same_size_as_sig/naive']['max_stuffed_B'] == 0:
            failures.append(alg + ': model found no naive-rule stuffing (search too weak)')
        if c['honest/naive']['max_hashed_big_B'] == 0:
            failures.append(alg + ': model found no naive-rule unpriced hashing')

        n = c['junk_same_size_as_sig/naive']
        h = c['honest/naive']
        t = c['junk_same_size_as_sig/typed']
        print(f'[{"FAIL" if failures else "PASS"}] {alg:18s} naive: stuffed={n["max_stuffed_B"]} B '
              f'hashed={h["max_hashed_big_B"]} B copied={h["max_copied_big_B"]} B | '
              f'typed: accepted_with_junk={t["accepted"]} stuffed={t["max_stuffed_B"]} B '
              f'honest_leaf={entry["honest_leaf_accepted_typed"]}')

    report['elapsed_s'] = round(time.time() - t0, 2)
    report['failures'] = failures
    print(json.dumps(report, indent=2))
    if failures:
        for f in failures:
            print('[FAIL]', f)
        sys.exit(1)
    print('[PASS] typed rule: 0 B stuffed, copied or hashed across all scripts of <=%d ops' % max_len)


if __name__ == '__main__':
    main()
