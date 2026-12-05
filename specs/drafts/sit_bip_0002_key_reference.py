#!/usr/bin/env python3
# SIT-BIP-0002 sections 2 and 6: normative rule text plus executable reference model.
#
# R2 Large operands (resolves Red-Team blocker 2, Turns 4, 8 and 14)
#  R2.1 In a leaf of version 0xc2, an initial witness stack item longer than 520 B
#       is valid only if its length equals a registered pk_len or sig_len.
#       A script push longer than 520 B is invalid.
#  R2.2 A large item may be consumed only by OP_CHECKPQSIGVERIFY, as its signature
#       or key operand, at the exact registered length for that check's alg_id.
#       OP_SWAP, OP_ROT and OP_2SWAP may reposition it. Any other opcode that copies,
#       hashes, sizes, drops or verifies it, or moves it to the altstack, fails the script.
#  R2.3 The script fails if a large item remains on the stack when it terminates.
#  R2.4 Each OP_CHECKPQSIGVERIFY debits the input budget (50 + serialized witness
#       size, as in BIP-342) by len(sig)+len(pk), or by len(sig)+32 under R6.4.
#
# R6 Transaction-scoped key references
#  R6.1 Pre-pass: for every 0xc2 input whose key operand is non-empty, the key must
#       open that input's own commitment, SHA256(tag || alg_id || pk). The key is then
#       recorded in the transaction key map under (alg_id, commitment).
#  R6.2 An input whose key operand is empty uses the key map entry for its own
#       (alg_id, commitment). If there is no entry, the transaction is invalid.
#       Input position does not matter, so after the pre-pass, inputs still
#       validate in parallel.
#  R6.3 References are allowed only for registry entries marked ref_allowed. This
#       model marks ML-DSA-44 and Falcon-padded-512. SLH-DSA-128s is not marked
#       because its key is 32 B, so a reference saves almost nothing.
#  R6.4 A referencing input is debited len(sig)+32.
#
# Scope: each input signs a test digest, not the section 5 SigMsg. Weight counts
# inputs only (41 B non-witness plus witness). Timing uses liboqs verify, which
# decodes the key on every call, so referencing-input times are an upper bound.
import hashlib, json, os, statistics, sys, time
import oqs

SCHEMES = [
    ('ML-DSA-44', 0x01, ['ML-DSA-44', 'Dilithium2']),
    ('Falcon-padded-512', 0x02, ['Falcon-padded-512']),
    ('SLH-DSA-SHA2-128s', 0x03, ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple']),
]
REF_ALLOWED = {'ML-DSA-44': True, 'Falcon-padded-512': True, 'SLH-DSA-SHA2-128s': False}
REPS = {'ML-DSA-44': 2000, 'Falcon-padded-512': 2000, 'SLH-DSA-SHA2-128s': 200}
MAX_BLOCK_WEIGHT = 4000000
NONWITNESS_INPUT_WU = 41 * 4
LEAF_SCRIPT_B = 35
CONTROL_BLOCK_B = 33
REF_DEBIT = 32
BUDGET_OFFSET = 50
REG = {}


def cs(n):
    return 1 if n < 0xfd else (3 if n <= 0xffff else 5)


def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(p)
    return h.digest()


def commit(alg_id, pk):
    return H(b'SitPQ/KeyCommit', bytes([alg_id]), pk)


def witness_size(sig_len, pk_len):
    items = [sig_len, pk_len, LEAF_SCRIPT_B, CONTROL_BLOCK_B]
    return cs(len(items)) + sum(cs(n) + n for n in items)


def input_weight(sig_len, pk_len):
    return NONWITNESS_INPUT_WU + witness_size(sig_len, pk_len)


def tx_digest(tx, i):
    return H(b'SitPQ/TestDigest', tx['salt'], i.to_bytes(4, 'little'))


def resolve(cands):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for c in cands:
        if c in enabled:
            return c
    return None


def validate(tx):
    keymap = {}
    for i, inp in enumerate(tx['inputs']):
        r = REG[inp['alg']]
        if inp['pk']:
            if len(inp['pk']) != r['pk_len']:
                return 'reject', 'R2: input %d key operand length %d not registered' % (i, len(inp['pk'])), 0
            if commit(r['alg_id'], inp['pk']) != inp['commitment']:
                return 'reject', 'R6.1: input %d key does not open its own commitment' % i, 0
            keymap[(inp['alg'], inp['commitment'])] = inp['pk']
    checks = 0
    for i, inp in enumerate(tx['inputs']):
        r = REG[inp['alg']]
        if len(inp['sig']) != r['sig_len']:
            return 'reject', 'R5.2: input %d signature must be exactly %d B' % (i, r['sig_len']), checks
        budget = BUDGET_OFFSET + witness_size(len(inp['sig']), len(inp['pk']))
        if inp['pk']:
            pk = inp['pk']
            debit = len(inp['sig']) + len(pk)
        else:
            if not r['ref_allowed']:
                return 'reject', 'R6.3: input %d key references not registered for %s' % (i, inp['alg']), checks
            pk = keymap.get((inp['alg'], inp['commitment']))
            if pk is None:
                return 'reject', 'R6.2: input %d references a key no input discloses' % i, checks
            debit = len(inp['sig']) + REF_DEBIT
        if debit > budget:
            return 'reject', 'R2.4: input %d debit %d exceeds budget %d' % (i, debit, budget), checks
        checks += 1
        if not r['verifier'].verify(tx_digest(tx, i), inp['sig'], pk):
            return 'reject', 'signature check failed: input %d' % i, checks
    return 'accept', 'accepted', checks


def build(name, keys, labels, disclose=None, signer_labels=None, commit_override=None):
    r = REG[name]
    if disclose is None:
        seen = set()
        disclose = set()
        for pos, l in enumerate(labels):
            if l not in seen:
                seen.add(l)
                disclose.add(pos)
    signer_labels = signer_labels or labels
    commit_override = commit_override or {}
    tx = {'salt': os.urandom(32), 'inputs': []}
    for pos, l in enumerate(labels):
        pk = keys[l][1]
        c = commit_override.get(pos, commit(r['alg_id'], pk))
        tx['inputs'].append({'alg': name, 'commitment': c, 'pk': pk if pos in disclose else b'', 'sig': b''})
    for pos, l in enumerate(signer_labels):
        tx['inputs'][pos]['sig'] = keys[l][0].sign(tx_digest(tx, pos))
    return tx


def vectors(name, keys):
    r = REG[name]
    other = (r['alg_id'] % 3) + 1
    V = []
    V.append(('single_disclosure', build(name, keys, [0]), 'accepted', 'accepted'))
    V.append(('interleaved_8', build(name, keys, [0, 1, 0, 2, 1, 3, 2, 0]), 'accepted', 'R6.3'))
    V.append(('ref_without_discloser', build(name, keys, [0, 0], disclose=set()), 'R6.2', 'R6.3'))
    V.append(('ref_cross_algorithm_commitment',
              build(name, keys, [0, 0], commit_override={1: commit(other, keys[0][1])}), 'R6.2', 'R6.3'))
    t = build(name, keys, [0])
    t['inputs'][0]['pk'] = keys[1][1]
    V.append(('disclosed_key_opens_other_commitment', t, 'R6.1', 'R6.1'))
    t = build(name, keys, [0])
    t['inputs'][0]['pk'] = keys[0][1] + bytes([0])
    V.append(('unregistered_key_length', t, 'R2', 'R2'))
    t = build(name, keys, [0])
    t['inputs'][0]['sig'] = t['inputs'][0]['sig'][:-1]
    V.append(('truncated_signature', t, 'R5.2', 'R5.2'))
    t = build(name, keys, [0, 0], disclose={0, 1})
    a = t['inputs']
    a[0]['sig'], a[1]['sig'] = a[1]['sig'], a[0]['sig']
    V.append(('swapped_signatures_same_key', t, 'signature', 'signature'))
    V.append(('ref_signed_by_other_key', build(name, keys, [0, 0], signer_labels=[0, 1]), 'signature', 'R6.3'))
    t = build(name, keys, [0, 0])
    s = bytearray(t['inputs'][0]['sig'])
    s[10] ^= 1
    t['inputs'][0]['sig'] = bytes(s)
    V.append(('discloser_signature_invalid', t, 'signature', 'signature'))
    V.append(('ref_before_discloser', build(name, keys, [0, 0], disclose={1}), 'accepted', 'R6.3'))
    V.append(('redundant_disclosure', build(name, keys, [0, 0], disclose={0, 1}), 'accepted', 'accepted'))
    return V


def median_verify_ms(mech, reps):
    s = oqs.Signature(mech)
    pk = s.generate_keypair()
    msg = os.urandom(32)
    sig = s.sign(msg)
    v = oqs.Signature(mech)
    means = []
    for _ in range(7):
        ok = True
        t0 = time.perf_counter_ns()
        for _ in range(reps):
            ok = v.verify(msg, sig, pk) and ok
        means.append((time.perf_counter_ns() - t0) / reps / 1e6)
        assert ok
    return statistics.median(means)


def main():
    failures = []
    skipped = []
    for name, alg_id, cands in SCHEMES:
        mech = resolve(cands)
        if mech is None:
            skipped.append(name)
            continue
        d = oqs.Signature(mech).details
        REG[name] = {'alg_id': alg_id, 'mech': mech, 'pk_len': d['length_public_key'],
                     'sig_len': d['length_signature'], 'ref_allowed': REF_ALLOWED[name],
                     'verifier': oqs.Signature(mech)}
    if skipped:
        failures.append('missing schemes: %s' % ', '.join(skipped))

    bounds = []
    for name, r in REG.items():
        fw = input_weight(r['sig_len'], r['pk_len'])
        rw = input_weight(r['sig_len'], 0)
        ms = median_verify_ms(r['mech'], REPS[name])
        honest = MAX_BLOCK_WEIGHT // fw
        refv = 1 + (MAX_BLOCK_WEIGHT - fw) // rw
        ref_budget = BUDGET_OFFSET + witness_size(r['sig_len'], 0)
        full_budget = BUDGET_OFFSET + witness_size(r['sig_len'], r['pk_len'])
        if ref_budget < r['sig_len'] + REF_DEBIT:
            failures.append('%s: referencing input underfunded' % name)
        if full_budget < r['sig_len'] + r['pk_len']:
            failures.append('%s: disclosing input underfunded' % name)
        bounds.append({'scheme': name, 'liboqs_mechanism': r['mech'], 'pk_B': r['pk_len'], 'sig_B': r['sig_len'],
                       'verify_ms': ms, 'full_input_WU': fw, 'ref_input_WU': rw,
                       'full_budget': full_budget, 'full_debit': r['sig_len'] + r['pk_len'],
                       'ref_budget': ref_budget, 'ref_debit': r['sig_len'] + REF_DEBIT,
                       'honest_block_verifies': honest, 'honest_block_ms': honest * ms,
                       'ref_block_verifies': refv, 'ref_block_ms': refv * ms,
                       'ref_allowed': r['ref_allowed']})
    ceiling = max(b['honest_block_ms'] for b in bounds) if bounds else 0.0
    for b in bounds:
        b['ref_vs_own_honest_x'] = round(b['ref_block_ms'] / b['honest_block_ms'], 3)
        b['ref_vs_global_ceiling_x'] = round(b['ref_block_ms'] / ceiling, 3)
        if b['ref_allowed'] and b['ref_block_ms'] > ceiling:
            failures.append('%s: ref block %.1f ms exceeds ceiling %.1f ms' % (b['scheme'], b['ref_block_ms'], ceiling))
        for k in ('verify_ms', 'honest_block_ms', 'ref_block_ms'):
            b[k] = round(b[k], 4)

    results = []
    weights = []
    for name, r in REG.items():
        keys = []
        for _ in range(4):
            s = oqs.Signature(r['mech'])
            pk = s.generate_keypair()
            keys.append((s, pk))
        for vname, tx, exp_a, exp_d in vectors(name, keys):
            exp = exp_a if r['ref_allowed'] else exp_d
            res, reason, checks = validate(tx)
            ok = reason.startswith(exp) and ((res == 'accept') == (exp == 'accepted'))
            if not ok:
                failures.append('%s/%s: expected %s, got %s' % (name, vname, exp, reason))
            results.append({'scheme': name, 'vector': vname, 'expected': exp, 'result': res,
                            'reason': reason, 'pq_checks': checks, 'match': ok})
        full = 8 * input_weight(r['sig_len'], r['pk_len'])
        first = 4 * input_weight(r['sig_len'], r['pk_len']) + 4 * input_weight(r['sig_len'], 0)
        weights.append({'scheme': name, 'interleaved_8_full_key_WU': full,
                        'interleaved_8_first_use_WU': first, 'saved_WU': full - first,
                        'ref_allowed': r['ref_allowed']})

    report = {'global_ceiling_ms': round(ceiling, 4), 'bounds': bounds, 'interleaved_weights': weights,
              'vector_count': len(results), 'mismatches': sum(1 for x in results if not x['match']),
              'vectors': results, 'failures': failures,
              'scope': 'Rule model with liboqs signatures over per-input test digests. Input-only weight; tx overhead ignored, which overstates block counts. liboqs re-decodes the key per verify, so referencing-input timing is an upper bound.'}
    print(json.dumps(report, indent=2))
    for b in bounds:
        print('[%s] %-18s honest=%d (%.1f ms)  ref=%d (%.1f ms, %.3fx own, %.3fx ceiling)  ref_allowed=%s' % (
            'PASS' if not b['ref_allowed'] or b['ref_vs_global_ceiling_x'] <= 1.0 else 'FAIL', b['scheme'],
            b['honest_block_verifies'], b['honest_block_ms'], b['ref_block_verifies'], b['ref_block_ms'],
            b['ref_vs_own_honest_x'], b['ref_vs_global_ceiling_x'], b['ref_allowed']))
    if failures:
        for f in failures:
            print('[FAIL] ' + f)
        sys.exit(1)
    print('[PASS] %d vectors, 0 mismatches; every ref-allowed scheme stays under the %.1f ms honest-block ceiling' % (len(results), ceiling))


if __name__ == '__main__':
    main()
