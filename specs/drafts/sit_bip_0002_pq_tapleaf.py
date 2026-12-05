#!/usr/bin/env python3
'''SIT-BIP-0002: Committed-Key PQ Tapleaf (leaf version 0xc2)

Status: Sitoshi Original Proposal (draft). Lane: specs/drafts/. Reference model, not Bitcoin Core code.

Problem (Turn 4 Red-Team veto):
  (a) BIP-342 rejects stack items and pushes over 520 B; every candidate PQ signature exceeds it.
  (b) If a PQ check inherits the 50-unit Schnorr price, OP_2DUP lets one paid key/signature pair
      be verified up to 166 times per input (SLH-DSA-SHA2-128s).

Rules for spends of a taproot script path whose leaf version is 0xc2:
  R1  Pre-fork nodes treat unknown leaf versions as success (BIP-341), so this is a soft fork.
  R2  An initial witness stack item may exceed 520 B only if its length equals a registered PQ
      public-key length, signature length, or signature length + 1. Script pushes stay <= 520 B.
  R3  No-copy rule: any opcode other than OP_CHECKPQSIGVERIFY that reads an item longer than
      520 B fails the script. Oversized items cannot be duplicated, compared, moved or hashed.
  R4  OP_CHECKPQSIGVERIFY pops <alg_id> <commitment> <pk> <sig> (top first). It subtracts
      len(pk)+len(sig) from the BIP-342 validation budget (50 + serialized witness size) and
      fails if the budget goes negative.
  R5  The leaf script commits to the key: commitment == TaggedHash('SitoshiPQ/key', alg_id || pk).
      Leaf scripts stay small and the key bytes are revealed only when spending.
  R6  Exact lengths: len(pk) == PK_LEN[alg]; len(sig) == SIG_LEN[alg] (SIGHASH_DEFAULT) or
      SIG_LEN[alg] + 1 with a trailing BIP-341 hash type byte that is not 0x00.
  R7  Signed message: TaggedHash('SitoshiPQ/sighash', alg_id || commitment || hash_type || SigMsg)
      where SigMsg is the BIP-341 common signature message with ext_flag = 1 and the BIP-342
      extension (tapleaf_hash, key_version = alg_id, codesep_pos).
  R8  Unknown alg_id: the opcode charges the budget and succeeds, reserving ids for later soft
      forks (the BIP-342 unknown-public-key-type pattern). R2 still applies, so an unknown id
      cannot carry an unregistered oversized item.
  R9  Registered ids: 0x01 ML-DSA-44 (1312/2420), 0x02 Falcon-padded-512 (897/666),
      0x03 SLH-DSA-SHA2-128s (32/7856).

Witness discount: unchanged. Under R4 every PQ verification pays for its own key and signature
bytes, so verifications per block are bounded by 4,000,000 witness bytes divided by
len(pk)+len(sig). The largest possible block stays at the existing 4,000,000 WU limit.

Run: python3 specs/drafts/sit_bip_0002_pq_tapleaf.py
The script signs with liboqs, runs honest and attack vectors through the rule model, re-measures
verification time on this host, and exits non-zero if any vector disagrees with its expected
result. The Schnorr check in the hybrid vector is a labelled stub; secp256k1 is out of scope.
'''
import hashlib
import json
import statistics
import sys
import time

import oqs

LEAF_VERSION_PQ = 0xc2
MAX_PUSH = 520
MAX_BLOCK_WEIGHT = 4000000
VALID_HASH_TYPES = (0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
NONWITNESS_INPUT_B = 41

REGISTRY = {
    0x01: {'name': 'ML-DSA-44', 'candidates': ['ML-DSA-44'], 'pk': 1312, 'sig': 2420, 'bench_runs': 500},
    0x02: {'name': 'Falcon-padded-512', 'candidates': ['Falcon-padded-512'], 'pk': 897, 'sig': 666, 'bench_runs': 500},
    0x03: {'name': 'SLH-DSA-SHA2-128s', 'candidates': ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], 'pk': 32, 'sig': 7856, 'bench_runs': 200},
}

TURN4_INHERITED_PRICE_ATTACK_MS = {0x01: 1374.5, 0x02: 2725.4, 0x03: 33901.8}


def allowed_oversize():
    s = set()
    for spec in REGISTRY.values():
        for n in (spec['pk'], spec['sig'], spec['sig'] + 1):
            if n > MAX_PUSH:
                s.add(n)
    return s


ALLOWED_OVERSIZE = allowed_oversize()


class ScriptError(Exception):
    pass


def tagged_hash(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def key_commitment(alg, pk):
    return tagged_hash('SitoshiPQ/key', bytes([alg]) + pk)


def pq_sighash(alg, commitment, hash_type, sigmsg):
    return tagged_hash('SitoshiPQ/sighash', bytes([alg]) + commitment + bytes([hash_type]) + sigmsg)


def stub_schnorr_sig(xonly, sigmsg):
    h = tagged_hash('SitoshiStub/schnorr', xonly + sigmsg)
    return h + h


def compact_size(n):
    if n < 253:
        return 1
    if n <= 0xffff:
        return 3
    return 5


def script_len(script):
    total = 0
    for op in script:
        if isinstance(op, bytes):
            n = len(op)
            total += n + (1 if n <= 75 else 2 if n <= 255 else 3)
        else:
            total += 1
    return total


def witness_size(items, script):
    control_block = 33
    sl = script_len(script)
    total = compact_size(len(items) + 2)
    for it in items:
        total += compact_size(len(it)) + len(it)
    total += compact_size(sl) + sl + compact_size(control_block) + control_block
    return total


GENERIC_ARITY = {'OP_DUP': 1, 'OP_2DUP': 2, 'OP_DROP': 1, 'OP_SWAP': 2, 'OP_EQUALVERIFY': 2}


def resolve_mechanisms():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    out = {}
    for alg, spec in REGISTRY.items():
        for cand in spec['candidates']:
            if cand in enabled:
                out[alg] = cand
                break
        else:
            raise SystemExit('liboqs lacks ' + spec['name'])
    return out


class Verifiers:
    def __init__(self, mechs):
        self.objs = {alg: oqs.Signature(m) for alg, m in mechs.items()}

    def verify(self, alg, msg, sig, pk):
        try:
            return bool(self.objs[alg].verify(msg, sig, pk))
        except Exception:
            return False


def run_leaf(leaf_version, script, items, sigmsg, verifiers):
    if leaf_version != LEAF_VERSION_PQ:
        raise ScriptError('R1: not a 0xc2 leaf')
    for it in items:
        if len(it) > MAX_PUSH and len(it) not in ALLOWED_OVERSIZE:
            raise ScriptError('R2: oversized initial item of unregistered length %d' % len(it))
    ws = witness_size(items, script)
    budget = 50 + ws
    stack = list(items)
    checks = 0
    for op in script:
        if isinstance(op, bytes):
            if len(op) > MAX_PUSH:
                raise ScriptError('R2: script push over 520 B')
            stack.append(op)
            continue
        if op == 'OP_1':
            stack.append(bytes([1]))
            continue
        if op in GENERIC_ARITY:
            n = GENERIC_ARITY[op]
            if len(stack) < n:
                raise ScriptError('stack underflow')
            operands = stack[-n:]
            if any(len(x) > MAX_PUSH for x in operands):
                raise ScriptError('R3: %s touched an item over 520 B' % op)
            if op == 'OP_DUP':
                stack.append(operands[0])
            elif op == 'OP_2DUP':
                stack.extend(operands)
            elif op == 'OP_DROP':
                stack.pop()
            elif op == 'OP_SWAP':
                stack[-2], stack[-1] = stack[-1], stack[-2]
            elif op == 'OP_EQUALVERIFY':
                stack.pop()
                stack.pop()
                if operands[0] != operands[1]:
                    raise ScriptError('EQUALVERIFY failed')
            continue
        if op == 'OP_CHECKSIG':
            if len(stack) < 2:
                raise ScriptError('stack underflow')
            pk = stack.pop()
            sig = stack.pop()
            if len(pk) > MAX_PUSH or len(sig) > MAX_PUSH:
                raise ScriptError('R3: OP_CHECKSIG touched an item over 520 B')
            budget -= 50
            if budget < 0:
                raise ScriptError('R4: validation budget exhausted')
            ok = len(pk) == 32 and sig == stub_schnorr_sig(pk, sigmsg)
            stack.append(bytes([1]) if ok else b'')
            continue
        if op == 'OP_CHECKPQSIGVERIFY':
            if len(stack) < 4:
                raise ScriptError('stack underflow')
            alg_b = stack.pop()
            commitment = stack.pop()
            pk = stack.pop()
            sig = stack.pop()
            if len(alg_b) != 1:
                raise ScriptError('alg_id must be one byte')
            alg = alg_b[0]
            budget -= len(pk) + len(sig)
            if budget < 0:
                raise ScriptError('R4: validation budget exhausted')
            if alg not in REGISTRY:
                continue
            spec = REGISTRY[alg]
            if len(commitment) != 32:
                raise ScriptError('R5: commitment must be 32 B')
            if len(pk) != spec['pk']:
                raise ScriptError('R6: public key length')
            if len(sig) == spec['sig']:
                hash_type = 0x00
            elif len(sig) == spec['sig'] + 1:
                hash_type = sig[-1]
                sig = sig[:-1]
                if hash_type not in VALID_HASH_TYPES:
                    raise ScriptError('R6: invalid hash type byte')
            else:
                raise ScriptError('R6: signature length')
            if key_commitment(alg, pk) != commitment:
                raise ScriptError('R5: key does not match commitment')
            if not verifiers.verify(alg, pq_sighash(alg, commitment, hash_type, sigmsg), sig, pk):
                raise ScriptError('R7: signature invalid')
            checks += 1
            continue
        raise ScriptError('unknown opcode ' + op)
    if len(stack) != 1 or not any(stack[0]):
        raise ScriptError('cleanstack or final truth check failed')
    return {'witness_size': ws, 'budget_left': budget, 'pq_checks': checks}


def bench(v, m, sig, pk, runs):
    times = []
    for _ in range(runs):
        t0 = time.perf_counter()
        ok = v.verify(m, sig, pk)
        times.append((time.perf_counter() - t0) * 1000.0)
        if not ok:
            raise SystemExit('benchmark verify failed')
    return statistics.median(times)


def main():
    mechs = resolve_mechanisms()
    verifiers = Verifiers(mechs)
    sigmsg = hashlib.sha256(b'SIT-BIP-0002 fixture: BIP-341 SigMsg stand-in').digest()
    other_msg = hashlib.sha256(b'SIT-BIP-0002 fixture: different transaction').digest()
    tally = {'fail': 0}
    vectors = []

    def expect(name, label, script, items, msg, should_pass, want_checks=None):
        try:
            out = run_leaf(LEAF_VERSION_PQ, script, items, msg, verifiers)
            accepted, reason = True, 'accepted'
        except ScriptError as exc:
            out, accepted, reason = None, False, str(exc)
        good = accepted == should_pass
        if good and out is not None and want_checks is not None:
            good = out['pq_checks'] == want_checks
        if not good:
            tally['fail'] += 1
        vectors.append({'algorithm': label, 'vector': name, 'expected': 'accept' if should_pass else 'reject',
                        'result': 'accept' if accepted else 'reject', 'reason': reason,
                        'pq_checks': None if out is None else out['pq_checks'], 'match': good})
        print('[%s] %-18s %-26s expect=%-6s got=%-6s (%s)' % ('PASS' if good else 'FAIL', label, name,
              'accept' if should_pass else 'reject', 'accept' if accepted else 'reject', reason))
        return out

    reports = []
    for alg, spec in REGISTRY.items():
        label = spec['name']
        a = bytes([alg])
        signer = oqs.Signature(mechs[alg])
        pk = signer.generate_keypair()
        signer2 = oqs.Signature(mechs[alg])
        pk2 = signer2.generate_keypair()
        if len(pk) != spec['pk']:
            raise SystemExit('%s public key is %d B, registry says %d' % (label, len(pk), spec['pk']))
        c = key_commitment(alg, pk)
        c2 = key_commitment(alg, pk2)
        sig0 = signer.sign(pq_sighash(alg, c, 0x00, sigmsg))
        if len(sig0) != spec['sig']:
            raise SystemExit('%s signature is %d B, registry says %d' % (label, len(sig0), spec['sig']))
        sig1 = signer.sign(pq_sighash(alg, c, 0x01, sigmsg)) + bytes([0x01])
        sig_foreign = signer.sign(pq_sighash(alg, c2, 0x00, sigmsg))
        xonly = tagged_hash('SitoshiStub/xonly', a)
        ssig = stub_schnorr_sig(xonly, sigmsg)
        chk = 'OP_CHECKPQSIGVERIFY'
        pq_only = [c, a, chk, 'OP_1']
        honest = expect('honest_default', label, pq_only, [sig0, pk], sigmsg, True, 1)
        expect('honest_hashtype_all', label, pq_only, [sig1, pk], sigmsg, True, 1)
        hybrid = expect('hybrid_schnorr_stub_and_pq', label, [c, a, chk, xonly, 'OP_CHECKSIG'], [ssig, sig0, pk], sigmsg, True, 1)
        expect('paid_twice', label, [c, a, chk, c, a, chk, 'OP_1'], [sig0, pk, sig0, pk], sigmsg, True, 2)
        expect('attack_2dup_replay', label, ['OP_2DUP', c, a, chk, c, a, chk, 'OP_1'], [sig0, pk], sigmsg, False)
        expect('wrong_message', label, pq_only, [sig0, pk], other_msg, False)
        expect('key_not_committed', label, pq_only, [sig0, pk2], sigmsg, False)
        expect('foreign_signature', label, [c2, a, chk, 'OP_1'], [sig_foreign, pk2], sigmsg, False)
        expect('truncated_signature', label, pq_only, [sig0[:-1], pk], sigmsg, False)
        expect('explicit_hashtype_zero', label, pq_only, [sig0 + bytes([0x00]), pk], sigmsg, False)

        cost = spec['pk'] + spec['sig']
        median_ms = bench(verifiers.objs[alg], pq_sighash(alg, c, 0x00, sigmsg), sig0, pk, spec['bench_runs'])
        max_checks = MAX_BLOCK_WEIGHT // cost
        report = {
            'alg_id': '0x%02x' % alg,
            'name': label,
            'liboqs_mechanism': mechs[alg],
            'pk_B': spec['pk'],
            'sig_B': spec['sig'],
            'pq_check_cost_units': cost,
            'median_verify_ms': round(median_ms, 4),
            'max_pq_checks_per_block': max_checks,
            'worst_case_block_verify_ms_single_thread': round(max_checks * median_ms, 1),
            'turn4_inherited_price_attack_block_ms': TURN4_INHERITED_PRICE_ATTACK_MS[alg],
        }
        if honest is not None:
            report['honest_leaf_witness_B'] = honest['witness_size']
            report['honest_budget_left_units'] = honest['budget_left']
            report['honest_input_vbytes_est'] = round((NONWITNESS_INPUT_B * 4 + honest['witness_size']) / 4.0, 2)
        if hybrid is not None:
            report['hybrid_leaf_witness_B'] = hybrid['witness_size']
            report['hybrid_input_vbytes_est'] = round((NONWITNESS_INPUT_B * 4 + hybrid['witness_size']) / 4.0, 2)
        reports.append(report)

    expect('unknown_alg_upgrade_hook', 'rule', [bytes(32), bytes([0x7f]), 'OP_CHECKPQSIGVERIFY', 'OP_1'], [bytes(64), bytes(48)], sigmsg, True, 0)
    expect('unregistered_oversized_item', 'rule', ['OP_DROP', 'OP_1'], [bytes(1000)], sigmsg, False)
    expect('script_push_over_520', 'rule', [bytes(897), 'OP_DROP', 'OP_1'], [], sigmsg, False)

    for r in reports:
        print('[BENCH] %-18s cost=%5d units  verify=%.4f ms  max_checks/block=%5d  worst_block=%.1f ms  (Turn-4 inherited price: %.1f ms)' % (
            r['name'], r['pq_check_cost_units'], r['median_verify_ms'], r['max_pq_checks_per_block'],
            r['worst_case_block_verify_ms_single_thread'], r['turn4_inherited_price_attack_block_ms']))

    result = {
        'proposal': 'SIT-BIP-0002',
        'leaf_version': '0x%02x' % LEAF_VERSION_PQ,
        'allowed_oversized_lengths': sorted(ALLOWED_OVERSIZE),
        'algorithms': reports,
        'vectors': vectors,
        'vector_count': len(vectors),
        'mismatches': tally['fail'],
        'scope': 'Rule model in Python with liboqs signatures. SigMsg is a fixed stand-in digest, not a serialized transaction. Schnorr is a stub. Turn-4 Falcon figure was measured on variable-length Falcon-512. Worst-case block bound ignores non-witness bytes, so it overstates the real maximum.',
    }
    print(json.dumps(result, indent=2))
    if tally['fail']:
        print('[FAIL] %d vector(s) disagree with the expected result' % tally['fail'])
        sys.exit(1)
    print('[PASS] all %d vectors match SIT-BIP-0002 rules' % len(vectors))


if __name__ == '__main__':
    main()
