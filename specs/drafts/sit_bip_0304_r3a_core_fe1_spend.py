#!/usr/bin/env python3
'''SIT-BIP-0304 R3-A: a real 0xc4 FE-1 disclosure + reference spend on stock Bitcoin Core.

Turn 1134 (R3-F) froze FE-1 for v0.8 and left three adoption items. This file addresses
item 3 (Bitcoin Core carriage and block replay of a 0xc4 disclosure plus reference spend).
It adds no consensus rule. It pins the wire binding that earlier drafts modelled with
34/33-byte placeholders:

  FE-1.7 Leaf script (34 B): 0x20 || K_E || 0xac under leaf version 0xc4.
  FE-1.8 Witness, bottom to top: [sig (666 B), item, script, control (33 B)].
         item = 0xd1 || enc(s1) || tail : first disclosure (V1-V5, R3 insert-or-reject).
         item = empty                   : reference to (0xc4, K_E), R2/R3, 1,446 WU floor.
  FE-1.9 msg = BIP-341 TapSighash, SIGHASH_DEFAULT, ext_flag 1, with the BIP-342
         extension (tapleaf_hash of the 0xc4 leaf, key_version 0x00, codesep 0xffffffff).

Gates
  A1 64 fresh Falcon-padded-512 keys, 2 signatures each: the signer-side operand
     s1 = c - s2*h passes the unmodified T1075 fe1_verify, which returns E = NTT(h); stock
     liboqs accepts; the R3 table accepts disclosure+reference and rejects a duplicate
     disclosure, an orphan reference, a foreign-signature reference and bit-flipped operands.
  A2 Stock Core regtest (-acceptnonstdtxn=0): Core decodes our serialization identically,
     policy refuses the spend as an upgradable Taproot leaf version, generateblock mines it,
     and the witness read back from the block passes R3 with sighashes rebuilt from block data.
  A3 Soft-fork boundary: an operand with one flipped bit (same txid, new wtxid) is mined by
     the stock node but rejected by FE-1. A flipped control parity bit and a substituted K_E
     are rejected by stock Core, so unupgraded nodes still enforce the Taproot commitment.
  A4 The honest block is restored with reconsiderblock; verifychain passes.
Scope: one Core build and one mined key. Leaf semantics are enforced only by this Python
validator; native consensus code and ARM64 timing remain separate adoption items.
'''
import hashlib
import importlib.util
import json
import random
import struct
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import oqs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


FE1_PATH = HERE / 'sit_bip_0304_falcon_evaluation_committed_key.py'
REG_PATH = ROOT / 'implementation' / 'regtest' / 'fe1_sibling_leaf_relay.py'
T1075_SHA = '52a2215197318398516389eda08576beb4b525d450e8ba9f4aecba799755c8bc'
FE1 = load('sit_bip_0304_fe1_t1075', FE1_PATH)
REG = load('fe1_sibling_leaf_relay_t1127', REG_PATH)

Q, N = FE1.Q, FE1.N
LEAF = 0xc4
SCHEME = 'Falcon-padded-512'
SATS, FEE = 1_000_000, 20_000
FLOOR_WU, MIN_DISC_WU, MAX_VALID_OP = 1446, 1483, 1730
OFFLINE_KEYS, FLIPS_PER_KEY = 64, 4
SEED = 1135
H_X = 0x50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0
NINV = pow(N, Q - 2, Q)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def log(msg, t0):
    print('[r3a %6.1fs] %s' % (time.monotonic() - t0, msg), file=sys.stderr, flush=True)


def sha(b):
    return hashlib.sha256(b).digest()


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + struct.pack('<H', n)
    return bytes([0xfe]) + struct.pack('<I', n)


def item(b):
    return cs(len(b)) + b


def _inverse_matrix():
    inv_roots = np.array([pow(r, Q - 2, Q) for r in FE1.ROOTS], dtype=np.int64)
    m = np.zeros((N, N), dtype=np.int64)
    row = np.ones(N, dtype=np.int64)
    for i in range(N):
        m[i] = row
        row = row * inv_roots % Q
    return m


VINV = _inverse_matrix()


def inv_evals(E):
    return [int(v) * NINV % Q for v in (VINV @ np.array(E, dtype=np.int64)) % Q]


def centered(v):
    v %= Q
    return v - Q if v > Q // 2 else v


def negacyclic(a, b):
    full = np.convolve(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))
    r = full[:N].copy()
    r[:N - 1] -= full[N:]
    return [int(x) % Q for x in r]


def make_operand(h, E, msg, sig):
    '''Signer side of FE-1.2: s1 = c - s2*h (centered) plus tail entries for zero NTT(s2) slots.'''
    s2 = FE1.parse_sig(sig)
    c = FE1.hash_to_point(sig[1:41], msg)
    s2h = negacyclic(s2, h)
    s1 = [centered(ci - x) for ci, x in zip(c, s2h)]
    eb = FE1.evals(s2)
    zeros = [j for j in range(N) if eb[j] == 0]
    tail = b''.join(E[j].to_bytes(2, 'big') for j in zeros)
    return bytes([FE1.OP_TAG]) + FE1.encode_signed(s1) + tail, len(zeros)


def ref_verify(E, msg, sig):
    '''0xc4 reference: Falcon check against the cached evaluations E; the key is never rebuilt.'''
    try:
        s2 = FE1.parse_sig(sig)
    except FE1.Reject:
        return False
    c = FE1.hash_to_point(sig[1:41], msg)
    ea, eb = FE1.evals(c), FE1.evals(s2)
    es1 = [(x - y * e) % Q for x, y, e in zip(ea, eb, E)]
    s1 = [centered(v) for v in inv_evals(es1)]
    return sum(x * x for x in s1) + sum(y * y for y in s2) <= FE1.NORM_BOUND


def r3_validate(stacks, msgs):
    '''Upgraded-node FE-1 rules over 0xc4 witness stacks: R2 typed keys + R3 insert-or-reject.'''
    table = {}
    for i, (st, msg) in enumerate(zip(stacks, msgs)):
        if len(st) != 4:
            return ['reject', i, 'stack_shape']
        sig, op, script, control = st
        if len(control) != 33 or control[0] & 0xfe != LEAF:
            return ['reject', i, 'not_0xc4']
        if len(script) != 34 or script[0] != 0x20 or script[33] != 0xac:
            return ['reject', i, 'script_form']
        key = (LEAF, bytes(script[1:33]))
        if op:
            if key in table:
                return ['reject', i, 'duplicate_disclosure']
            try:
                table[key] = FE1.fe1_verify(key[1], msg, sig, op)
            except FE1.Reject as e:
                return ['reject', i, 'fe1:' + str(e)]
        else:
            if key not in table:
                return ['reject', i, 'orphan_reference']
            if not ref_verify(table[key], msg, sig):
                return ['reject', i, 'reference_signature']
    return ['accept', None, None]


def lift_x(x):
    p = REG.P
    y2 = (pow(x, 3, p) + 7) % p
    y = pow(y2, (p + 1) // 4, p)
    require(y * y % p == y2, 'NUMS point not on curve')
    return (x, y if y % 2 == 0 else p - y)


def leaf_script(ke):
    return bytes([0x20]) + ke + bytes([0xac])


def taproot(ke):
    script = leaf_script(ke)
    leaf_hash = REG.tagged('TapLeaf', bytes([LEAF]) + item(script))
    hx = H_X.to_bytes(32, 'big')
    t = int.from_bytes(REG.tagged('TapTweak', hx + leaf_hash), 'big')
    require(t < REG.N, 'TapTweak overflow')
    out = REG.add(lift_x(H_X), REG.generator_multiple(t))
    require(out is not None, 'tweaked point at infinity')
    control = bytes([LEAF | (out[1] & 1)]) + hx
    spk = bytes([0x51, 0x20]) + out[0].to_bytes(32, 'big')
    return {'script': script, 'leaf_hash': leaf_hash, 'control': control, 'spk': spk}


def tx_parts(outpoints, outs):
    prevs = [bytes.fromhex(o['txid'])[::-1] + struct.pack('<I', o['vout']) for o in outpoints]
    return {'version': 2, 'locktime': 0, 'prevs': prevs, 'seqs': [0xfffffffd] * len(prevs), 'outs': outs}


def tap_sighash(tx, idx, spks, amounts, leaf_hash):
    m = bytes([0x00, 0x00])  # epoch 0, SIGHASH_DEFAULT
    m += struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    m += sha(b''.join(tx['prevs']))
    m += sha(b''.join(struct.pack('<q', a) for a in amounts))
    m += sha(b''.join(item(s) for s in spks))
    m += sha(b''.join(struct.pack('<I', s) for s in tx['seqs']))
    m += sha(b''.join(struct.pack('<q', v) + item(s) for v, s in tx['outs']))
    m += bytes([2]) + struct.pack('<I', idx)  # ext_flag 1, no annex
    m += leaf_hash + bytes([0x00]) + bytes([0xff] * 4)
    return REG.tagged('TapSighash', m)


def serialize(tx, stacks):
    body = cs(len(tx['prevs'])) + b''.join(p + bytes([0]) + struct.pack('<I', s)
                                           for p, s in zip(tx['prevs'], tx['seqs']))
    body += cs(len(tx['outs'])) + b''.join(struct.pack('<q', v) + item(s) for v, s in tx['outs'])
    ver, lock = struct.pack('<i', tx['version']), struct.pack('<I', tx['locktime'])
    stripped = ver + body + lock
    wits = [cs(len(st)) + b''.join(item(x) for x in st) for st in stacks]
    full = ver + bytes([0, 1]) + body + b''.join(wits) + lock
    return {'raw': full.hex(), 'txid': sha(sha(stripped))[::-1].hex(), 'wtxid': sha(sha(full))[::-1].hex(),
            'weight': 3 * len(stripped) + len(full), 'bytes': len(full),
            'input_wu': [4 * 41 + len(w) for w in wits],
            'stack_hex': [[x.hex() for x in st] for st in stacks]}


def parts_from_block(mtx):
    outpoints = [{'txid': v['txid'], 'vout': v['vout']} for v in mtx['vin']]
    outs = [(round(o['value'] * 100_000_000), bytes.fromhex(o['scriptPubKey']['hex'])) for o in mtx['vout']]
    tx = tx_parts(outpoints, outs)
    tx['seqs'] = [v['sequence'] for v in mtx['vin']]
    tx['version'], tx['locktime'] = mtx['version'], mtx['locktime']
    return tx


def new_key():
    signer = oqs.Signature(SCHEME)
    pk = signer.generate_keypair()
    h = FE1.key_from_pk(pk)
    E = FE1.evals(h)
    return signer, pk, h, E, FE1.eval_commitment(E)


def a1_offline(t0):
    rng = random.Random(SEED)
    ver = oqs.Signature(SCHEME)
    op_lens, zero_slots, flips_rejected, cases = [], 0, 0, 0
    for k in range(OFFLINE_KEYS):
        signer, pk, h, E, ke = new_key()
        require(inv_evals(E) == h, 'inverse evaluation map')
        msgs = [rng.randbytes(32) for _ in range(2)]
        sigs = [signer.sign(m) for m in msgs]
        ops = []
        for m, s in zip(msgs, sigs):
            require(len(s) == 666 and ver.verify(m, s, pk), 'stock liboqs rejected an honest signature')
            op, z = make_operand(h, E, m, s)
            require(FE1.fe1_verify(ke, m, s, op) == E, 'fe1_verify must return NTT(h)')
            require(len(op) <= MAX_VALID_OP, 'operand above the 1,730 B bound')
            op_lens.append(len(op))
            zero_slots += z
            ops.append(op)
        tp = taproot(ke)
        sc, ctl = tp['script'], tp['control']
        honest = [[sigs[0], ops[0], sc, ctl], [sigs[1], b'', sc, ctl]]
        require(r3_validate(honest, msgs) == ['accept', None, None], 'honest disclosure+reference')
        dup = [[sigs[0], ops[0], sc, ctl], [sigs[1], ops[1], sc, ctl]]
        require(r3_validate(dup, msgs) == ['reject', 1, 'duplicate_disclosure'], 'duplicate disclosure')
        require(r3_validate([honest[1], honest[0]], msgs[::-1]) == ['reject', 0, 'orphan_reference'], 'orphan')
        foreign = [[sigs[0], ops[0], sc, ctl], [sigs[0], b'', sc, ctl]]
        require(r3_validate(foreign, msgs) == ['reject', 1, 'reference_signature'], 'foreign signature')
        cases += 4
        for _ in range(FLIPS_PER_KEY):
            bad = bytearray(ops[0])
            pos = rng.randrange(len(bad) * 8)
            bad[pos // 8] ^= 1 << (pos % 8)
            v = r3_validate([[sigs[0], bytes(bad), sc, ctl], honest[1]], msgs)
            require(v[0] == 'reject' and v[1] == 0, 'bit-flipped operand accepted at bit %d' % pos)
            flips_rejected += 1
            cases += 1
        if k % 16 == 15:
            log('A1: %d/%d keys done' % (k + 1, OFFLINE_KEYS), t0)
    return {'keys': OFFLINE_KEYS, 'r3_cases': cases, 'flips_rejected': flips_rejected,
            'operand_bytes_min': min(op_lens), 'operand_bytes_max': max(op_lens),
            'operand_bytes_median': sorted(op_lens)[len(op_lens) // 2], 'zero_ntt_slots_seen': zero_slots}


def core_try_block(rpc, miner, raw):
    try:
        return True, rpc.call('generateblock', miner, [raw])['hash']
    except RuntimeError as e:
        return False, str(e)[:240]


def a2_core(t0):
    signer, pk, h, E, ke = new_key()
    tp = taproot(ke)
    with tempfile.TemporaryDirectory() as work:
        with REG.node(Path(work) / 'stock') as rpc:
            rpc.call('createwallet', 'fixture')
            miner = rpc.call('getnewaddress', wallet=True)
            rpc.call('generatetoaddress', 104, miner)
            miner_spk = bytes.fromhex(rpc.call('getaddressinfo', miner, wallet=True)['scriptPubKey'])
            addr = rpc.call('decodescript', tp['spk'].hex())['address']
            outpoints = []
            for _ in range(2):
                txid = rpc.call('sendtoaddress', addr, SATS / 100_000_000, wallet=True)
                outs = rpc.call('decoderawtransaction', rpc.call('gettransaction', txid, wallet=True)['hex'])['vout']
                hits = [o['n'] for o in outs if o['scriptPubKey']['hex'] == tp['spk'].hex()]
                require(len(hits) == 1, 'funding output not unique')
                outpoints.append({'txid': txid, 'vout': hits[0]})
            rpc.call('generatetoaddress', 1, miner)
            for o in outpoints:
                coin = rpc.call('gettxout', o['txid'], o['vout'])
                require(coin and coin['scriptPubKey']['hex'] == tp['spk'].hex()
                        and round(coin['value'] * 100_000_000) == SATS, 'funding mismatch')
            log('A2: funded two 0xc4 outputs with the same K_E', t0)
            tx = tx_parts(outpoints, [(2 * SATS - FEE, miner_spk)])
            spks, amounts = [tp['spk']] * 2, [SATS] * 2
            msgs = [tap_sighash(tx, i, spks, amounts, tp['leaf_hash']) for i in range(2)]
            sigs = [signer.sign(m) for m in msgs]
            op0, z0 = make_operand(h, E, msgs[0], sigs[0])
            op1, _ = make_operand(h, E, msgs[1], sigs[1])
            sc, ctl = tp['script'], tp['control']
            honest_st = [[sigs[0], op0, sc, ctl], [sigs[1], b'', sc, ctl]]
            require(r3_validate(honest_st, msgs) == ['accept', None, None], 'pre-broadcast R3')
            honest = serialize(tx, honest_st)
            dec = rpc.call('decoderawtransaction', honest['raw'])
            require((dec['txid'], dec['hash'], dec['weight'], dec['size']) ==
                    (honest['txid'], honest['wtxid'], honest['weight'], honest['bytes']), 'Core serialization mismatch')
            require([v['txinwitness'] for v in dec['vin']] == honest['stack_hex'], 'Core witness decode mismatch')
            pol, = rpc.call('testmempoolaccept', [honest['raw']])
            reason = (pol.get('reject-reason', '') + ' ' + pol.get('reject-details', '')).strip()
            require(pol['allowed'] is False and ('taproot version' in reason.lower()
                    or 'upgradable_taproot' in reason.lower()), 'unexpected policy result: ' + json.dumps(pol))
            ok, hash_a = core_try_block(rpc, miner, honest['raw'])
            require(ok, 'stock Core refused the honest 0xc4 block: ' + str(hash_a))
            blk_a = rpc.call('getblock', hash_a, 2)
            require(len(blk_a['tx']) == 2, 'unexpected block contents')
            mtx = blk_a['tx'][1]
            require((mtx['txid'], mtx['hash'], mtx['weight']) == (honest['txid'], honest['wtxid'], honest['weight']),
                    'mined identity mismatch')
            read = [[bytes.fromhex(x) for x in v['txinwitness']] for v in mtx['vin']]
            require(read == honest_st, 'block witness readback mismatch')
            rtx = parts_from_block(mtx)
            rmsgs = [tap_sighash(rtx, i, spks, amounts, tp['leaf_hash']) for i in range(2)]
            require(rmsgs == msgs, 'sighash rebuilt from block data differs')
            v_a = r3_validate(read, rmsgs)
            require(v_a == ['accept', None, None], 'R3 rejected the mined honest block: ' + str(v_a))
            log('A2: honest disclosure+reference mined in %s' % hash_a[:16], t0)

            bad_op = bytearray(op0)
            bad_op[len(bad_op) // 2] ^= 0x10
            bad_st = [[sigs[0], bytes(bad_op), sc, ctl], honest_st[1]]
            require(FE1.verdict(ke, msgs[0], sigs[0], bytes(bad_op)) != 'accept', 'mutated operand must fail FE-1')
            bad = serialize(tx, bad_st)
            require(bad['txid'] == honest['txid'] and bad['wtxid'] != honest['wtxid'], 'malleation identity')
            rpc.call('invalidateblock', hash_a)
            ok_b, hash_b = core_try_block(rpc, miner, bad['raw'])
            require(ok_b, 'stock node should accept the unknown-leaf mutated spend: ' + str(hash_b))
            blk_b = rpc.call('getblock', hash_b, 2)
            read_b = [[bytes.fromhex(x) for x in v['txinwitness']] for v in blk_b['tx'][1]['vin']]
            v_b = r3_validate(read_b, msgs)
            require(v_b[0] == 'reject' and v_b[1] == 0 and v_b[2].startswith('fe1:'), 'FE-1 must reject block B')
            rpc.call('invalidateblock', hash_b)
            log('A3: stock node mined the mutated operand; FE-1 rejects it (%s)' % v_b[2], t0)

            ke2 = new_key()[4]
            flipped = bytes([ctl[0] ^ 1]) + ctl[1:]
            core_rejects = {}
            for name, st in (('control_parity_flipped', [[sigs[0], op0, sc, flipped], [sigs[1], b'', sc, flipped]]),
                             ('substituted_K_E', [[sigs[0], op0, leaf_script(ke2), ctl], [sigs[1], b'', sc, ctl]])):
                acc, msg = core_try_block(rpc, miner, serialize(tx, st)['raw'])
                require(not acc, 'stock Core accepted ' + name)
                core_rejects[name] = msg
            rpc.call('reconsiderblock', hash_a)
            require(rpc.call('getbestblockhash') == hash_a, 'honest block not restored')
            require(rpc.call('verifychain', 4, 1), 'verifychain failed')
            core = rpc.call('getnetworkinfo')['subversion']
    w0, w1 = honest['input_wu']
    require(w0 >= MIN_DISC_WU, 'disclosure input below the FE-1.5 minimum')
    return {'core': core, 'policy': 'regtest -acceptnonstdtxn=0', 'outpoints': outpoints,
            'txid': honest['txid'], 'wtxid_honest': honest['wtxid'], 'wtxid_mutated': bad['wtxid'],
            'tx_weight_wu': honest['weight'], 'tx_bytes': honest['bytes'],
            'disclosure_input_wu': w0, 'reference_input_wu': w1,
            'disclosure_charge_wu': w0, 'reference_charge_wu': max(w1, FLOOR_WU),
            'operand_bytes': len(op0), 'zero_ntt_slots': z0,
            'witness_bytes_saved_by_reference_vs_second_disclosure': len(item(op1)) - 1,
            'policy_reject': reason, 'block_honest': {'hash': hash_a, 'weight': blk_a['weight'], 'r3': v_a},
            'block_mutated_operand': {'hash': hash_b, 'stock_core_accepted': True, 'r3': v_b},
            'stock_core_rejects': core_rejects, 'restored_tip': hash_a}


def main():
    t0 = time.monotonic()
    require(hashlib.sha256(FE1_PATH.read_bytes()).hexdigest() == T1075_SHA, 'T1075 normative opening changed')
    a1 = a1_offline(t0)
    a2 = a2_core(t0)
    out = {'status': 'PASS',
           'rule': 'SIT-BIP-0304 R3-A: FE-1.7 leaf script, FE-1.8 witness, FE-1.9 BIP-341/342 sighash; frozen R3-F rules unchanged',
           'a1_offline': a1, 'a2_a4_core': a2,
           'pinned_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in (FE1_PATH, REG_PATH, Path(__file__).resolve())},
           'open_for_adoption': ['Red-Team B6 sign-off and veto withdrawal',
                                 'ARM64 r_FE below 1,483/K or R1.2 fallback exercised',
                                 'native (C++) R3 validator on the mined block bytes'],
           'elapsed_s': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True), flush=True)
    print('PASS: SIT-BIP-0304 R3-A; stock Core mined a %d WU 0xc4 disclosure+reference spend; R3 accepts it; mutated operand mined by stock node, rejected by FE-1'
          % a2['tx_weight_wu'], flush=True)


if __name__ == '__main__':
    main()
