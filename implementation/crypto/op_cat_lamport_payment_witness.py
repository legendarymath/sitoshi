"""Measure one synthetic OP_CAT Lamport script-path spend. Run with Python 3 and liboqs-python.

The Lamport key authorizes SHA256 of a 64-byte BIP340 signature. A final
CHECKSIG under the public generator binds that signature to the BIP341
script-path payment digest. The generator's scalar is public by design.
Only the Lamport openings supply signer authorization. All secrets here are
public deterministic test fixtures. No network, node wallet or real UTXO is used.
"""
import hashlib
import json
import struct

import oqs


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS_X = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
OP_IF, OP_ELSE, OP_ENDIF = 0x63, 0x67, 0x68
TO_ALT, FROM_ALT, DROP2, DROP, DUP, OVER, PICK = 0x6b, 0x6c, 0x6d, 0x75, 0x76, 0x78, 0x79
CAT, SIZE, EQUAL, EQUALVERIFY, INC, ADD, SHA256, CHECKSIG = 0x7e, 0x82, 0x87, 0x88, 0x8b, 0x93, 0xa8, 0xac
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)
SEQUENCE = bytes.fromhex('fdffffff')
PREV_VALUE = 200000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact(len(data)) + data


def word(x):
    return x.to_bytes(32, 'big')


def plus(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P)
    else:
        slope = (v - y) * pow((u - x) % P, -1, P)
    rx = (slope * slope - x - u) % P
    return rx, (slope * (x - rx) - y) % P


def mult(k):
    result = None
    base = G
    while k:
        if k & 1:
            result = plus(result, base)
        base = plus(base, base)
        k >>= 1
    return result


def challenge(r, digest):
    return int.from_bytes(tagged('BIP0340/challenge', r + word(G[0]) + digest), 'big') % N


def public_binding_signature(digest):
    # The binding signature is public and reproducible. Both its key and nonce are G.
    r = word(G[0])
    return r + word((1 + challenge(r, digest)) % N)


def verify_binding(pub, sig, digest):
    if pub != word(G[0]) or len(sig) != 64:
        return False
    r, s = int.from_bytes(sig[:32], 'big'), int.from_bytes(sig[32:], 'big')
    if r >= P or s >= N:
        return False
    point = mult((s - challenge(sig[:32], digest)) % N)
    return point is not None and point[1] % 2 == 0 and point[0] == r


def scriptnum(n):
    check(n >= 0, 'negative arithmetic input')
    if n == 0:
        return b''
    raw = n.to_bytes((n.bit_length() + 7) // 8, 'little')
    return raw + b'\x00' if raw[-1] & 128 else raw


def numeric(raw):
    n = int.from_bytes(raw, 'little')
    check(len(raw) <= 4 and raw == scriptnum(n), 'nonminimal or signed index')
    return n


def push(raw):
    if raw == b'\x81':
        return b'\x4f'
    if len(raw) == 1 and 1 <= raw[0] <= 16:
        return bytes([0x50 + raw[0]])
    check(len(raw) <= 75, 'unexpected script literal')
    return bytes([len(raw)]) + raw


def make_script(keys):
    # Move the openings so that bit zero is consumed first. Keep a byte lookup
    # table below the accumulating digest. OP_PICK maps a ScriptNum to an octet,
    # including 00 and 80, both of which need care in signed-magnitude Script.
    code = bytearray([TO_ALT] * 256)
    code.extend(bytes([SIZE]) + push(scriptnum(64)) + bytes([EQUALVERIFY]))
    for value in range(255, -1, -1):
        code.extend(push(bytes([value])))
    code.extend(push(b''))
    for offset in range(0, 256, 8):
        code.extend(push(b''))
        for zero, one in keys[offset:offset + 8]:
            code.extend([DUP, ADD, FROM_ALT, SHA256, DUP])
            code.extend(push(sha(one)))
            code.extend([EQUAL, OP_IF, DROP, INC, OP_ELSE])
            code.extend(push(sha(zero)))
            code.extend([EQUALVERIFY, OP_ENDIF])
        code.extend([INC, PICK, CAT])
    code.append(TO_ALT)
    code.extend([DROP2] * 128)
    code.extend([FROM_ALT, OVER, SHA256, EQUALVERIFY])
    code.extend(push(word(G[0])))
    code.append(CHECKSIG)
    return bytes(code)


def tapleaf(script):
    return tagged('TapLeaf', b'\xc0' + field(script))


def carrier(leaf):
    x = int.from_bytes(NUMS_X, 'big')
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    check(y*y % P == rhs, 'internal point')
    y = P - y if y & 1 else y
    tweak = int.from_bytes(tagged('TapTweak', NUMS_X + leaf), 'big')
    check(tweak < N, 'tweak range')
    output = plus((x, y), mult(tweak))
    check(output is not None, 'identity output')
    return b'\x51\x20' + word(output[0]), bytes([0xc0 | (output[1] & 1)]) + NUMS_X


def output_bytes(value, recipient):
    return struct.pack('<Q', value) + field(recipient)


def sighash(outpoint, prev_script, output, leaf):
    # One input, one output, SIGHASH_DEFAULT, script path, no annex or CODESEPARATOR.
    parts = [b'\x00\x00', VERSION, LOCKTIME, sha(outpoint),
             sha(struct.pack('<Q', PREV_VALUE)), sha(field(prev_script)), sha(SEQUENCE),
             sha(output), b'\x02', bytes(4), leaf, b'\x00', bytes.fromhex('ffffffff')]
    return tagged('TapSighash', b''.join(parts))


def execute(script, witness, digest):
    # Interpreter for exactly the positive-path fixture's opcode set. Unknown
    # executed instructions fail. OP_CAT has the proposed 520-byte result limit.
    stack, alt, branches = list(witness), [], []
    check(len(stack) <= 1000 and all(len(v) <= 520 for v in stack), 'initial stack')
    peak = len(stack)
    ip = cats = hashes = 0
    while ip < len(script):
        op = script[ip]
        ip += 1
        literal = None
        if op <= 75:
            literal = script[ip:ip + op]
            check(len(literal) == op, 'truncated literal')
            ip += op
        if op == OP_IF:
            check(not branches, 'unexpected nesting in fixture')
            flag = stack.pop()
            check(flag in (b'', b'\x01'), 'MINIMALIF')
            branches.append(bool(flag))
        elif op == OP_ELSE:
            branches[-1] = not branches[-1]
        elif op == OP_ENDIF:
            branches.pop()
        elif branches and not branches[-1]:
            continue
        elif literal is not None:
            stack.append(literal)
        elif op == 0x4f:
            stack.append(b'\x81')
        elif 0x51 <= op <= 0x60:
            stack.append(scriptnum(op - 0x50))
        elif op == TO_ALT:
            alt.append(stack.pop())
        elif op == FROM_ALT:
            stack.append(alt.pop())
        elif op == DROP2:
            stack.pop()
            stack.pop()
        elif op == DROP:
            stack.pop()
        elif op == DUP:
            stack.append(stack[-1])
        elif op == OVER:
            stack.append(stack[-2])
        elif op == PICK:
            depth = numeric(stack.pop())
            check(depth < len(stack), 'OP_PICK depth')
            stack.append(stack[-1 - depth])
        elif op == SIZE:
            stack.append(scriptnum(len(stack[-1])))
        elif op == CAT:
            right = stack.pop()
            joined = stack.pop() + right
            check(len(joined) <= 520, 'OP_CAT element bound')
            stack.append(joined)
            cats += 1
        elif op in (EQUAL, EQUALVERIFY):
            equal = stack.pop() == stack.pop()
            if op == EQUALVERIFY:
                check(equal, 'EQUALVERIFY')
            else:
                stack.append(scriptnum(int(equal)))
        elif op == INC:
            stack.append(scriptnum(numeric(stack.pop()) + 1))
        elif op == ADD:
            right = numeric(stack.pop())
            stack.append(scriptnum(numeric(stack.pop()) + right))
        elif op == SHA256:
            stack.append(sha(stack.pop()))
            hashes += 1
        elif op == CHECKSIG:
            pub = stack.pop()
            ok = verify_binding(pub, stack.pop(), digest)
            check(ok, 'CHECKSIG')
            stack.append(b'\x01')
        else:
            raise ValueError(f'unsupported opcode {op:02x}')
        peak = max(peak, len(stack) + len(alt))
        check(peak <= 1000, 'combined stack bound')
    check(not branches and not alt and stack == [b'\x01'], 'final stack')
    return {'peak_combined_stack_items': peak, 'executed_cat': cats, 'executed_sha256_opcodes': hashes}


def rejected_at(script, witness, digest, expected):
    try:
        execute(script, witness, digest)
    except ValueError as exc:
        check(str(exc) == expected, f'wrong rejection site: {exc}')
        return expected
    raise AssertionError('invalid fixture accepted')


def main():
    keys = [[sha(b'sitoshi/opcat/public-fixture/v1/' + struct.pack('<HB', i, bit))
             for bit in (0, 1)] for i in range(256)]
    script = make_script(keys)
    leaf = tapleaf(script)
    prev_script, control = carrier(leaf)
    outpoint = sha(b'sitoshi/opcat/synthetic-prevout/v1') + bytes(4)
    recipient = b'\x00\x14' + sha(b'recipient A')[:20]
    output = output_bytes(198000, recipient)
    digest = sighash(outpoint, prev_script, output, leaf)
    sig = public_binding_signature(digest)
    bits = [int(c) for byte in sha(sig) for c in f'{byte:08b}']
    openings = [pair[bit] for pair, bit in zip(keys, bits, strict=True)]
    arguments = [sig, *openings]
    execution = execute(script, arguments, digest)
    check(execution['executed_cat'] == 32 and execution['executed_sha256_opcodes'] == 257, 'opcode accounting')
    changed_amount = sighash(outpoint, prev_script, output_bytes(197999, recipient), leaf)
    changed_recipient = sighash(outpoint, prev_script, output_bytes(198000, b'\x00\x14' + sha(b'recipient B')[:20]), leaf)
    replacement = public_binding_signature(changed_recipient)
    check(verify_binding(word(G[0]), replacement, changed_recipient), 'replacement binding fixture')
    controls = {
        'amount_changed': rejected_at(script, arguments, changed_amount, 'CHECKSIG'),
        'recipient_changed': rejected_at(script, arguments, changed_recipient, 'CHECKSIG'),
        'new_public_signature_with_original_openings': rejected_at(script, [replacement, *openings], changed_recipient, 'EQUALVERIFY'),
        'damaged_opening': rejected_at(script, [sig, bytes(32), *openings[1:]], digest, 'EQUALVERIFY')}
    items = [*arguments, script, control]
    witness = compact(len(items)) + b''.join(field(item) for item in items)
    body = b'\x01' + outpoint + b'\x00' + SEQUENCE + b'\x01' + output
    stripped = VERSION + body + LOCKTIME
    full = VERSION + b'\x00\x01' + body + witness + LOCKTIME
    weight = 3 * len(stripped) + len(full)
    check(weight == 4 * len(stripped) + 2 + len(witness), 'transaction weight')
    scheme = 'SLH_DSA_PURE_SHA2_128S'
    available = oqs.get_enabled_sig_mechanisms()
    names = [name for name in available if name.upper().replace('-', '_') in
             (scheme, 'SLH_DSA_SHA2_128S', 'SLH_DSA_PURE_SHA2_128S_WITH_SHA2')]
    check(bool(names), 'stock pure SLH-DSA-SHA2-128s mechanism unavailable')
    with oqs.Signature(names[0]) as slh:
        pub = slh.generate_keypair()
        slh_sig = slh.sign(digest)
        check(slh.verify(digest, slh_sig, pub), 'stock SLH verification')
        check(not slh.verify(changed_recipient, slh_sig, pub), 'SLH recipient binding')
    print(json.dumps({'status': 'PASS', 'fixture_txid': sha(sha(stripped))[::-1].hex(),
        'fixture_wtxid': sha(sha(full))[::-1].hex(), 'sighash_hex': digest.hex(),
        'leaf_script_B': len(script), 'control_block_B': len(control), 'witness_item_count': len(items),
        'lamport_openings_payload_B': sum(map(len, openings)), 'binding_signature_B': len(sig),
        'serialized_witness_B': len(witness), 'stripped_tx_B': len(stripped), 'full_tx_B': len(full),
        'transaction_weight_WU': weight, 'execution': execution, 'negative_controls': controls,
        'stateless_comparator': {'oqs_name': names[0], 'public_key_B': len(pub), 'signature_B': len(slh_sig),
            'scope': 'Detached authorization on the identical digest. No SLH transaction envelope measured.'},
        'scope': 'One synthetic BIP341 script path in a restricted proposed-OP_CAT interpreter. The Taproot output has a key path. Bitcoin Core activation, a destination covenant, recovery, backup rollback, device RAM and quantum security level require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
