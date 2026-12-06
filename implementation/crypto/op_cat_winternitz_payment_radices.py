"""Measure a proposed-OP_CAT script path on synthetic, publicly reproducible keys.

Each message byte authenticates 8/b base-2**b digits, MSB first. For digit d,
reveal H**(w-1-d)(secret). The script hashes d times to the committed endpoint.
Append uint16be(32*255 - sum(message bytes)) before encoding. Moving every
opening forward can only decrease each represented digit. Any strict decrease
in a message digit decreases the byte sum, so the required checksum increases.
That requires an increase in at least one checksum digit. This is the ordering
argument only. No concrete multi-target hash-security estimate is claimed.

The 32 message bytes are s in a fixed-R, public-key-G BIP340 signature. Both
public scalars used to construct that binding signature equal one. Only the
hash chains supply private authorization. All test secrets here are public.
"""
import hashlib
import json
import statistics
import time

import oqs


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def little(n, size):
    return n.to_bytes(size, 'little')


def big(n):
    return n.to_bytes(32, 'big')


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + little(n, 2)
    return b'\xfe' + little(n, 4)


def vector(data):
    return compact(len(data)) + data


FIELD = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')


def lift(raw):
    x = int.from_bytes(raw, 'big')
    y = pow((x*x*x + 7) % FIELD, (FIELD+1)//4, FIELD)
    require(x < FIELD and (y*y-x*x*x-7) % FIELD == 0, 'invalid x-only key')
    return x, FIELD-y if y & 1 else y


G = lift(GX)


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y+v) % FIELD == 0:
        return None
    if a == b:
        slope = 3*x*x * pow(2*y, -1, FIELD) % FIELD
    else:
        slope = (v-y) * pow(u-x, -1, FIELD) % FIELD
    z = (slope*slope-x-u) % FIELD
    return z, (slope*(x-z)-y) % FIELD


def times_g(n):
    acc, step = None, G
    while n:
        if n & 1:
            acc = point_add(acc, step)
        step = point_add(step, step)
        n >>= 1
    return acc


def challenge(r, pk, digest):
    return int.from_bytes(tagged('BIP0340/challenge', r+pk+digest), 'big') % ORDER


def verify_binding(sig, pk, digest):
    if len(sig) != 64 or sig[:32] != GX or pk != GX:
        return False
    s = int.from_bytes(sig[32:], 'big')
    return s < ORDER and times_g(s) == point_add(G, times_g(challenge(sig[:32], pk, digest)))


def output_point(internal, leaf):
    tweak = int.from_bytes(tagged('TapTweak', internal+leaf), 'big')
    require(tweak < ORDER, 'tap tweak range')
    point = point_add(lift(internal), times_g(tweak))
    require(point is not None, 'tap tweak infinity')
    return point


def scriptnum(n):
    if not n:
        return b''
    raw = bytearray(abs(n).to_bytes((abs(n).bit_length()+7)//8, 'little'))
    if raw[-1] & 128:
        raw.append(128 if n < 0 else 0)
    elif n < 0:
        raw[-1] |= 128
    return bytes(raw)


def number(raw):
    require(len(raw) <= 4, 'script number width')
    if not raw:
        return 0
    value = int.from_bytes(raw, 'little')
    if raw[-1] & 128:
        value = -(value ^ (128 << (8*(len(raw)-1))))
    require(scriptnum(value) == raw, 'nonminimal script number')
    return value


def push(raw):
    if not raw:
        return b'\x00'
    if raw == b'\x81':
        return b'\x4f'
    if len(raw) == 1 and 1 <= raw[0] <= 16:
        return bytes([80+raw[0]])
    require(len(raw) <= 75, 'direct push width')
    return bytes([len(raw)]) + raw


def const(n):
    return push(scriptnum(n))


IF, ELSE, ENDIF = 0x63, 0x67, 0x68
TOALT, FROMALT, DROP, DUP, OVER, ROT, SWAP = 0x6b, 0x6c, 0x75, 0x76, 0x78, 0x7b, 0x7c
CAT, SIZE, EQUAL, EQV = 0x7e, 0x82, 0x87, 0x88
NEG, ADD, SUB, NUMEQV, LT, GE, SHA, CHECK = 0x8f, 0x93, 0x94, 0x9d, 0x9f, 0xa2, 0xa8, 0xac


def ops(*values):
    return bytes(values)


# A wire byte is not a Script number. Handle both encodings of zero before
# invoking arithmetic. Ordinary negative Script numbers encode bytes 129..255.
BYTE_NUMBER = (ops(SIZE)+const(1)+ops(EQV, DUP)+push(b'\x00')+ops(EQUAL, IF, DROP)+const(0)
               +ops(ELSE, DUP)+push(b'\x80')+ops(EQUAL, IF, DROP)+const(128)
               +ops(ELSE, DUP)+const(0)+ops(LT, IF, NEG)+const(128)+ops(ADD, ENDIF, ENDIF, ENDIF))


def hashes(value, count):
    for _ in range(count):
        value = sha(value)
    return value


def secret(bits, index):
    return tagged('Sitoshi/survey/chain-fixture', bytes([bits])+little(index, 4))


def leaf_script(bits):
    groups = 8//bits
    limit = (1 << bits)-1
    out = bytearray(ops(TOALT) * (34*(1+groups)) + push(GX) + const(0))
    for i in range(34):
        out.extend(ops(FROMALT))
        if i < 32:
            # [signature, sum, byte] -> [signature||byte, sum, byte]
            out.extend(ops(ROT, OVER, CAT, ROT, ROT))
        out.extend(BYTE_NUMBER + ops(DUP))
        if i == 32:
            out.extend(ops(DUP, ADD)*8)
        out.extend(ops(ROT, ADD, SWAP))
        for j in range(groups):
            out.extend(ops(FROMALT, SIZE)+const(32)+ops(EQV, SWAP))
            for bit in range(7-j*bits, 7-(j+1)*bits, -1):
                threshold = const(1 << bit)
                out.extend(ops(DUP)+threshold+ops(GE, IF)+threshold+ops(SUB, SWAP))
                out.extend(ops(SHA)*(1 << (bit % bits)))
                out.extend(ops(SWAP, ENDIF))
            endpoint = hashes(secret(bits, i*groups+j), limit)
            out.extend(ops(SWAP)+push(endpoint)+ops(EQV))
        out.extend(const(0)+ops(NUMEQV))
    out.extend(const(8160)+ops(NUMEQV)+push(GX)+ops(CHECK))
    return bytes(out)


def arguments(bits, scalar, checksum=None):
    groups = 8//bits
    limit = (1 << bits)-1
    if checksum is None:
        checksum = 8160-sum(scalar)
    items = []
    for i, value in enumerate(scalar+checksum.to_bytes(2, 'big')):
        items.append(bytes([value]))
        for j in range(groups):
            digit = (value >> (8-(j+1)*bits)) & limit
            items.append(hashes(secret(bits, i*groups+j), limit-digit))
    return items


def execute(script, args, digest):
    stack, alt, active = list(args), [], []
    require(len(stack) <= 1000 and all(len(x) <= 520 for x in stack), 'initial limits')
    peak, calls, pos = len(stack), 0, 0
    while pos < len(script):
        op = script[pos]
        pos += 1
        data = None
        if op <= 75:
            require(pos+op <= len(script), 'truncated push')
            data = script[pos:pos+op]
            pos += op
        if op == IF:
            if all(active):
                cond = stack.pop()
                require(cond in (b'', b'\x01'), 'MINIMALIF')
                active.append(bool(cond))
            else:
                active.append(False)
            continue
        if op == ELSE:
            require(bool(active), 'unmatched ELSE')
            active[-1] = not active[-1]
            continue
        if op == ENDIF:
            require(bool(active), 'unmatched ENDIF')
            active.pop()
            continue
        if not all(active):
            continue
        if data is not None:
            stack.append(data)
        elif op == 79 or 81 <= op <= 96:
            stack.append(scriptnum(-1 if op == 79 else op-80))
        elif op == TOALT:
            alt.append(stack.pop())
        elif op == FROMALT:
            stack.append(alt.pop())
        elif op == DROP:
            stack.pop()
        elif op == DUP:
            stack.append(stack[-1])
        elif op == OVER:
            stack.append(stack[-2])
        elif op == ROT:
            stack.append(stack.pop(-3))
        elif op == SWAP:
            stack[-1], stack[-2] = stack[-2], stack[-1]
        elif op == SIZE:
            stack.append(scriptnum(len(stack[-1])))
        elif op == CAT:
            b = stack.pop()
            stack[-1] += b
            require(len(stack[-1]) <= 520, 'CAT size')
        elif op in (EQUAL, EQV):
            equal = stack.pop() == stack.pop()
            if op == EQV:
                require(equal, 'EQUALVERIFY')
            else:
                stack.append(scriptnum(int(equal)))
        elif op == NEG:
            stack.append(scriptnum(-number(stack.pop())))
        elif op in (ADD, SUB, LT, GE, NUMEQV):
            b, a = number(stack.pop()), number(stack.pop())
            if op == NUMEQV:
                require(a == b, 'NUMEQUALVERIFY')
            else:
                value = {ADD: a+b, SUB: a-b, LT: int(a<b), GE: int(a>=b)}[op]
                stack.append(scriptnum(value))
        elif op == SHA:
            stack[-1] = sha(stack[-1])
            calls += 1
        elif op == CHECK:
            pk, sig = stack.pop(), stack.pop()
            require(verify_binding(sig, pk, digest), 'CHECKSIG')
            stack.append(b'\x01')
        else:
            raise ValueError(f'unimplemented opcode {op:#x}')
        peak = max(peak, len(stack)+len(alt))
        require(peak <= 1000, 'stack item limit')
    require(not active and not alt, 'unbalanced program')
    return stack, calls, peak


VERSION, LOCK = little(2, 4), little(0, 4)
SEQ = little(0xfffffffd, 4)
PREV_VALUE = little(100000, 8)
DEST = b'\x00\x14'+sha(b'winternitz study recipient')[:20]


def tx_fields(prev, spk, leaf, amount, destination):
    output = little(amount, 8)+vector(destination)
    body = b'\x01'+prev+b'\x00'+SEQ+b'\x01'+output
    message = (b'\x00'+VERSION+LOCK+sha(prev)+sha(PREV_VALUE)+sha(vector(spk))+sha(SEQ)
               +sha(output)+b'\x02'+little(0, 4)+leaf+b'\x00'+little(0xffffffff, 4))
    return body, tagged('TapSighash', b'\x00'+message)


def must_reject(script, args, digest, expected):
    try:
        execute(script, args, digest)
    except ValueError as exc:
        require(str(exc) == expected, f'expected {expected}, got {exc}')
        return str(exc)
    raise AssertionError('negative control accepted')


def payment(bits):
    script = leaf_script(bits)
    leaf = tagged('TapLeaf', b'\xc0'+vector(script))
    qx, qy = output_point(INTERNAL, leaf)
    spk = b'\x51\x20'+big(qx)
    control = bytes([0xc0 | (qy & 1)])+INTERNAL
    prev = sha(b'synthetic prevout'+spk)+little(0, 4)
    body, digest = tx_fields(prev, spk, leaf, 99000, DEST)
    scalar = big((1+challenge(GX, GX, digest)) % ORDER)
    args = arguments(bits, scalar)
    items = args+[script, control]
    witness = compact(len(items))+b''.join(vector(item) for item in items)
    stripped = VERSION+body+LOCK
    full = VERSION+b'\x00\x01'+body+witness+LOCK
    read_leaf = tagged('TapLeaf', bytes([items[-1][0] & 0xfe])+vector(items[-2]))
    x, y = output_point(items[-1][1:], read_leaf)
    require((y & 1) == (items[-1][0] & 1) and spk == b'\x51\x20'+big(x), 'control block')
    stack, calls, peak = execute(script, args, digest)
    require(stack == [b'\x01'], 'clean stack')
    payload = scalar+(8160-sum(scalar)).to_bytes(2, 'big')
    mask = (1 << bits)-1
    expected_calls = sum((byte >> shift) & mask for byte in payload for shift in range(0, 8, bits))
    require(calls == expected_calls, 'executed hash count')
    damaged = list(args)
    damaged[1] = bytes([damaged[1][0] ^ 1])+damaged[1][1:]
    wrong_checksum = arguments(bits, scalar, (8160-sum(scalar)) ^ 1)
    controls = {
        'changed_amount': must_reject(script, args, tx_fields(prev, spk, leaf, 98999, DEST)[1], 'CHECKSIG'),
        'changed_recipient': must_reject(script, args, tx_fields(prev, spk, leaf, 99000, DEST[:-1]+bytes([DEST[-1]^1]))[1], 'CHECKSIG'),
        'damaged_opening': must_reject(script, damaged, digest, 'EQUALVERIFY'),
        'valid_chains_wrong_checksum': must_reject(script, wrong_checksum, digest, 'NUMEQUALVERIFY')}
    row = {'radix': 1 << bits, 'openings': 34*(8//bits), 'chain_opening_payload_B': 32*34*(8//bits),
           'script_B': len(script), 'control_block_B': len(control), 'serialized_witness_B': len(witness),
           'witness_B_saved_vs_T2121': 29572-len(witness), 'stripped_tx_B': len(stripped), 'full_tx_B': len(full),
           'weight_WU': 3*len(stripped)+len(full), 'script_SHA256_executed': calls,
           'script_SHA256_static_upper_bound': 34*(8//bits)*mask, 'peak_combined_stack_items': peak,
           'wtxid': sha(sha(full))[::-1].hex(), 'controls': controls}
    return row, digest


def detached_checks(digest):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    rows = []
    for aliases in [('ML-DSA-44',), ('Falcon-padded-512',), ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')]:
        name = next((a for a in aliases if a in enabled), None)
        require(name is not None, f'missing liboqs mechanism {aliases}')
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            signature = signer.sign(digest)
            require(not signer.verify(sha(digest), signature, pk), 'detached digest binding')
            samples = []
            for _ in range(9):
                start = time.thread_time_ns()
                valid = signer.verify(digest, signature, pk)
                elapsed = time.thread_time_ns()-start
                require(valid, 'detached verification')
                samples.append(elapsed)
            rows.append({'liboqs_name': name, 'pk_B': len(pk), 'sig_B': len(signature),
                         'median_python_wrapped_thread_cpu_us': statistics.median(samples)/1000})
    return rows


def main():
    for i in range(256):
        stack, _, _ = execute(BYTE_NUMBER, [bytes([i])], b'')
        require(stack == [scriptnum(i)], f'unsigned byte {i}')
    rows = []
    reference = None
    for bits in (2, 4, 8):
        row, digest = payment(bits)
        rows.append(row)
        if bits == 4:
            reference = detached_checks(digest)
    best = min(rows, key=lambda row: row['serialized_witness_B'])
    print(json.dumps({'status': 'PASS', 'payment_rows': rows, 'smallest_measured_radix': best['radix'],
                      'detached_comparators_on_radix16_digest': reference,
                      'scope': 'Synthetic one-input script paths in a restricted interpreter with proposed OP_CAT semantics. Each radix changes the leaf and sighash. Timings cover nine repeated detached liboqs checks on one fixture per scheme. Hardware signing, rollback-safe recovery, a quantum-safe output path and deployment remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
