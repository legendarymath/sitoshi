"""Complete synthetic BIP341 payments in a restricted BIP342 + OP_CAT interpreter.

The fixed public key and fixed nonce point both equal G. For a given sighash,
BIP340 therefore determines a unique valid signature scalar s. The hash chains
sign the digits of s. CHECKSIGVERIFY binds those exact digits to the payment.
The transparent test keys are public fixtures. Each leaf gets a distinct OTS
key and signs once. These plain SHA256 chains are experimental, not WOTS+.
"""
import hashlib
import json
import struct


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode())
    return sha(prefix + prefix + data)


def u32(x):
    return struct.pack('<I', x)


def u64(x):
    return struct.pack('<Q', x)


def cs(x):
    if x < 253:
        return bytes([x])
    if x <= 65535:
        return b'\xfd' + struct.pack('<H', x)
    return b'\xfe' + u32(x)


def var(data):
    return cs(len(data)) + data


P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
COUNT = 68


def scalar(data):
    return int.from_bytes(data, 'big')


def be32(x):
    return x.to_bytes(32, 'big')


def lift(xbytes):
    x = scalar(xbytes)
    y2 = (x**3 + 7) % P
    y = pow(y2, (P + 1) // 4, P)
    check(x < P and y*y % P == y2, 'invalid x coordinate')
    return x, P-y if y & 1 else y


G = lift(GX)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    z, w = b
    if x == z and (y + w) % P == 0:
        return None
    m = (3*x*x * pow(2*y, -1, P) if a == b else (w-y) * pow(z-x, -1, P)) % P
    t = (m*m - x - z) % P
    return t, (m*(x-t)-y) % P


def mul(k, point):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, point)
        point = add(point, point)
        k >>= 1
    return acc


def challenge(r, pub, msg):
    return scalar(tagged('BIP0340/challenge', r + pub + msg)) % N


def schnorr_ok(sig, pub, msg):
    if len(sig) != 64 or len(pub) != 32:
        return False
    r, s = sig[:32], scalar(sig[32:])
    if scalar(r) >= P or s >= N:
        return False
    e = challenge(r, pub, msg)
    point = add(mul(s, G), mul((-e) % N, lift(pub)))
    return point is not None and point[1] % 2 == 0 and point[0] == scalar(r)


def scriptnum(x):
    if not x:
        return b''
    n = abs(x)
    raw = bytearray(n.to_bytes((n.bit_length()+7)//8, 'little'))
    if raw[-1] & 128:
        raw.append(128 if x < 0 else 0)
    elif x < 0:
        raw[-1] |= 128
    return bytes(raw)


def number(raw):
    check(len(raw) <= 4, 'script number overflow')
    if not raw:
        return 0
    n = int.from_bytes(raw, 'little')
    if raw[-1] & 128:
        n = -(n ^ (128 << (8*(len(raw)-1))))
    check(scriptnum(n) == raw, 'nonminimal numeric operand')
    return n


OPS = dict(IF=0x63, ELSE=0x67, ENDIF=0x68, VERIFY=0x69, TOALT=0x6b,
           FROMALT=0x6c, DROP=0x75, DUP=0x76, NIP=0x77, OVER=0x78, PICK=0x79,
           SWAP=0x7c, CAT=0x7e, SIZE=0x82, EQUALVERIFY=0x88, NEGATE=0x8f,
           ADD=0x93, SUB=0x94, NUMEQUAL=0x9c, NUMEQUALVERIFY=0x9d, GT=0xa0,
           GE=0xa2, WITHIN=0xa5, SHA256=0xa8, CHECKSIGVERIFY=0xad)
NAMES = {value: name for name, value in OPS.items()}


def op(words):
    return bytes(OPS[w] for w in words.split())


def push(raw):
    check(0 < len(raw) <= 75, 'literal size')
    return bytes([len(raw)]) + raw


def num(x):
    if x == 0:
        return b'\x00'
    if 1 <= x <= 16:
        return bytes([0x50 + x])
    return push(scriptnum(x))


TIMES16 = op('DUP ADD') * 4
# Script numbers and unsigned single-byte strings differ at zero and from 128 up.
OCTET = (op('DUP') + num(0) + op('NUMEQUAL IF DROP') + push(b'\x00') + op('ELSE DUP')
         + num(128) + op('NUMEQUAL IF DROP') + push(b'\x80') + op('ELSE DUP')
         + num(128) + op('GT IF') + num(128) + op('SUB NEGATE ENDIF ENDIF ENDIF'))


def execute(script, initial, msg):
    stack, alt, branches = list(initial), [], []
    check(len(stack) <= 1000 and all(len(v) <= 520 for v in stack), 'initial stack')
    stats = dict(script_sha256_calls=0, script_sha256_compression_blocks=0,
                 cat_output_bytes=0, max_cat_bytes=0, peak_stack_items=len(stack), checksigs=0)
    pc = 0
    def take():
        check(bool(stack), 'stack underflow')
        return stack.pop()
    def integer():
        return number(take())
    while pc < len(script):
        code = script[pc]
        pc += 1
        literal = None
        if code <= 75:
            literal = script[pc:pc+code]
            check(len(literal) == code, 'truncated push')
            pc += code
        elif 0x51 <= code <= 0x60:
            literal = scriptnum(code-0x50)
        word = NAMES.get(code)
        if word == 'IF':
            cond = take() if all(branches) else b''
            check(cond in (b'', b'\x01'), 'MINIMALIF')
            branches.append(bool(cond))
        elif word == 'ELSE':
            check(bool(branches), 'unpaired ELSE')
            branches[-1] = not branches[-1]
        elif word == 'ENDIF':
            check(bool(branches), 'unpaired ENDIF')
            branches.pop()
        elif not all(branches):
            continue
        elif literal is not None:
            stack.append(literal)
        elif word == 'DUP':
            stack.append(stack[-1])
        elif word == 'DROP':
            take()
        elif word == 'SWAP':
            stack[-2], stack[-1] = stack[-1], stack[-2]
        elif word == 'NIP':
            del stack[-2]
        elif word == 'OVER':
            stack.append(stack[-2])
        elif word == 'PICK':
            depth = integer()
            check(0 <= depth < len(stack), 'PICK range')
            stack.append(stack[-1-depth])
        elif word == 'SIZE':
            stack.append(scriptnum(len(stack[-1])))
        elif word == 'TOALT':
            alt.append(take())
        elif word == 'FROMALT':
            check(bool(alt), 'altstack underflow')
            stack.append(alt.pop())
        elif word == 'NEGATE':
            stack.append(scriptnum(-integer()))
        elif word in ('ADD', 'SUB', 'NUMEQUAL', 'NUMEQUALVERIFY', 'GT', 'GE'):
            b, a = integer(), integer()
            if word == 'NUMEQUALVERIFY':
                check(a == b, 'numeric equality')
            else:
                value = {'ADD': a+b, 'SUB': a-b, 'NUMEQUAL': a == b, 'GT': a > b, 'GE': a >= b}[word]
                stack.append(scriptnum(int(value)))
        elif word == 'WITHIN':
            hi, lo, value = integer(), integer(), integer()
            stack.append(scriptnum(int(lo <= value < hi)))
        elif word == 'VERIFY':
            check(integer() != 0, 'VERIFY')
        elif word == 'EQUALVERIFY':
            check(take() == take(), 'byte equality')
        elif word == 'CAT':
            right, left = take(), take()
            raw = left + right
            check(len(raw) <= 520, 'CAT exceeds element limit')
            stats['cat_output_bytes'] += len(raw)
            stats['max_cat_bytes'] = max(stats['max_cat_bytes'], len(raw))
            stack.append(raw)
        elif word == 'SHA256':
            raw = take()
            stack.append(sha(raw))
            stats['script_sha256_calls'] += 1
            stats['script_sha256_compression_blocks'] += (len(raw)+9+63)//64
        elif word == 'CHECKSIGVERIFY':
            pub, sig = take(), take()
            check(schnorr_ok(sig, pub, msg), 'payment signature')
            stats['checksigs'] += 1
        else:
            raise ValueError(f'unsupported opcode {code}')
        count = len(stack) + len(alt)
        check(count <= 1000, 'stack item limit')
        stats['peak_stack_items'] = max(count, stats['peak_stack_items'])
    check(not branches and not alt, 'unfinished interpreter state')
    return stack, stats


def chain(raw, count):
    for _ in range(count):
        raw = sha(raw)
    return raw


def cat_tree(parts):
    if len(parts) == 1:
        return parts[0]
    k = len(parts)//2
    return cat_tree(parts[:k]) + cat_tree(parts[k:]) + op('CAT')


def build_script(mode, endpoints):
    script = bytearray(push(GX))
    # The immutable witness pairs sit below the signature prefix. Each pair
    # holds an opening and its digit, with digit zero's position nearest the top.
    for i in range(0, 64, 2):
        script += num(2*i+1) + op('PICK') + TIMES16
        script += num(2*(i+1)+2) + op('PICK ADD') + OCTET + op('CAT')
    script += push(GX) + op('CHECKSIGVERIFY') + num(0)
    for i in range(64):
        script += num(2*i+1) + op('PICK ADD')
    script += num(0)
    for i in range(64, COUNT):
        script += TIMES16 + num(2*i+2) + op('PICK ADD')
    script += op('ADD') + num(64*15) + op('NUMEQUALVERIFY')
    for endpoint in endpoints:
        script += op('DUP') + num(0) + num(16) + op('WITHIN VERIFY')
        script += num(15) + op('SWAP SUB SWAP')
        for k in (8, 4, 2, 1):
            script += op('OVER') + num(k) + op('GE IF') + op('SHA256')*k
            script += op('SWAP') + num(k) + op('SUB SWAP ENDIF')
        script += op('NIP')
        if mode == 'literal':
            script += push(endpoint) + op('EQUALVERIFY')
        elif mode == 'width':
            script += op('SIZE') + num(32) + op('NUMEQUALVERIFY TOALT')
        else:
            script += op('SHA256 TOALT')
    if mode != 'literal':
        ordered = list(reversed(endpoints))
        if mode == 'sealed':
            ordered = [sha(x) for x in ordered]
        chunks = [ordered[i:i+16] for i in range(0, COUNT, 16)]
        root = sha(b''.join(sha(b''.join(group)) for group in chunks))
        leaves = [cat_tree([op('FROMALT')]*len(group))+op('SHA256') for group in chunks]
        script += cat_tree(leaves) + op('SHA256') + push(root) + op('EQUALVERIFY')
    return bytes(script + num(1))


OUTPOINT = sha(b'Sitoshi synthetic previous transaction') + u32(0)
SEQUENCE = u32(0xfffffffe)
AMOUNT = 100000
RECIPIENT = b'\x51\x20' + INTERNAL


def output(amount, recipient):
    return u64(amount) + var(recipient)


def sighash(prev_script, leaf, paid, recipient):
    common = (b'\x00' + u32(2) + u32(0) + sha(OUTPOINT) + sha(u64(AMOUNT))
              + sha(var(prev_script)) + sha(SEQUENCE) + sha(output(paid, recipient))
              + b'\x02' + u32(0))
    return tagged('TapSighash', b'\x00' + common + leaf + b'\x00' + u32(0xffffffff))


def fixture(mode):
    secrets = [sha(b'public test fixture/' + mode.encode() + u32(i)) for i in range(COUNT)]
    endpoints = [chain(x, 15) for x in secrets]
    script = build_script(mode, endpoints)
    leaf = tagged('TapLeaf', b'\xc0' + var(script))
    tweak = scalar(tagged('TapTweak', INTERNAL + leaf))
    check(tweak < N, 'invalid tweak')
    q = add(lift(INTERNAL), mul(tweak, G))
    check(q is not None, 'invalid output key')
    prev_script = b'\x51\x20' + be32(q[0])
    control = bytes([0xc0 | (q[1] & 1)]) + INTERNAL
    paid = 99500
    msg = sighash(prev_script, leaf, paid, RECIPIENT)
    signed = be32((1 + challenge(GX, GX, msg)) % N)
    digits = [int(c, 16) for c in signed.hex()]
    digits += [int(c, 16) for c in format(64*15-sum(digits), '04x')]
    args = []
    for i in reversed(range(COUNT)):
        args.extend((chain(secrets[i], digits[i]), scriptnum(digits[i])))
    stack, stats = execute(script, args, msg)
    check(stack == [b'\x01'] and stats['checksigs'] == 1, 'payment authorization')
    chain_calls = sum(15-d for d in digits)
    expected_extra = {'literal': 0, 'width': 6, 'sealed': COUNT+6}[mode]
    check(stats['script_sha256_calls'] == chain_calls+expected_extra, 'hash accounting')
    def reject(items, digest, expected):
        try:
            execute(script, items, digest)
        except ValueError as exc:
            check(str(exc) == expected, f'unexpected rejection: {exc}')
            return
        raise ValueError('accepted changed fixture')
    reject(args, sighash(prev_script, leaf, paid-1, RECIPIENT), 'payment signature')
    reject(args, sighash(prev_script, leaf, paid, b'\x51\x20'+GX), 'payment signature')
    changed = args.copy()
    changed[-2] = bytes([changed[-2][0] ^ 1]) + changed[-2][1:]
    reject(changed, msg, 'byte equality')
    bad_checksum = args.copy()
    bad_checksum[-1-2*67] = scriptnum((digits[67]+1) % 16)
    reject(bad_checksum, msg, 'numeric equality')
    items = args + [script, control]
    witness = cs(len(items)) + b''.join(var(x) for x in items)
    io = b'\x01' + OUTPOINT + var(b'') + SEQUENCE + b'\x01' + output(paid, RECIPIENT)
    base = u32(2) + io + u32(0)
    wire = u32(2) + b'\x00\x01' + io + witness + u32(0)
    weight = 3*len(base) + len(wire)
    check(weight == 4*len(base)+2+len(witness), 'BIP141 weight')
    return dict(mode=mode, script_B=len(script), stripped_B=len(base),
                input_witness_B=len(witness), marker_flag_B=2, total_B=len(wire), weight_WU=weight,
                witness_items=len(items), chain_sha256_calls=chain_calls,
                endpoint_sha256_calls=expected_extra, tx_sha256=sha(wire).hex(), **stats)


def main():
    for value in range(256):
        stack, _ = execute(OCTET, [scriptnum(value)], bytes(32))
        check(stack == [bytes([value])], 'octet reconstruction')
    rows = [fixture(mode) for mode in ('literal', 'width', 'sealed')]
    literal, width, sealed = rows
    check(literal['weight_WU'] > width['weight_WU'] > sealed['weight_WU'], 'weight ordering')
    check(width['script_B']-sealed['script_B'] == 3*COUNT, 'width-to-seal script delta')
    for row in rows:
        row['script_B_saved_vs_literal'] = literal['script_B'] - row['script_B']
        row['weight_WU_saved_vs_literal'] = literal['weight_WU'] - row['weight_WU']
    print(json.dumps(dict(status='PASS', rows=rows, octets_checked=256,
          scope='One synthetic BIP341 script-path input under experimental OP_CAT semantics. Different leaves require different signed scalars. Zero digits use empty witness items. SHA256 counters cover explicit script opcodes. The P2TR key path, wallet state, native CPU and relay policy are outside this measurement.'), sort_keys=True))


if __name__ == '__main__':
    main()
