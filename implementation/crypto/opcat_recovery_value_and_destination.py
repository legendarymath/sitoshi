"""Measure two fixed-destination OP_CAT recovery leaves. All keys and coins are fixtures.

The two leaves form a real Taproot script tree for wire accounting. The interpreter
models activated CAT. This is neither a Bitcoin Core activation test nor a PQ-safe
Taproot funding scheme. A script-only carrier needs its own integration replay.
No hash preimage in this experiment authorizes a change of destination.
"""
import hashlib
import json
import statistics
import struct
import time


def sha(data):
    return hashlib.sha256(data).digest()


def tag_prefix(name):
    return sha(name.encode('ascii')) * 2


def tagged(name, data):
    return sha(tag_prefix(name) + data)


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def compact(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    return b'\xfe' + u32(value)


def field(data):
    return compact(len(data)) + data


P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def lift(x):
    if x >= P:
        return None
    a = (x**3 + 7) % P
    y = pow(a, (P + 1) // 4, P)
    if y * y % P != a:
        return None
    return x, y if y % 2 == 0 else P - y


G = lift(int.from_bytes(GX, 'big'))


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    z, w = b
    if x == z and (y + w) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if x == z else (w - y) * pow(z - x, -1, P)) % P
    t = (slope * slope - x - z) % P
    return t, (slope * (x - t) - y) % P


def mul(k, point):
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def schnorr(pub, sig, digest):
    if len(pub) != 32 or len(sig) != 64:
        return False
    point = lift(int.from_bytes(pub, 'big'))
    r, s = int.from_bytes(sig[:32], 'big'), int.from_bytes(sig[32:], 'big')
    if point is None or r >= P or s >= N:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + pub + digest), 'big') % N
    recovered = add(mul(s, G), mul((-e) % N, point))
    return recovered is not None and recovered[1] % 2 == 0 and recovered[0] == r


def internal_point():
    for index in range(1024):
        point = lift(int.from_bytes(sha(b'Sitoshi/CAT/test internal point' + u32(index)), 'big'))
        if point is not None:
            return point
    raise RuntimeError('fixture point search exhausted')


INTERNAL = internal_point()
TOALT, FROMALT, TWODUP, DUP, ROT, SWAP = 107, 108, 110, 118, 123, 124
CAT, SIZE, EQV, INC, WITHIN, SHA, CHECK, VERIFY = 126, 130, 136, 139, 165, 168, 172, 105


def op(*codes):
    return bytes(codes)


def number(n):
    if n == 0:
        return b''
    out = n.to_bytes((n.bit_length() + 7) // 8, 'little')
    return out + (b'\x00' if out[-1] & 128 else b'')


def push(data):
    if len(data) == 1 and 1 <= data[0] <= 16:
        return op(80 + data[0])
    if len(data) <= 75:
        return op(len(data)) + data
    if len(data) <= 255:
        return op(76, len(data)) + data
    raise ValueError('fixture push too large')


def size_is(n):
    return op(SIZE) + push(number(n)) + op(EQV)


def prepend(data):
    return push(data) + op(SWAP, CAT)


def script(mode, secret_hash, destination):
    # Witness from bottom up: challenge prefix, optional digit, tapleaf hash,
    # scripts/sequences hashes, version/locktime/prevouts hash, amount, secret.
    parts = [size_is(32), op(SHA), push(secret_hash), op(EQV), size_is(8), op(DUP),
             push(field(destination)), op(CAT, SHA, TOALT, SHA, SWAP), size_is(40),
             prepend(b'\x00\x00'), op(SWAP, CAT, SWAP), size_is(64), op(CAT, FROMALT, CAT),
             push(b'\x02' + u32(0)), op(CAT, SWAP), size_is(32), op(CAT),
             push(b'\x00' + u32(0xffffffff)), op(CAT), prepend(tag_prefix('TapSighash')),
             op(SHA), prepend(tag_prefix('BIP0340/challenge') + GX + GX), op(SHA)]
    if mode == 'fixed':
        parts += [op(SWAP), size_is(31), op(DUP), push(b'\x00'), op(CAT, ROT, EQV),
                  push(b'\x01'), op(CAT)]
    else:
        # Both the accepted digit and its successor have a one-byte positive ScriptNum.
        parts += [op(TOALT, SWAP), size_is(31), op(SWAP), size_is(1), op(DUP),
                  push(number(1)), push(number(127)), op(WITHIN, VERIFY, TWODUP, CAT, FROMALT, EQV, INC, CAT)]
    return b''.join(parts + [prepend(GX), push(GX), op(CHECK)])


def leaf_hash(code):
    return tagged('TapLeaf', b'\xc0' + field(code))


def enroll(secret, dest):
    scripts = {mode: script(mode, sha(secret), dest) for mode in ('fixed', 'range')}
    leaves = {mode: leaf_hash(code) for mode, code in scripts.items()}
    root = tagged('TapBranch', b''.join(sorted(leaves.values())))
    internal_x = INTERNAL[0].to_bytes(32, 'big')
    tweak = int.from_bytes(tagged('TapTweak', internal_x + root), 'big')
    assert tweak < N
    point = add(INTERNAL, mul(tweak, G))
    program = b'\x51\x20' + point[0].to_bytes(32, 'big')
    base = bytes([0xc0 | (point[1] & 1)]) + internal_x
    controls = {'fixed': base + leaves['range'], 'range': base + leaves['fixed']}
    return scripts, leaves, program, controls


class ScriptFailure(Exception):
    pass


def require(test):
    if not test:
        raise ScriptFailure()


def scriptnum(data):
    require(len(data) <= 4)
    if not data:
        return 0
    value = int.from_bytes(data, 'little')
    sign = 1 << (len(data) * 8 - 1)
    return -(value ^ sign) if value & sign else value


def execute(code, witness, digest):
    stack, alt = list(witness), []
    peak = max(map(len, stack))
    pc = 0
    try:
        require(peak <= 520)
        while pc < len(code):
            c = code[pc]
            pc += 1
            if c <= 76:
                if c == 76:
                    c = code[pc]
                    pc += 1
                require(pc + c <= len(code))
                stack.append(code[pc:pc+c])
                pc += c
            elif 81 <= c <= 96:
                stack.append(number(c - 80))
            elif c == TOALT:
                alt.append(stack.pop())
            elif c == FROMALT:
                stack.append(alt.pop())
            elif c == DUP:
                stack.append(stack[-1])
            elif c == TWODUP:
                require(len(stack) >= 2)
                stack.extend(stack[-2:])
            elif c == SWAP:
                stack[-1], stack[-2] = stack[-2], stack[-1]
            elif c == ROT:
                stack.append(stack.pop(-3))
            elif c == CAT:
                right = stack.pop()
                require(len(stack[-1]) + len(right) <= 520)
                stack[-1] += right
            elif c == SHA:
                stack[-1] = sha(stack[-1])
            elif c == SIZE:
                stack.append(number(len(stack[-1])))
            elif c == EQV:
                require(stack.pop() == stack.pop())
            elif c == WITHIN:
                hi, lo, x = (scriptnum(stack.pop()) for _ in range(3))
                stack.append(number(int(lo <= x < hi)))
            elif c == VERIFY:
                require(stack.pop() == b'\x01')
            elif c == INC:
                stack.append(number(scriptnum(stack.pop()) + 1))
            elif c == CHECK:
                pub, sig = stack.pop(), stack.pop()
                require(schnorr(pub, sig, digest))
                stack.append(b'\x01')
            else:
                raise AssertionError(f'unimplemented opcode {c}')
            if stack:
                peak = max(peak, len(stack[-1]))
        require(stack == [b'\x01'] and not alt)
    except (ScriptFailure, IndexError):
        return False, peak
    return True, peak


def output(value, dest):
    return u64(value) + field(dest)


def actual_message(ins, outs, leaf):
    # Independent transaction-side serializer. Input records carry outpoint,
    # previous output amount, previous script and sequence, in that order.
    vectors = [b''.join(i[0] for i in ins), b''.join(u64(i[1]) for i in ins),
               b''.join(field(i[2]) for i in ins), b''.join(u32(i[3]) for i in ins), b''.join(outs)]
    body = b'\x00' + u32(2) + u32(0) + b''.join(map(sha, vectors)) + b'\x02' + u32(0)
    return tagged('TapSighash', b'\x00' + body + leaf + b'\x00' + u32(0xffffffff))


def search(mode, outpoint, value, program, dest, leaf, secret):
    head = u32(2) + u32(0) + sha(outpoint)
    scripts_hash = sha(field(program))
    start = time.thread_time_ns()
    for trial in range(65536):
        seq = 0x80000000 + trial
        mid = scripts_hash + sha(u32(seq))
        ins = [(outpoint, value, program, seq)]
        outs = [output(value, dest)]
        msg = actual_message(ins, outs, leaf)
        challenge = tagged('BIP0340/challenge', GX + GX + msg)
        accepted = challenge[-1] == 0 if mode == 'fixed' else 1 <= challenge[-1] <= 126
        if accepted and int.from_bytes(challenge, 'big') + 1 < N:
            extra = [] if mode == 'fixed' else [challenge[-1:]]
            args = [challenge[:31]] + extra + [leaf, mid, head, u64(value), secret]
            return args, ins, outs, trial + 1, time.thread_time_ns() - start
    raise RuntimeError('sequence search exhausted')


def wire(ins, outs, items):
    assert len(ins) == 1
    outpoint, _, _, seq = ins[0]
    body = compact(1) + outpoint + field(b'') + u32(seq) + compact(len(outs)) + b''.join(outs)
    stripped = u32(2) + body + u32(0)
    witness = compact(len(items)) + b''.join(map(field, items))
    full = u32(2) + b'\x00\x01' + body + witness + u32(0)
    return len(stripped), len(witness), len(full), 3 * len(stripped) + len(full)


def exercise(index):
    secret = sha(b'recovery fixture' + u32(index))
    # Opaque 34-byte recipient program. Its spending policy is outside the test.
    dest = b'\x00\x20' + sha(b'destination fixture' + u32(index))
    outpoint = sha(b'funding fixture' + u32(index)) + u32(0)
    value = 200000 + index
    scripts, leaves, program, controls = enroll(secret, dest)
    rows = []
    for mode, code in scripts.items():
        leaf = leaves[mode]
        args, ins, outs, trials, ns = search(mode, outpoint, value, program, dest, leaf, secret)
        digest = actual_message(ins, outs, leaf)
        ok, peak = execute(code, args, digest)
        assert ok, (index, mode, 'valid spend')
        bad_dest = dest[:-1] + bytes([dest[-1] ^ 1])
        extra = (sha(b'other') + u32(1), 1, program, ins[0][3])
        other_amount = [(outpoint, value + 1, program, ins[0][3])]
        checks = {'destination': (ins, [output(value, bad_dest)]),
                  'fee': (ins, [output(value - 1, dest)]),
                  'split_output': (ins, [output(value - 1, dest), output(1, dest)]),
                  'second_input': (ins + [extra], outs), 'prevout_value': (other_amount, outs)}
        for name, (inputs, outputs) in checks.items():
            assert not execute(code, args, actual_message(inputs, outputs, leaf))[0], name
        # Rebuild every witness fragment from scratch for the redirected payment.
        # A verifier checking only a self-consistent signature would accept it.
        redirected, ri, ro, _, _ = search(mode, outpoint, value, program, bad_dest, leaf, secret)
        redirected_msg = actual_message(ri, ro, leaf)
        e = tagged('BIP0340/challenge', GX + GX + redirected_msg)
        control_sig = GX + (int.from_bytes(e, 'big') + 1).to_bytes(32, 'big')
        assert schnorr(GX, control_sig, redirected_msg)
        assert not execute(code, redirected, redirected_msg)[0]
        assert not execute(code, args[:-1] + [sha(secret)], digest)[0]
        stripped, wit, full, weight = wire(ins, outs, args + [code, controls[mode]])
        rows.append(dict(fixture=index, mode=mode, search_trials=trials, search_thread_ns=ns,
                         script_B=len(code), control_B=len(controls[mode]), peak_item_B=peak,
                         stripped_B=stripped, input_witness_B=wit, full_tx_B=full, weight_WU=weight))
    return rows


def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    rows = [row for index in range(32) for row in exercise(index)]
    summary = {}
    for mode in ('fixed', 'range'):
        selected = [r for r in rows if r['mode'] == mode]
        attempts = [r['search_trials'] for r in selected]
        summary[mode] = dict(mean_trials=statistics.mean(attempts), median_trials=statistics.median(attempts),
                             max_trials=max(attempts), total_search_thread_ns=sum(r['search_thread_ns'] for r in selected),
                             weight_WU=sorted({r['weight_WU'] for r in selected}))
    print(json.dumps(dict(status='PASS', rows=rows, summary=summary,
          scope='Deterministic test deposits. Python search CPU includes transaction serialization. Both leaves share a two-leaf Taproot wire fixture. Actual Taproot retains a key path, and deployed tapscript CAT semantics differ from the modeled activation. Zero-fee parent, package relay, recipient authorization, script-only carrier integration, and a native consensus replay require separate tests.')))


if __name__ == '__main__':
    main()
