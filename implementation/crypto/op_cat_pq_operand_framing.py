"""Measure proposed OP_CAT framing for enrolled PQ keys and signatures.

The interpreter models only the opcodes used by the fragments below. Every
initial element, pushed element and CAT result is subject to a 520-byte limit.
The key fragments consume their arguments and leave an empty stack. They are
components for measuring key commitment checks, never standalone funding scripts.
The liboqs verifier is a host control. No Bitcoin opcode calls that verifier.
"""

import hashlib
import json

import oqs


LIMIT = 520
SWAP, CAT, EQUALVERIFY, SHA256 = 0x7C, 0x7E, 0x88, 0xA8
MESSAGE = b'Sitoshi public OP_CAT framing fixture'


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def digest(data):
    return hashlib.sha256(data).digest()


def chunks(data, width):
    return [data[i:i + width] for i in range(0, len(data), width)]


def compact_size_len(value):
    if value < 253:
        return 1
    if value <= 0xffff:
        return 3
    if value <= 0xffffffff:
        return 5
    return 9


class WidthError(ValueError):
    def __init__(self, size):
        self.size = size
        super().__init__(f'element requires {size} bytes')


class CommitmentMismatch(ValueError):
    pass


def execute(script, parts):
    stack = []
    peak = 0
    hashed = 0

    def push(value):
        nonlocal peak
        if len(value) > LIMIT:
            raise WidthError(len(value))
        peak = max(peak, len(value))
        stack.append(value)

    for part in reversed(parts):
        push(part)
    pc = 0
    while pc < len(script):
        op = script[pc]
        pc += 1
        if op == 32:
            require(pc + 32 <= len(script), 'truncated digest push')
            push(script[pc:pc + 32])
            pc += 32
        elif op == SWAP:
            stack[-2], stack[-1] = stack[-1], stack[-2]
        elif op == CAT:
            right = stack.pop()
            left = stack.pop()
            push(left + right)
        elif op == SHA256:
            item = stack.pop()
            hashed += len(item)
            push(digest(item))
        elif op == EQUALVERIFY:
            expected = stack.pop()
            if stack.pop() != expected:
                raise CommitmentMismatch('digest differs from enrollment')
        else:
            raise ValueError(f'unsupported fixture opcode {op:#x}')
    return stack, {'peak_element_B': peak, 'sha256_input_B': hashed}


def reassembly(data):
    parts = chunks(data, LIMIT)
    script = bytes([SWAP, CAT]) * (len(parts) - 1)
    try:
        stack, _ = execute(script, parts)
    except WidthError as error:
        require(len(data) > LIMIT, 'rejected an in-range operand')
        return {'accepted': False, 'first_rejected_element_B': error.size}
    require(stack == [data] and len(data) <= LIMIT, 'incorrect reassembly')
    return {'accepted': True, 'final_element_B': len(data)}


def check_key_fragments(public_key, backend):
    parts = chunks(public_key, LIMIT)
    separate = b''.join(bytes([SHA256, 32]) + digest(p) + bytes([EQUALVERIFY]) for p in parts)
    # Leave space for the preceding 32-byte digest in every CAT result.
    chain_parts = chunks(public_key, LIMIT - 32)
    initial = digest(b'Sitoshi/framing/v1\x00' + backend.encode('ascii') + b'\x00' + len(public_key).to_bytes(4, 'big'))
    root = initial
    for part in chain_parts:
        root = digest(root + part)
    chain = bytes([32]) + initial + bytes([SWAP, CAT, SHA256]) * len(chain_parts) + bytes([32]) + root + bytes([EQUALVERIFY])
    result = {}
    for name, script, args in [('per_chunk_sha256', separate, parts), ('op_cat_hash_chain', chain, chain_parts)]:
        stack, stats = execute(script, args)
        require(stack == [], f'{name} did not consume exactly the supplied chunks')
        for index, original in enumerate(args):
            changed = args.copy()
            changed[index] = bytes([original[0] ^ 1]) + original[1:]
            try:
                execute(script, changed)
            except CommitmentMismatch:
                continue
            raise RuntimeError(f'{name} accepted a changed chunk at {index}')
        result[name] = {
            'chunks': len(args), 'fragment_script_B': len(script),
            'argument_vector_B': compact_size_len(len(args)) + sum(compact_size_len(len(p)) + len(p) for p in args),
            'single_chunk_changes_rejected': len(args), **stats,
        }
    return result


def pick_backend(enabled, names):
    def normalize(name):
        return ''.join(c.lower() for c in name if c.isalnum())
    by_name = {normalize(name): name for name in enabled}
    for candidate in names:
        if normalize(candidate) in by_name:
            return by_name[normalize(candidate)]
    raise RuntimeError(f'no supported backend among {names}; enabled={sorted(enabled)}')


def main():
    # Exercise the exact CAT boundary with two legal input elements in each case.
    op = bytes([SWAP, CAT])
    left = b'L' * 260
    right = b'R' * 260
    require(execute(op, [left, right])[0] == [left + right], '520 B CAT boundary')
    try:
        execute(op, [left, right + b'R'])
    except WidthError as error:
        require(error.size == 521, 'unexpected boundary failure')
    else:
        raise RuntimeError('521 B CAT accepted')

    profiles = [
        (['ML-DSA-44'], 1312, 2420),
        (['Falcon-padded-512'], 897, 666),
        (['SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], 32, 7856),
    ]
    enabled = oqs.get_enabled_sig_mechanisms()
    rows = []
    for names, expected_pk, expected_sig in profiles:
        backend = pick_backend(enabled, names)
        with oqs.Signature(backend) as signer:
            public_key = signer.generate_keypair()
            signature = signer.sign(MESSAGE)
            require(signer.verify(MESSAGE, signature, public_key), f'{backend} host control')
            require(not signer.verify(MESSAGE + b'!', signature, public_key), f'{backend} wrong-message control')
        require((len(public_key), len(signature)) == (expected_pk, expected_sig), f'{backend} unexpected encoding widths')
        pk_result = reassembly(public_key)
        sig_result = reassembly(signature)
        require(pk_result['accepted'] == (len(public_key) <= LIMIT), 'wrong public-key framing result')
        require(not sig_result['accepted'], 'unexpected single-operand signature fit')
        rows.append({
            'backend': backend, 'public_key_B': len(public_key), 'signature_B': len(signature),
            'host_valid_signature': True, 'host_wrong_message_rejected': True,
            'raw_key_reassembly': pk_result, 'raw_signature_reassembly': sig_result,
            'enrolled_key_commitment_fragments': check_key_fragments(public_key, backend),
        })
    print(json.dumps({
        'cat_boundary_B': {'accepted': 520, 'rejected': 521}, 'profiles': rows,
        'byte_scope': 'Argument vector includes its CompactSize count and each item length. Script bytes are raw fragment bytes. Neither figure is a transaction weight.',
        'verification_scope': 'A verifier requiring the whole signature as one ordinary stack item faces the final-item limit regardless of chunk order. Hash-based vaults that verify a different authorization construction require their own script and tests.',
        'backend_scope': 'The emitted backend name identifies each fixture. A SPHINCS+ backend supplies a width control only for the SLH comparison. This test does not qualify FIPS or device interoperability.',
    }, indent=2))
    print('PASS CAT boundary, enrolled-key fragments, changed chunks and native signature controls')


if __name__ == '__main__':
    main()
