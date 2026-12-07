"""Two parity words for an optional SLH wallet transport. Run directly on the Core pod."""
import hashlib
import json

import oqs


WORD = 16
MAX_WORDS = 255


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(left, right):
    """GF(256) in the polynomial basis modulo x^8+x^4+x^3+x+1."""
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        if left & 256:
            left ^= 0x11b
        right >>= 1
    return result


TABLE = tuple(bytes(multiply(a, b) for b in range(256)) for a in range(256))


def scale(word, coefficient):
    raw = word.to_bytes(WORD, 'big')
    return int.from_bytes(raw.translate(TABLE[coefficient]), 'big')


def split(raw):
    require(len(raw) % WORD == 0, 'partial word')
    return [int.from_bytes(raw[i:i + WORD], 'big') for i in range(0, len(raw), WORD)]


def pack(words):
    return b''.join(word.to_bytes(WORD, 'big') for word in words)


def parity(words):
    plain = weighted = 0
    for coefficient, word in enumerate(words, 1):
        plain ^= word
        weighted ^= scale(word, coefficient)
    return plain, weighted


def encode(payload):
    words = split(payload)
    require(1 <= len(words) <= MAX_WORDS, 'payload outside code range')
    return payload + pack(parity(words))


def recover(frame, expected_words):
    """Caller derives expected_words from its request and authenticates the returned payload."""
    require(1 <= expected_words <= MAX_WORDS, 'invalid expected count')
    require(len(frame) == WORD * (expected_words + 2), 'frame length mismatch')
    words = split(frame)
    data = words[:-2]
    plain, weighted = parity(data)
    delta = plain ^ words[-2]
    weighted_delta = weighted ^ words[-1]
    if delta == 0 or weighted_delta == 0:
        # Clean data or one damaged parity word under the one-substitution model.
        return pack(data)
    for coefficient in range(1, expected_words + 1):
        if scale(delta, coefficient) == weighted_delta:
            data[coefficient - 1] ^= delta
            return pack(data)
    raise ValueError('syndromes inconsistent with one substitution')


def changed_word(frame, index, mask):
    start = index * WORD
    changed = bytes(a ^ b for a, b in zip(frame[start:start + WORD], mask, strict=True))
    return frame[:start] + changed + frame[start + WORD:]


def algebra_gate():
    # For any nonzero error word, pick a nonzero byte lane e. All possible
    # data locations give distinct nonzero values a*e in that lane. The
    # two parity columns have a zero in one syndrome and are distinguishable.
    for e in range(1, 256):
        products = {TABLE[a][e] for a in range(1, 256)}
        require(products == set(range(1, 256)), 'non-distinct location labels')


def expect_bad_length(frame, count):
    try:
        recover(frame, count)
    except ValueError as error:
        require(str(error) == 'frame length mismatch', 'unexpected rejection')
        return
    raise ValueError('wrong frame length accepted')


def size_gate(count):
    payload = hashlib.shake_256(b'sitoshi/slh/parity/size/' + bytes([count])).digest(count * WORD)
    frame = encode(payload)
    masks = [b'\x01' + bytes(15), bytes(15) + b'\x80', bytes(range(1, 17))]
    require(recover(frame, count) == payload, 'clean payload mismatch')
    for slot in range(count + 2):
        for mask in masks:
            require(recover(changed_word(frame, slot, mask), count) == payload, 'slot repair mismatch')
    for wrong in (frame[:-1], frame[:-WORD], frame + bytes(1), frame + bytes(WORD)):
        expect_bad_length(wrong, count)
    return {'payload_B': len(payload), 'protected_B': len(frame), 'single_substitutions_checked': (count + 2) * len(masks)}


def find_algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        compact = ''.join(c for c in name.upper() if c.isalnum())
        if compact in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'):
            return name
    raise RuntimeError('pure SLH-DSA-SHA2-128s missing')


def stock_gate(algorithm, wallet):
    # Nine top authentication hashes terminate each stock signature. The raw
    # suffix batch deliberately keeps all slots so its layout is independent
    # of the Architect's group serializer. No compact-wire size is inferred.
    suffix_bytes = 9 * WORD
    with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
        key = signer.generate_keypair()
        messages = [hashlib.sha256(b'sitoshi/slh/parity/payment/' + bytes([wallet, i]) + key).digest() for i in range(16)]
        signatures = [signer.sign(message) for message in messages]
        require(len(key) == 32 and all(len(sig) == 7856 for sig in signatures), 'unexpected stock framing')
        for message, sig in zip(messages, signatures, strict=True):
            require(verifier.verify(message, sig, key), 'stock baseline failed')
        payload = b''.join(sig[-suffix_bytes:] for sig in signatures)
        frame = encode(payload)
        count = len(payload) // WORD
        for slot in range(count + 2):
            mask = hashlib.sha256(bytes([wallet, slot])).digest()[:WORD - 1] + b'\x01'
            decoded = recover(changed_word(frame, slot, mask), count)
            require(decoded == payload, 'stock batch repair mismatch')
            # Verify the payment whose suffix was touched. For a parity slot,
            # check all payments. Byte equality above covers the full batch.
            affected = [slot // 9] if slot < count else range(len(signatures))
            for i in affected:
                suffix = decoded[i * suffix_bytes:(i + 1) * suffix_bytes]
                restored = signatures[i][:-suffix_bytes] + suffix
                require(verifier.verify(messages[i], restored, key), 'restored payment failed')
        # Internally consistent parity carries no authority over the payment.
        require(not verifier.verify(messages[1], signatures[0], key), 'payment binding failed')
    return {'wallet': wallet, 'payments': len(messages), 'stock_frame_slots_checked': count + 2}


if __name__ == '__main__':
    algebra_gate()
    # 51 and 66 are the two recorded T2604 reply lengths divided by 16.
    sizes = [size_gate(n) for n in (1, 51, 66, 255)]
    algorithm = find_algorithm()
    wallets = [stock_gate(algorithm, wallet) for wallet in range(2)]
    print(json.dumps({'status': 'passed', 'algorithm': algorithm, 'parity_B': 2 * WORD, 'size_controls': sizes, 'stock_replays': wallets, 'scope': 'One substituted aligned word in a complete frame of locally known length. Reconstructed paths still require enrolled-root or signature verification. Whole-reply loss uses seed fallback. Physical wallet timing unmeasured.'}, sort_keys=True))
