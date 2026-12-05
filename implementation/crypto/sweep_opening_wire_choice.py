"""Experimental SIT-BIP-0102 witness encoding for a single enrolled authority.

A singleton carries its ordinary 32-byte salt. A run starts with height || seed
and its remaining inputs each carry an empty opening field. The left-to-right
leaves of that subtree must open exactly those inputs' trusted commitments.
The signature binds all opening fields, including their boundaries. This is a
candidate revision, with its own domains and digest. It does not replay the
Turn 17 encoder or implement an activated Bitcoin spending rule.
"""

import hashlib
import hmac
import json
import struct
from functools import lru_cache

import oqs


HEIGHT = 9
ROOT = hashlib.sha256(b'Sitoshi public wire-choice fixture').digest()
PROFILE = 'ML-DSA-44'


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    tag = sha(label.encode('ascii'))
    return sha(tag + tag + data)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def vector(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def child(seed, bit):
    return hmac.digest(seed, b'Sitoshi/WireChoice/child' + bytes([bit]), 'sha256')


@lru_cache(maxsize=None)
def node(start, height):
    width = 1 << height
    if start % width or not 0 <= start < 1 << HEIGHT:
        raise ValueError('unaligned or out-of-range wallet position')
    if height == HEIGHT:
        return ROOT
    parent_start = start - start % (2 * width)
    return child(node(parent_start, height + 1), int(start != parent_start))


def leaves(seed, height):
    if not height:
        yield seed
        return
    for bit in (0, 1):
        yield from leaves(child(seed, bit), height - 1)


def deposit_script(authority, salt):
    commitment = tagged('Sitoshi/WireChoice/deposit', authority + salt)
    return b'\x52\x20' + commitment


def make_transaction(slots, authority):
    if not slots or len(set(slots)) != len(slots):
        raise ValueError('expected distinct funded positions')
    inputs = []
    prevouts = []
    for slot in slots:
        outpoint = sha(b'fixture outpoint' + struct.pack('<I', slot)) + bytes(4)
        inputs.append(outpoint + b'\x00' + bytes.fromhex('fdffffff'))
        script = deposit_script(authority, node(slot, 0))
        prevouts.append((10000, script))
    payment = struct.pack('<Q', 10000 * len(slots) - 1000)
    destination = b'\x51\x20' + sha(b'public payment fixture')
    body = compact(len(inputs)) + b''.join(inputs) + b'\x01' + payment + field(destination)
    return struct.pack('<I', 2) + body + bytes(4), prevouts


def usable_heights(slots, at):
    yield 0
    for height in range(1, HEIGHT + 1):
        width = 1 << height
        start = slots[at]
        if start % width or slots[at:at + width] != list(range(start, start + width)):
            break
        yield height


def pack_runs(slots):
    result = []
    while len(result) < len(slots):
        at = len(result)
        height = max(usable_heights(slots, at))
        seed = node(slots[at], height)
        result.append(bytes([height]) + seed if height else seed)
        result.extend([b''] * ((1 << height) - 1))
    return result


def minimum_opening_bytes(slots):
    # Independent dynamic program over every eligible run in the given order.
    costs = [0] * (len(slots) + 1)
    for at in reversed(range(len(slots))):
        choices = []
        for height in usable_heights(slots, at):
            width = 1 << height
            head_size = len(field(bytes(33 if height else 32)))
            choices.append(head_size + (width - 1) * len(field(b'')) + costs[at + width])
        costs[at] = min(choices)
    return costs[0]


def check_openings(openings, prevouts, authority):
    if not prevouts or len(openings) != len(prevouts):
        raise ValueError('opening count')
    cursor = calls = 0
    while cursor < len(openings):
        head = openings[cursor]
        if len(head) == 32:
            height, seed = 0, head
        elif len(head) == 33 and 1 <= head[0] <= HEIGHT:
            height, seed = head[0], head[1:]
        else:
            raise ValueError('opening head')
        width = 1 << height
        end = cursor + width
        if end > len(openings) or any(openings[cursor + 1:end]):
            raise ValueError('run boundary')
        for offset, salt in enumerate(leaves(seed, height)):
            if deposit_script(authority, salt) != prevouts[cursor + offset][1]:
                raise ValueError('deposit commitment')
        calls += 2 * (width - 1)
        cursor = end
    return calls


def digest(base, prevouts, openings):
    spent = [struct.pack('<Q', amount) + field(script) for amount, script in prevouts]
    return tagged('Sitoshi/WireChoice/approval', base + vector(spent) + vector(openings))


def serialize(base, pk, signature, openings):
    # Both layouts pay for the same inline key and shared signature on input 0.
    witness = vector([pk, signature, openings[0]])
    witness += b''.join(vector([opening]) for opening in openings[1:])
    return base[:4] + b'\x00\x01' + base[4:-4] + witness + base[-4:]


def rejected_opening(openings, prevouts, authority):
    try:
        check_openings(openings, prevouts, authority)
    except ValueError:
        return True
    return False


def measure(name, slots, signer, pk):
    authority = tagged('Sitoshi/WireChoice/ML-DSA-44', pk)
    base, prevouts = make_transaction(slots, authority)
    plain = [node(slot, 0) for slot in slots]
    packed = pack_runs(slots)
    assert sum(len(field(item)) for item in packed) == minimum_opening_bytes(slots)
    tx_weights = []
    hmac_calls = []
    for openings in (plain, packed):
        hmac_calls.append(check_openings(openings, prevouts, authority))
        message = digest(base, prevouts, openings)
        signature = signer.sign(message)
        assert signer.verify(message, signature, pk)
        raw = serialize(base, pk, signature, openings)
        tx_weights.append(3 * len(base) + len(raw))
        if packed != plain:
            other = plain if openings is packed else packed
            assert not signer.verify(digest(base, prevouts, other), signature, pk)
    assert tx_weights[0] - tx_weights[1] == sum(len(field(x)) for x in plain) - minimum_opening_bytes(slots)
    assert tx_weights[1] <= tx_weights[0]
    if name in ('alternating_32', 'reversed_32', 'single'):
        assert packed == plain and tx_weights[0] == tx_weights[1]
    if name == 'aligned_256':
        assert sum(bool(x) for x in packed) == 1 and hmac_calls[1] == 510
        assert rejected_opening(packed[:-1], prevouts[:-1], authority)
        assert rejected_opening(packed, list(reversed(prevouts)), authority)
        assert rejected_opening([packed[0], plain[1]] + packed[2:], prevouts, authority)
    assert rejected_opening([b''] + packed[1:], prevouts, authority)
    assert rejected_opening(packed, prevouts, bytes(32))
    return dict(layout=name, inputs=len(slots), heads=sum(bool(x) for x in packed),
                singleton_tx_WU=tx_weights[0], chosen_tx_WU=tx_weights[1],
                saved_WU=tx_weights[0] - tx_weights[1], verifier_child_HMACs=hmac_calls[1])


def main():
    layouts = {
        'single': [17],
        'aligned_32': list(range(32)),
        'shifted_32': list(range(1, 33)),
        'alternating_32': list(range(0, 64, 2)),
        'reversed_32': list(reversed(range(32))),
        'permuted_runs': list(range(40, 48)) + list(range(8)) + [71, 69, 67],
        'aligned_256': list(range(256)),
        'shifted_256': list(range(1, 257)),
    }
    assert field(bytes(252))[:1] == b'\xfc' and field(bytes(253))[:3] == b'\xfd\xfd\x00'
    with oqs.Signature(PROFILE) as signer:
        pk = signer.generate_keypair()
        rows = [measure(name, slots, signer, pk) for name, slots in layouts.items()]
    print(json.dumps({'profile': PROFILE, 'results': rows, 'scope': 'Synthetic prevouts, one shared authority, proposed wire encoding and approval digest. Both layouts use the same tree-derived deposits. A wallet with independent salts can use only singleton fields. No Core consensus or hardware-device qualification.'}, indent=2))
    print('PASS transaction weights, minimum opening bytes, exact deposit coverage and signed encoding choice')


if __name__ == '__main__':
    main()
