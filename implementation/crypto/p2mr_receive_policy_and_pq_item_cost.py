"""Offline BIP 360 v0.12.1 receive-policy and witness-framing audit.

Funding fixtures come from bitcoin/bips, bip-0360/ref-impl/common/tests/data/
p2mr_construction.json (single_leaf_script_tree and simple_lightning_contract).
The PQ panel signs a synthetic audit message. Its byte counts cover an argument
stack containing a public key and signature. Script, control block, transaction,
and execution charges are separate. No proposed opcode is treated as activated.
"""

import hashlib
import json

import oqs


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('outside this fixture serializer')


def field(data):
    return compact(len(data)) + data


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def leaf(script):
    return tagged('TapLeaf', b'\xc0' + field(script))


def branch(left, right):
    return tagged('TapBranch', b''.join(sorted((left, right))))


def program(root):
    return b'\x52\x20' + root


def receive_matches(observed_program, trusted_policy_script):
    # This particular wallet profile enrolls one independently reviewed script
    # and a deterministic disabled sibling. Both are included in the comparison.
    # Callers must obtain the intended policy from trusted wallet configuration.
    expected_root = branch(leaf(trusted_policy_script), leaf(b'\x6a'))
    return observed_program == program(expected_root)


def funding_panel():
    policy = bytes.fromhex('20b617298552a72ade070667e86ca63b8f5789a9fe8731ef91202a91c9f3459007ac')
    upstream_single = bytes.fromhex('5220c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b')
    check(program(leaf(policy)) == upstream_single, 'upstream single-leaf construction')

    delayed = bytes.fromhex('029000b275209997a497d964fc1a62885b05a51166a65a90df00492c8d7cf61d6accf54803beac')
    immediate = bytes.fromhex('a8206c60f404f8167a38fc70eaf8aa17ac351023bef86bcb9d1086a19afe95bd533388204edfcf9dfe6c0b5c83d1ab3f78d1b39a46ebac6798e08e19761f5ed89ec83c10ac')
    expected_pair = bytes.fromhex('522041646f8c1fe2a96ddad7f5471bc4fee7da98794ef8c45a4f4fc6a559d60c9f6b')
    check(program(branch(leaf(delayed), leaf(immediate))) == expected_pair, 'upstream two-leaf construction')
    expected_delayed_control = bytes.fromhex('c1632c8632b4f29c6291416e23135cf78ecb82e525788ea5ed6483e3c6ce943b42')
    check(b'\xc1' + leaf(immediate) == expected_delayed_control, 'upstream delayed-leaf control block')

    sibling = leaf(b'\x6a')
    enrolled = program(branch(leaf(policy), sibling))
    controls = {
        'depth_zero': upstream_single,
        'different_sibling': program(branch(leaf(policy), leaf(delayed))),
        'different_policy': program(branch(leaf(immediate), sibling)),
        'different_witness_version': b'\x51' + enrolled[1:],
    }
    check(receive_matches(enrolled, policy), 'intended enrollment rejected')
    for label, candidate in controls.items():
        check(not receive_matches(candidate, policy), 'receive check accepted ' + label)
    control = b'\xc1' + sibling
    print(json.dumps({'bip360_version': '0.12.1', 'upstream_vectors': ['p2mr_single_leaf_script_tree', 'p2mr_simple_lightning_contract'], 'enrolled_scriptPubKey': enrolled.hex(), 'depth_one_control_item_wire_B': len(field(control)), 'receive_controls_rejected': list(controls), 'scope': 'Funding-output equality against trusted script bytes. The classical upstream fixtures establish construction interoperability only.'}))
    return enrolled


def optimal_lengths(size):
    # Each prefix byte carries at most 252 payload bytes. A 253..520-byte
    # item costs three prefix bytes. Short items attain ceil(size/252).
    # Among ties, maximize long items to minimize the number of stack items.
    if size < 1:
        raise ValueError('empty authorization field')
    prefix_budget = (size + 251) // 252
    for long_count in range(prefix_budget // 3, -1, -1):
        short_count = prefix_budget - 3 * long_count
        lengths = [253] * long_count + [1] * short_count
        limits = [520] * long_count + [252] * short_count
        extra = size - sum(lengths)
        if extra < 0 or size > sum(limits):
            continue
        for index, limit in enumerate(limits):
            take = min(extra, limit - lengths[index])
            lengths[index] += take
            extra -= take
        check(extra == 0, 'length allocation')
        return lengths
    raise AssertionError('short-item construction should always exist')


def independent_optima(max_size):
    # Exact minimum (prefix bytes, items) over every permissible final item.
    table = [(0, 0)]
    for size in range(1, max_size + 1):
        cost, count = min(table[max(0, size - 252):size])
        best = (cost + 1, count + 1)
        if size >= 253:
            cost, count = min(table[max(0, size - 520):size - 252])
            best = min(best, (cost + 3, count + 1))
        table.append(best)
    return table


def wide_lengths(size):
    return [min(520, size - offset) for offset in range(0, size, 520)]


def encode(values, schedules):
    items = []
    for value, lengths in zip(values, schedules, strict=True):
        check(sum(lengths) == len(value), 'schedule length')
        offset = 0
        for length in lengths:
            items.append(value[offset:offset + length])
            offset += length
    return compact(len(items)) + b''.join(field(item) for item in items)


def read_size(frame, offset):
    if offset >= len(frame):
        raise ValueError('short prefix')
    first = frame[offset]
    if first < 253:
        return first, offset + 1
    if first != 253 or offset + 3 > len(frame):
        raise ValueError('unsupported or truncated prefix')
    size = int.from_bytes(frame[offset + 1:offset + 3], 'little')
    if size < 253:
        raise ValueError('noncanonical prefix')
    return size, offset + 3


def decode(frame, schedules):
    count, offset = read_size(frame, 0)
    if count != sum(map(len, schedules)):
        raise ValueError('item count')
    fields = []
    for lengths in schedules:
        value = bytearray()
        for expected in lengths:
            size, offset = read_size(frame, offset)
            if size != expected or offset + size > len(frame):
                raise ValueError('item length')
            value.extend(frame[offset:offset + size])
            offset += size
        fields.append(bytes(value))
    if offset != len(frame):
        raise ValueError('trailing bytes')
    return fields


def select_name(enabled, aliases):
    normalize = lambda name: ''.join(c for c in name.lower() if c.isalnum())
    for alias in aliases:
        for name in enabled:
            if normalize(name) == normalize(alias):
                return name
    raise RuntimeError('required liboqs scheme unavailable: ' + str(aliases))


def signature_panel(name, expected_sizes, message):
    with oqs.Signature(name) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
    check((len(key), len(signature)) == expected_sizes, 'unexpected profile ' + name)
    rows = {}
    with oqs.Signature(name) as verifier:
        for mode, schedule in [('native_fields', lambda size: [size]), ('widest_legal', wide_lengths), ('minimum_wire', optimal_lengths)]:
            schedules = [schedule(size) for size in expected_sizes]
            item_count = sum(map(len, schedules))
            check(item_count < 253, 'count prefix changed')
            if mode != 'native_fields':
                check(all(1 <= n <= 520 for lengths in schedules for n in lengths), 'element limit')
            frame = encode([key, signature], schedules)
            restored_key, restored_sig = decode(frame, schedules)
            check((restored_key, restored_sig) == (key, signature), 'byte recovery')
            check(verifier.verify(message, restored_sig, restored_key), 'stock verification')
            check(not verifier.verify(message + b'!', restored_sig, restored_key), 'changed message accepted')
            for invalid in (frame[:-1], frame + b'\x00', b'\xfd' + item_count.to_bytes(2, 'little') + frame[1:]):
                try:
                    decode(invalid, schedules)
                except ValueError:
                    continue
                raise AssertionError('malformed frame accepted')
            rows[mode] = {'items': item_count, 'field_item_lengths': schedules, 'wire_B': len(frame)}
    saved = rows['widest_legal']['wire_B'] - rows['minimum_wire']['wire_B']
    check(saved > 0, 'no wire saving for this panel')
    print(json.dumps({'liboqs_name': name, 'key_B': len(key), 'signature_B': len(signature), 'frames': rows, 'saved_vs_widest_B': saved, 'scope': 'Argument serialization and off-chain reference reconstruction. Native fields are an unconstrained size control. OP_CAT cannot concatenate a result over 520 bytes. A spend needs an independently specified verifier.'}))


def main():
    enrolled = funding_panel()
    profiles = [(['ML-DSA-44'], (1312, 2420)), (['Falcon-padded-512'], (897, 666)), (['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'], (32, 7856))]
    maximum = max(max(sizes) for _, sizes in profiles)
    reference = independent_optima(maximum)
    for size in range(1, maximum + 1):
        lengths = optimal_lengths(size)
        actual = sum(len(compact(n)) for n in lengths), len(lengths)
        check(actual == reference[size], 'optimum mismatch at ' + str(size))
    enabled = oqs.get_enabled_sig_mechanisms()
    message = tagged('Sitoshi/offline-framing-audit', enrolled)
    for aliases, sizes in profiles:
        signature_panel(select_name(enabled, aliases), sizes, message)
    print(json.dumps({'status': 'verified', 'optimal_sizes_checked': maximum, 'profiles_checked': len(profiles), 'scope': 'No funds, Core block validation, hardware RAM measurement or activation inference.'}))


if __name__ == '__main__':
    main()
