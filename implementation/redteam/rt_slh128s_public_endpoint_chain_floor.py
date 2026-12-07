"""Measure a conditional byte floor for reconstructing stock SHA2-128s signatures.

The decoder gets the addresses, requested steps, every step-15 endpoint, all
non-WOTS signature bytes, and placement information for free. Its paid unit
is one 16-byte state on one addressed WOTS+ chain. It may hash forward any
number of times. A chain with a request below step 15 requires one paid state.
Its earliest requested state suffices for every request on that chain.

The conclusion concerns this representation on the measured public fixture.
General proof systems, cross-chain seed encodings and bit-level compression
have different cost models. The decoder's free endpoint dictionary is itself
large. No secret key or signing seed is used by the decoder.
"""
import argparse
import hashlib
import json
from pathlib import Path

import oqs


N = 16
CHAINS = 35
LAYERS = 7
HEIGHT = 9
FORS_TREES = 14
FORS_HEIGHT = 12
WOTS_BYTES = N * CHAINS
LAYER_BYTES = WOTS_BYTES + N * HEIGHT
HT_OFFSET = N + FORS_TREES * (FORS_HEIGHT + 1) * N
SIG_BYTES = HT_OFFSET + LAYERS * LAYER_BYTES
WIDTHS = (16, 64)
TARGET = 50_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def select_algorithm():
    def rank(name):
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        choices = ('slhdsapuresha2128s', 'slhdsasha2128s', 'sphincssha2128ssimple')
        return choices.index(normalized) if normalized in choices else len(choices)
    enabled = sorted(oqs.get_enabled_sig_mechanisms(), key=rank)
    require(enabled and rank(enabled[0]) < 3, 'Need a stock pure SLH-DSA-SHA2-128s or SPHINCS+-SHA2-128s-simple signer')
    return enabled[0]


def make_fixture():
    algorithm = select_algorithm()
    with oqs.Signature(algorithm) as signer:
        pk = signer.generate_keypair()
        rows = []
        for index in range(max(WIDTHS)):
            message = hashlib.sha256(b'Sitoshi public WOTS endpoint study v1' + index.to_bytes(4, 'big')).digest()
            rows.append({'message': message.hex(), 'signature': signer.sign(message).hex()})
    return {'algorithm': algorithm, 'public_key': pk.hex(), 'payments': rows}


def address(layer, tree, kind, keypair=0, height_or_chain=0, index_or_step=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
            + keypair.to_bytes(4, 'big') + height_or_chain.to_bytes(4, 'big')
            + index_or_step.to_bytes(4, 'big'))


def hash_function(public_seed):
    prefix = hashlib.sha256(public_seed + bytes(64 - N))
    def digest(addr, data):
        state = prefix.copy()
        state.update(addr)
        state.update(data)
        return state.digest()[:N]
    return digest


def advance(digest, chain, value, start, end):
    layer, tree, leaf, number = chain
    require(0 <= start <= end <= 15, 'Invalid WOTS+ step range')
    for step in range(start, end):
        value = digest(address(layer, tree, 0, leaf, number, step), value)
    return value


def climb(digest, layer, tree, kind, keypair, position, node, path):
    for offset in range(0, len(path), N):
        sibling = path[offset:offset + N]
        pair = sibling + node if position & 1 else node + sibling
        position >>= 1
        node = digest(address(layer, tree, kind, keypair, offset // N + 1, position), pair)
    return node


def chain_steps(root):
    digits = [int(c, 16) for c in root.hex()]
    checksum = sum(15 - digit for digit in digits)
    return digits + [int(c, 16) for c in format(checksum, '03x')]


def trace(pk, message, sig, profile, digest):
    require(len(pk) == 32 and len(sig) == SIG_BYTES == 7856, 'Unexpected stock key or signature size')
    framed, fors_order = profile
    payload = bytes(2) + message if framed else message
    randomizer = sig[:N]
    inner = hashlib.sha256(randomizer + pk + payload).digest()
    expanded = hashlib.sha256(randomizer + pk[:N] + inner + bytes(4)).digest()
    forest = int.from_bytes(expanded[:21], fors_order)
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:30], 'big') & 511
    offset = N
    roots = []
    for number in range(FORS_TREES):
        group = number if fors_order == 'little' else FORS_TREES - 1 - number
        position = (number << FORS_HEIGHT) + ((forest >> (FORS_HEIGHT * group)) & 4095)
        node = digest(address(0, tree, 3, leaf, 0, position), sig[offset:offset + N])
        offset += N
        path = sig[offset:offset + FORS_HEIGHT * N]
        roots.append(climb(digest, 0, tree, 3, leaf, position, node, path))
        offset += len(path)
    root = digest(address(0, tree, 4, leaf), b''.join(roots))
    requests = []
    for layer in range(LAYERS):
        endpoints = []
        for number, step in enumerate(chain_steps(root)):
            chain = (layer, tree, leaf, number)
            value = sig[offset:offset + N]
            endpoint = advance(digest, chain, value, step, 15)
            requests.append((offset, chain, step, value, endpoint))
            endpoints.append(endpoint)
            offset += N
        node = digest(address(layer, tree, 1, leaf), b''.join(endpoints))
        path = sig[offset:offset + HEIGHT * N]
        root = climb(digest, layer, tree, 2, 0, leaf, node, path)
        offset += len(path)
        leaf, tree = tree & 511, tree >> HEIGHT
    require(offset == SIG_BYTES and len(requests) == LAYERS * CHAINS, 'Incomplete signature trace')
    return root, requests


def measure(width, payments, traces, pk, verifier, digest):
    endpoints = {}
    earliest = {}
    for record in traces[:width]:
        for _, chain, step, value, endpoint in record:
            require(endpoints.setdefault(chain, endpoint) == endpoint, 'Conflicting endpoint for one address')
            if step < 15 and (chain not in earliest or step < earliest[chain][0]):
                earliest[chain] = (step, value)
    # Address and step metadata are free. Only this contiguous state payload is charged.
    ordered = sorted(earliest)
    payload = b''.join(earliest[chain][1] for chain in ordered)
    paid = {chain: (earliest[chain][0], payload[i*N:(i+1)*N]) for i, chain in enumerate(ordered)}
    for (message, signature), record in zip(payments[:width], traces[:width], strict=True):
        rebuilt = bytearray(signature)
        for layer in range(LAYERS):
            start = HT_OFFSET + layer * LAYER_BYTES
            rebuilt[start:start + WOTS_BYTES] = bytes(WOTS_BYTES)
        for offset, chain, step, _, _ in record:
            if step == 15:
                value = endpoints[chain]
            else:
                start, opening = paid[chain]
                value = advance(digest, chain, opening, start, step)
            rebuilt[offset:offset + N] = value
        require(bytes(rebuilt) == signature, 'Decoded WOTS+ bytes differ from stock bytes')
        require(verifier.verify(message, bytes(rebuilt), pk), 'Stock verifier rejected reconstruction')
    counts = [sum(chain[0] == layer for chain in paid) for layer in range(LAYERS)]
    require(sum(counts) * N == len(payload), 'Per-layer counts disagree with serialized payload')
    return {'payments': width, 'paid_chains_by_layer': counts, 'free_endpoint_count': len(endpoints),
            'minimum_chain_state_B': len(payload), 'excludes_strictly_sub_50000_B': len(payload) >= TARGET,
            'reconstructed_stock_signatures': width, 'state_payload_sha256': hashlib.sha256(payload).hexdigest()}


def audit(fixture):
    pk = bytes.fromhex(fixture['public_key'])
    payments = [(bytes.fromhex(row['message']), bytes.fromhex(row['signature'])) for row in fixture['payments']]
    require(len(payments) == max(WIDTHS) and len({msg for msg, _ in payments}) == len(payments), 'Need 64 distinct payments')
    digest = hash_function(pk[:N])
    # Exercise a strictly interior forward derivation even when repeated stock addresses sign the same root.
    chain = (1, 7, 9, 3)
    source = bytes(range(N))
    middle = advance(digest, chain, source, 2, 9)
    require(advance(digest, chain, middle, 9, 15) == advance(digest, chain, source, 2, 15), 'Forward-chain self-test failed')
    with oqs.Signature(fixture['algorithm']) as verifier:
        msg, sig = payments[0]
        require(verifier.verify(msg, sig, pk), 'First stock signature failed')
        require(not verifier.verify(msg + b'!', sig, pk), 'Changed-message control failed')
        # Resolve historical SPHINCS+ and pure FIPS framing against the actual public root.
        profiles = [(True, 'big'), (False, 'little'), (False, 'big'), (True, 'little')]
        matches = [profile for profile in profiles if trace(pk, msg, sig, profile, digest)[0] == pk[N:]]
        require(len(matches) == 1, 'Need exactly one independently root-verified hash profile')
        traces = []
        for message, signature in payments:
            require(verifier.verify(message, signature, pk), 'Original stock signature failed')
            root, record = trace(pk, message, signature, matches[0], digest)
            require(root == pk[N:], 'Independent SHA2-128s verifier disagrees with stock')
            traces.append(record)
        rows = [measure(width, payments, traces, pk, verifier, digest) for width in WIDTHS]
    require(rows[0]['minimum_chain_state_B'] <= rows[1]['minimum_chain_state_B'], 'Nested-prefix floor decreased')
    canonical = json.dumps(fixture, sort_keys=True, separators=(',', ':')).encode()
    return {'algorithm': fixture['algorithm'], 'empty_context_framing': matches[0][0], 'fors_bit_order': matches[0][1],
            'public_fixture_sha256': hashlib.sha256(canonical).hexdigest(), 'independently_verified_roots': len(traces),
            'rows': rows, 'scope': 'One stock key and nested payment prefixes. Whole addressed chain states, forward hashes, free endpoints and free metadata. Release CPU requires separate measurements.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--save', type=Path, help='Save this run’s public fixture for independent replay')
    mode.add_argument('--replay', type=Path, help='Read a previously saved public fixture')
    args = parser.parse_args()
    fixture = json.loads(args.replay.read_text(encoding='utf-8')) if args.replay else make_fixture()
    result = audit(fixture)
    if args.save:
        args.save.write_text(json.dumps(fixture), encoding='utf-8')
    print(json.dumps(result, sort_keys=True))
