"""SIT-BIP-0002 grouped authorization research draft. Execute with Python 3 and oqs.

This extends the homogeneous-payment experiment from T2638. The 0x53/32
program below is a private native-witness fixture. No witness version, opcode,
activation height or consensus price is requested by this draft.

Each funded program commits to one Falcon-padded-512 key and one ML-DSA-44
key. The first input using a particular ML-DSA key carries four witness items:
local key, local signature, shared key, shared signature. Every other input
carries the first two items. If its shared signer differs from the preceding
input's signer, it also carries the minimal CompactSize encoding of the earlier
carrier's absolute input index as a third item. The first input needs a carrier.
Repeated disclosure is invalid. A reference resolves directly to a carrier.

For the byte comparison, a second encoder explicitly names the carrier on every
follower. Only the preceding-signer convention is eligible for fixture validation.
The two encoders use identical signatures. Split payments use the same validated
wire convention as joint payments. Each participating shared signer authenticates
all inputs, authenticated prevouts and outputs in its transaction. Every local
signer additionally authenticates its input index. A wallet must obtain new
approvals when switching between the split and joint transactions.

The functions below specify every hash preimage and length prefix. Validation
starts with decoded transaction fields, witness items and authenticated UTXOs.
No wall-clock or worst-case verification-cost claim is derived from this test.
"""
import hashlib
import json
import struct
from contextlib import ExitStack

import oqs


LOCAL = 'Falcon-padded-512'
SHARED = 'ML-DSA-44'
INPUTS = 64
AMOUNT = 100000
FEE_PER_INPUT = 100


def le32(n):
    return struct.pack('<I', n)


def le64(n):
    return struct.pack('<Q', n)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + struct.pack('<H', n)
    if 65535 < n <= 0xffffffff:
        return b'\xfe' + le32(n)
    if 0xffffffff < n <= 0xffffffffffffffff:
        return b'\xff' + le64(n)
    raise ValueError('CompactSize out of range')


def field(data):
    return compact(len(data)) + data


def tagged(label, data):
    tag = hashlib.sha256(('Sitoshi/MultiwalletFixture/1/' + label).encode('ascii')).digest()
    return hashlib.sha256(tag + tag + data).digest()


def program(local_key, shared_key):
    return b'\x53\x20' + tagged('policy', tagged('FalconKey', local_key) + tagged('MLDSAKey', shared_key))


def tx_parts(inputs, outputs):
    vin = b''.join(outpoint + b'\x00' + le32(0xfffffffd) for outpoint, _, _ in inputs)
    vout = b''.join(le64(value) + field(script) for value, script in outputs)
    return le32(2), compact(len(inputs)) + vin + compact(len(outputs)) + vout, le32(0)


def payment_digest(inputs, outputs):
    base = b''.join(tx_parts(inputs, outputs))
    prevouts = b''.join(le64(value) + field(script) for _, value, script in inputs)
    return tagged('payment', field(base) + prevouts)


def wire(inputs, outputs, stacks):
    version, body, lock = tx_parts(inputs, outputs)
    witness = b''.join(compact(len(items)) + b''.join(field(item) for item in items) for items in stacks)
    stripped = version + body + lock
    full = version + b'\x00\x01' + body + witness + lock
    return full, 3 * len(stripped) + len(full)


def local_message(payment, index):
    return tagged('local-approval', payment + le32(index))


def shared_message(payment, key):
    return tagged('shared-approval', payment + tagged('MLDSAKey', key))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(inputs, outputs, stacks, local_verifier, shared_verifier):
    require(len(inputs) == len(stacks) > 0, 'input/witness count')
    payment = payment_digest(inputs, outputs)
    carriers = {}
    disclosed = set()
    previous = None
    local_checks = []
    shared_checks = []
    selectors = 0
    for index, (items, (_, _, funded)) in enumerate(zip(stacks, inputs)):
        require(len(items) in (2, 3, 4), 'witness shape')
        local_key, local_sig = items[:2]
        require((len(local_key), len(local_sig)) == (897, 666), 'Falcon lengths')
        if len(items) == 4:
            shared_key, shared_sig = items[2:]
            require((len(shared_key), len(shared_sig)) == (1312, 2420), 'ML-DSA lengths')
            require(shared_key not in disclosed, 'second disclosure')
            disclosed.add(shared_key)
            carrier = compact(index)
            carriers[carrier] = shared_key
            shared_checks.append((shared_key, shared_sig))
        elif len(items) == 3:
            carrier = items[2]
            require(carrier in carriers and carrier != previous, 'noncanonical carrier reference')
            selectors += len(field(carrier))
        else:
            require(previous is not None, 'missing initial disclosure')
            carrier = previous
        require(program(local_key, carriers[carrier]) == funded, 'funded policy mismatch')
        previous = carrier
        local_checks.append((index, local_key, local_sig))
    for key, sig in shared_checks:
        require(shared_verifier.verify(shared_message(payment, key), sig, key), 'shared approval')
    for index, key, sig in local_checks:
        require(local_verifier.verify(local_message(payment, index), sig, key), 'local approval')
    return len(local_checks), len(shared_checks), selectors


def make_payment(order, recipients, ownership, utxos, local_keys, shared_keys, verifiers):
    inputs = [utxos[i] for i in order]
    payment = payment_digest(inputs, recipients)
    leaders = {}
    previous = None
    stacks = []
    explicit_stacks = []
    for index, coin in enumerate(order):
        wallet = ownership[coin]
        local_signer, local_key = local_keys[coin]
        common = (local_key, local_signer.sign(local_message(payment, index)))
        if wallet not in leaders:
            leaders[wallet] = index
            shared_signer, shared_key = shared_keys[wallet]
            extra = (shared_key, shared_signer.sign(shared_message(payment, shared_key)))
            items = explicit = common + extra
        else:
            explicit = common + (compact(leaders[wallet]),)
            items = common if wallet == previous else explicit
        stacks.append(items)
        explicit_stacks.append(explicit)
        previous = wallet
    local_count, shared_count, selector_bytes = verify(inputs, recipients, stacks, *verifiers)
    require((local_count, shared_count) == (len(order), len(set(ownership[i] for i in order))), 'signer coverage')
    full, weight = wire(inputs, recipients, stacks)
    explicit_full, explicit_weight = wire(inputs, recipients, explicit_stacks)
    require(explicit_weight - weight == len(explicit_full) - len(full), 'witness accounting')
    return {'WU': weight, 'explicit_WU': explicit_weight, 'selector_B': selector_bytes,
            'local_checks': local_count, 'shared_checks': shared_count}, stacks


def expect_rejection(inputs, outputs, stacks, verifiers, expected):
    try:
        verify(inputs, outputs, stacks, *verifiers)
    except ValueError as error:
        require(str(error) == expected, 'unexpected rejection: ' + str(error))
        return
    raise AssertionError('accepted control: ' + expected)


def keys(pool, algorithm, count):
    result = []
    for _ in range(count):
        signer = pool.enter_context(oqs.Signature(algorithm))
        result.append((signer, signer.generate_keypair()))
    require(len({key for _, key in result}) == count, 'duplicate fixture key')
    return result


def run():
    rows = []
    with ExitStack() as pool:
        local_keys = keys(pool, LOCAL, INPUTS)
        shared_keys = keys(pool, SHARED, INPUTS)
        verifiers = tuple(pool.enter_context(oqs.Signature(alg)) for alg in (LOCAL, SHARED))
        for groups in (1, 2, 4, 8, 16, 64):
            ownership = [coin % groups for coin in range(INPUTS)]
            members = [[coin for coin in range(INPUTS) if ownership[coin] == wallet] for wallet in range(groups)]
            utxos = [(tagged('funding-fixture', le32(groups) + le32(i)) + le32(0), AMOUNT,
                      program(local_keys[i][1], shared_keys[ownership[i]][1])) for i in range(INPUTS)]
            outputs = [(len(coins) * (AMOUNT - FEE_PER_INPUT), utxos[coins[0]][2]) for coins in members]
            require(sum(amount for _, amount, _ in utxos) - sum(amount for amount, _ in outputs)
                    == INPUTS * FEE_PER_INPUT, 'fee conservation')
            split_weight = 0
            for wallet, coins in enumerate(members):
                split, _ = make_payment(coins, [outputs[wallet]], ownership, utxos, local_keys, shared_keys, verifiers)
                split_weight += split['WU']
                require(split['selector_B'] == 0 and split['shared_checks'] == 1, 'split authorization')
            for layout, order in [('grouped', [i for coins in members for i in coins]), ('interleaved', list(range(INPUTS)))]:
                joint, stacks = make_payment(order, outputs, ownership, utxos, local_keys, shared_keys, verifiers)
                expected_selectors = 2 * (INPUTS - groups) if layout == 'interleaved' and groups > 1 else 0
                require(joint['selector_B'] == expected_selectors, 'selector charge')
                require(joint['explicit_WU'] - joint['WU'] == 2 * (INPUTS - groups) - expected_selectors, 'explicit reference control')
                # All transaction counts here have one-byte encodings. Each extra split
                # transaction adds version, locktime, two counts and marker/flag.
                require(split_weight - joint['WU'] == 42 * (groups - 1) - expected_selectors, 'joint/split weight decomposition')
                rows.append({'wallets': groups, 'order': layout, 'split_WU': split_weight,
                             'split_minus_joint_WU': split_weight - joint['WU'], **joint})
                if groups == 2 and layout == 'interleaved':
                    inputs = [utxos[i] for i in order]
                    changed = list(outputs)
                    changed[0] = (outputs[0][0] - 1, outputs[0][1])
                    expect_rejection(inputs, changed, stacks, verifiers, 'shared approval')
                    for leader in (0, 1):
                        missing = list(stacks)
                        missing[leader] = stacks[leader][:2]
                        expected = 'missing initial disclosure' if leader == 0 else 'funded policy mismatch'
                        expect_rejection(inputs, outputs, missing, verifiers, expected)
                    wrong_wallet = list(stacks)
                    wrong_wallet[2] = stacks[2][:2]
                    expect_rejection(inputs, outputs, wrong_wallet, verifiers, 'funded policy mismatch')
                    swapped = list(stacks)
                    swapped[0] = (*stacks[0][:3], stacks[1][3])
                    expect_rejection(inputs, outputs, swapped, verifiers, 'shared approval')
                    swapped = list(stacks)
                    swapped[2] = (stacks[2][0], stacks[0][1], *stacks[2][2:])
                    expect_rejection(inputs, outputs, swapped, verifiers, 'local approval')
    return {'status': 'passed', 'rows': rows, 'authorization_controls_rejected': 6,
            'scope': 'Synthetic authenticated prevouts and fixed-width liboqs signatures. Each split and joint payment was separately signed. WU denotes BIP141 serialization only. Consensus cost, hardware timings, relay and deployment remain open.'}


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
