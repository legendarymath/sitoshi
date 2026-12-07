"""SIT-BIP-0002 research draft: select a second enrolled signer by Falcon field order.

Scope. This is an opt-in authorization-body experiment for the multiwallet payment
studied at T2644. OP_3 PUSH32 is a private fixture envelope. This draft assigns
no Bitcoin witness version, tapleaf, activation height or consensus price.

Funding. L is a stock Falcon-padded-512 public key, K a stock ML-DSA-44 public
key. The 32-byte program is tagged_hash('policy', SHA256(L) || SHA256(K)). Tag
construction and domain prefix are defined by tag() below. The fixture requires
native inputs of this profile throughout the transaction, empty scriptSigs and
1..64 inputs. A wallet may hold both signing roles. Each role authorizes the
entire payment. Funds for one role pair require both approvals.

Wire. Traverse witnesses in vin order. Arrays below are Bitcoin witness stacks,
with each element CompactSize-prefixed. L, F, K and M have fixed lengths of
897, 666, 1312 and 2420 bytes. F and M are detached stock signatures. The first
use of K must carry [L,F,K,M]. Assign each disclosed K its zero-based disclosure
ordinal. Keep the last two DISTINCT ordinals used, most recent first. A follower
of the first uses [L,F]. A follower of the second uses [F,L]. Any older ordinal
j uses [L,F,byte(j)]. Require exactly these item counts, lengths and spellings.
A new disclosure must introduce a distinct K. A reference must be backward and
its spelling must be canonical. Move the selected ordinal to the front after
every input. The registers and disclosure table expire at transaction end.

Sighash. D = tagged_hash('payment', SHA256(stripped_tx) || SHA256(spent_outputs)).
spent_outputs is the concatenation in vin order of uint64le(value) and the
CompactSize-prefixed scriptPubKey from the authenticated UTXO view. F signs
tagged_hash('local', D || uint32le(vin_index)). M signs tagged_hash('shared',
D || SHA256(K)). No hash-type suffix is admitted. Resolve every reference and
check every funded program before signature verification. Verify each F and one
M per disclosure. The verifier receives decoded witness stacks from the Bitcoin
transaction parser. It never infers wallet membership from the input order alone.

Economics. The comparison encoder spells every non-current reference with an
explicit ordinal. It uses identical keys, signatures, outputs and stripped bytes.
It is a serialization control, not a second valid spelling for this draft. WU
here means BIP141 serialized weight. R6.5 work pricing and deployment require
separate evidence. Neither signer independence nor a wallet's willingness to
co-sign is enforced by key disclosure.
"""

import hashlib
import itertools
import json
import random
from contextlib import ExitStack

import oqs


FALCON = 'Falcon-padded-512'
MLDSA = 'ML-DSA-44'
PREFIX = b'Sitoshi/0002/FieldOrder/experiment-1/'


def sha(data):
    return hashlib.sha256(data).digest()


def tag(label, data):
    seed = sha(PREFIX + label.encode('ascii'))
    return sha(seed + seed + data)


def le(value, width):
    return value.to_bytes(width, 'little')


def compact(value):
    if value < 253:
        return le(value, 1)
    if value <= 65535:
        return b'\xfd' + le(value, 2)
    if value <= 0xffffffff:
        return b'\xfe' + le(value, 4)
    return b'\xff' + le(value, 8)


def field(data):
    return compact(len(data)) + data


def vector(parts):
    return compact(len(parts)) + b''.join(parts)


def script(local_key, shared_key):
    return b'\x53\x20' + tag('policy', sha(local_key) + sha(shared_key))


def txout(value, program):
    return le(value, 8) + field(program)


def payment_digest(base, prevouts):
    return tag('payment', sha(base) + sha(b''.join(prevouts)))


def local_message(digest, index):
    return tag('local', digest + le(index, 4))


def shared_message(digest, key):
    return tag('shared', digest + sha(key))


def make_payment(order, local, shared):
    # Each coin keeps its outpoint, local key and funded policy when vin is reordered.
    owners = [owner for _, owner in order]
    vins = [sha(b'funding fixture' + le(coin, 4)) + le(0, 4) + b'\x00' + le(0xfffffffd, 4) for coin, _ in order]
    prevouts = [txout(100000, script(local[coin][1], shared[owner][1])) for coin, owner in order]
    outputs = []
    for owner in sorted(set(owners)):
        recipient = b'\x00\x20' + sha(b'recipient fixture' + le(owner, 4))
        outputs.append(txout(99000 * owners.count(owner), recipient))
    base = le(2, 4) + vector(vins) + vector(outputs) + le(0, 4)
    digest = payment_digest(base, prevouts)
    approvals = {owner: shared[owner][0].sign(shared_message(digest, shared[owner][1])) for owner in set(owners)}
    records = []
    for index, (coin, owner) in enumerate(order):
        signer, key = local[coin]
        records.append((key, signer.sign(local_message(digest, index)), shared[owner][1], approvals[owner]))
    return base, prevouts, records


def encode(records, field_order):
    disclosed = {}
    recency = []
    stacks = []
    for local_key, sig, shared_key, approval in records:
        if shared_key not in disclosed:
            ordinal = len(disclosed)
            disclosed[shared_key] = ordinal
            stack = (local_key, sig, shared_key, approval)
        else:
            ordinal = disclosed[shared_key]
            if ordinal == recency[0]:
                stack = (local_key, sig)
            elif field_order and recency.index(ordinal) == 1:
                stack = (sig, local_key)
            else:
                stack = (local_key, sig, le(ordinal, 1))
            recency.remove(ordinal)
        recency.insert(0, ordinal)
        stacks.append(stack)
    return stacks


class InvalidPayment(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidPayment(reason)


def resolve(stacks, prevouts, field_order):
    require(1 <= len(stacks) == len(prevouts) <= 64, 'input count')
    keys = []
    seen = set()
    leaders = []
    locals_to_check = []
    last = prior = None
    for stack, prevout in zip(stacks, prevouts):
        shape = tuple(map(len, stack))
        if shape == (897, 666, 1312, 2420):
            key, sig, shared_key, approval = stack
            require(shared_key not in seen, 'duplicate disclosure')
            ordinal = len(keys)
            keys.append(shared_key)
            seen.add(shared_key)
            leaders.append((shared_key, approval))
        elif shape == (897, 666):
            key, sig = stack
            ordinal = last
        elif field_order and shape == (666, 897):
            sig, key = stack
            ordinal = prior
        elif shape == (897, 666, 1):
            key, sig, selector = stack
            ordinal = selector[0]
            require(ordinal != last and (not field_order or ordinal != prior), 'redundant selector')
        else:
            raise InvalidPayment('witness layout')
        require(ordinal is not None and ordinal < len(keys), 'undisclosed signer')
        require(len(prevout) == 43 and prevout[8:] == field(script(key, keys[ordinal])), 'funded policy')
        locals_to_check.append((key, sig, keys[ordinal]))
        if ordinal != last:
            prior, last = last, ordinal
    return locals_to_check, leaders


def verify(base, prevouts, stacks, field_order, verifiers):
    local_rows, leaders = resolve(stacks, prevouts, field_order)
    digest = payment_digest(base, prevouts)
    falcon, mldsa = verifiers
    for index, (key, sig, _) in enumerate(local_rows):
        require(falcon.verify(local_message(digest, index), sig, key), 'local signature')
    for key, sig in leaders:
        require(mldsa.verify(shared_message(digest, key), sig, key), 'shared signature')
    return local_rows, leaders


def weight(base, stacks):
    witness = b''.join(vector([field(x) for x in stack]) for stack in stacks)
    full = base[:4] + b'\x00\x01' + base[4:-4] + witness + base[-4:]
    return 3 * len(base) + len(full)


def rejected(call, reason):
    try:
        call()
    except InvalidPayment as error:
        assert str(error) == reason, (reason, str(error))
        return
    raise AssertionError('accepted fixture: ' + reason)


def boundary_controls(local, shared, verifiers):
    # Sequence A,B,B,A,C,B. Last B requires an explicit older ordinal.
    owners = (0, 1, 1, 0, 2, 1)
    base, prevouts, records = make_payment(list(enumerate(owners)), local, shared)
    stacks = encode(records, True)
    verify(base, prevouts, stacks, True, verifiers)
    assert list(map(len, stacks)) == [4, 4, 2, 2, 4, 3]

    def replace(index, replacement, reason):
        changed = stacks.copy()
        changed[index] = replacement
        rejected(lambda: verify(base, prevouts, changed, True, verifiers), reason)

    key, sig, shared_key, approval = records[3]
    replace(3, (key, sig), 'funded policy')
    replace(3, (key, sig, b'\x00'), 'redundant selector')
    replace(3, (key, sig, shared_key, approval), 'duplicate disclosure')
    replace(0, (sig, key), 'undisclosed signer')
    replace(5, (*stacks[5][:2], b'\xff'), 'undisclosed signer')
    replace(5, (*stacks[5][:2], b'\x01\x00'), 'witness layout')
    replace(0, (*stacks[0][:3], stacks[1][3]), 'shared signature')
    changed_amount = [le(100001, 8) + prevouts[0][8:]] + prevouts[1:]
    rejected(lambda: verify(base, changed_amount, stacks, True, verifiers), 'local signature')
    changed_locktime = base[:-4] + le(1, 4)
    rejected(lambda: verify(changed_locktime, prevouts, stacks, True, verifiers), 'local signature')


def exhaustive_resolution(local, shared):
    # Exhaust only the grammar. Stock signatures are exercised separately below.
    sig, approval = bytes(666), bytes(2420)
    count = 0
    for owners in itertools.product(range(3), repeat=6):
        records = [(local[i][1], sig, shared[o][1], approval) for i, o in enumerate(owners)]
        prevouts = [txout(1, script(lkey, skey)) for lkey, _, skey, _ in records]
        decoded, disclosures = resolve(encode(records, True), prevouts, True)
        assert [row[2] for row in decoded] == [shared[o][1] for o in owners]
        assert len(disclosures) == len(set(owners))
        count += 1
    return count


def main():
    rows = []
    with ExitStack() as contexts:
        def keys(algorithm):
            result = []
            for _ in range(64):
                signer = contexts.enter_context(oqs.Signature(algorithm))
                result.append((signer, signer.generate_keypair()))
            return result

        local = keys(FALCON)
        shared = keys(MLDSA)
        verifiers = tuple(contexts.enter_context(oqs.Signature(name)) for name in (FALCON, MLDSA))
        boundary_controls(local, shared, verifiers)
        grammar_cases = exhaustive_resolution(local, shared)
        for wallets in (1, 2, 4, 8, 16, 64):
            coins = [(i, i % wallets) for i in range(64)]
            shuffled = coins.copy()
            random.Random(2644 + wallets).shuffle(shuffled)
            for name, order in [('grouped', sorted(coins, key=lambda c: c[1])), ('interleaved', coins), ('shuffled', shuffled)]:
                base, prevouts, records = make_payment(order, local, shared)
                control = encode(records, False)
                candidate = encode(records, True)
                expected = [(r[0], r[1], r[2]) for r in records]
                for mode, stacks in [(False, control), (True, candidate)]:
                    resolved, disclosures = verify(base, prevouts, stacks, mode, verifiers)
                    assert resolved == expected and len(disclosures) == wallets
                old_wu, new_wu = weight(base, control), weight(base, candidate)
                reversed_pairs = sum(len(s) == 2 and len(s[0]) == 666 for s in candidate)
                explicit = sum(len(s) == 3 for s in candidate)
                assert old_wu - new_wu == 2 * reversed_pairs
                if wallets <= 2:
                    assert explicit == 0
                if wallets == 2 and name == 'interleaved':
                    assert reversed_pairs == len(order) - wallets
                rows.append(dict(wallets=wallets, order=name, control_WU=old_wu, candidate_WU=new_wu,
                                 saved_WU=old_wu-new_wu, second_signer_selections=reversed_pairs,
                                 explicit_references=explicit, falcon_checks=len(resolved), mldsa_checks=len(disclosures)))
    print(json.dumps(dict(status='passed', grammar_cases=grammar_cases, rows=rows,
                          scope='Synthetic authenticated prevouts, genuine stock signatures, BIP141 serialization. No block-work timing, activation or hardware verdict.')))


if __name__ == '__main__':
    main()
