"""Price the SLH CPU anchor using complete sweep-payment and block framing.

The per-input carrier charge is the council's measured R6.8 wire price.
Outer framing is serialized here. This is a capacity calculation for a defined
payment template, not a Bitcoin Core acceptance or verification-time test.
"""

import hashlib
import json
import struct

import oqs


BLOCK_WU = 4_000_000
STANDARD_TX_WU = 400_000
R623_CHECKS = 496
# Turn 58: 2,658 WU for a reference input with a 2,420-byte signature.
ML_REF_WU = 2658
ML_SIG_B = 2420
ML_PK_B = 1312
# One ordinary P2TR payment output. Use the secp256k1 generator's x coordinate.
PAYOUT_SCRIPT = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def compact(n):
    if not 0 <= n <= 0xffffffffffffffff:
        raise ValueError(n)
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise AssertionError(n)


def item(data):
    return compact(len(data)) + data


def txout(amount, script):
    return struct.pack('<Q', amount) + item(script)


def coinbase_weight():
    # BIP34 height 900,000 fits a positive three-byte CScriptNum.
    height_push = item((900000).to_bytes(3, 'little'))
    txin = bytes(32) + bytes.fromhex('ffffffff') + item(height_push) + bytes.fromhex('ffffffff')
    # The reserved value and digest occupy fixed widths. The digest is a size fixture.
    commitment = bytes.fromhex('6a24aa21a9ed') + bytes(32)
    outputs = compact(2) + txout(312500000, PAYOUT_SCRIPT) + txout(0, commitment)
    version = struct.pack('<I', 2)
    body = compact(1) + txin + outputs
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + bytes.fromhex('0001') + body + compact(1) + item(bytes(32)) + locktime
    return 3 * len(stripped) + len(full)


def reference_weight(sig_len):
    # Subtract the old framed signature and insert the new framed signature.
    return ML_REF_WU - ML_SIG_B - len(compact(ML_SIG_B)) + sig_len + len(compact(sig_len))


def slh_fixture():
    aliases = {'SLHDSASHA2128S', 'SLHDSAPURESHA2128S'}
    enabled = sorted(oqs.get_enabled_sig_mechanisms())
    names = [name for name in enabled if ''.join(c for c in name.upper() if c.isalnum()) in aliases]
    if not names:
        raise RuntimeError('Pure SHA2-128s unavailable. Enabled SLH names: ' + repr([n for n in enabled if 'SLH' in n.upper()]))
    message = hashlib.sha256(b'Sitoshi Surveyor SLH anchor wire fixture v1').digest()
    with oqs.Signature(names[0]) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
        assert signer.verify(message, sig, pk)
        assert not signer.verify(bytes([message[0] ^ 1]) + message[1:], sig, pk)
    assert (len(pk), len(sig)) == (32, 7856)
    return names[0], len(pk), len(sig)


def payment_weight(n, ref_wu, disclosure_wu, each_key_distinct):
    if n <= 0:
        raise ValueError(n)
    # Per-input wire prices already include the stripped input and its witness.
    # Add version, both vector counts, one payout, locktime and marker/flag once.
    outer = struct.pack('<I', 2) + compact(n) + compact(1) + txout(100000, PAYOUT_SCRIPT) + bytes(4)
    disclosures = n if each_key_distinct else 1
    return 4 * len(outer) + 2 + n * ref_wu + disclosures * disclosure_wu


def solve(ref_wu, disclosure_wu, each_key_distinct, tx_cap, coinbase_wu):
    highest = BLOCK_WU // ref_wu + 1
    prices = [0] + [payment_weight(k, ref_wu, disclosure_wu, each_key_distinct) for k in range(1, highest + 1)]
    largest_tx = max(k for k in range(1, highest + 1) if prices[k] <= tx_cap)
    # Removing any one payment leaves a smaller instance of the same problem.
    # best[n] therefore minimizes total payment WU over every valid partition.
    best = [0]
    last = [0]
    for n in range(1, highest + 1):
        cost, k = min((best[n - k] + prices[k], k) for k in range(1, min(n, largest_tx) + 1))
        best.append(cost)
        last.append(k)

    fixed_min = 4 * (80 + len(compact(1))) + coinbase_wu
    assert all(best[n] > best[n - 1] for n in range(1, len(best)))
    capacity = max(n for n, cost in enumerate(best) if fixed_min + cost <= BLOCK_WU)
    assert capacity < highest
    groups = []
    remaining = capacity
    while remaining:
        k = last[remaining]
        groups.append(k)
        remaining -= k
    # The DP used the smallest possible block transaction-count prefix. A fitting
    # partition with that prefix attains the lower bound. Larger prefixes can
    # only increase the cost of the excluded spend.
    actual_fixed = 4 * (80 + len(compact(1 + len(groups)))) + coinbase_wu
    assert actual_fixed == fixed_min
    used = actual_fixed + sum(prices[k] for k in groups)
    next_lower_bound = fixed_min + best[capacity + 1]
    assert sum(groups) == capacity and all(prices[k] <= tx_cap for k in groups)
    assert used == fixed_min + best[capacity] <= BLOCK_WU < next_lower_bound
    return {
        'max_checks': capacity,
        'payment_inputs_per_tx': sorted(groups, reverse=True),
        'first_key_disclosures': capacity if each_key_distinct else len(groups),
        'used_block_WU': used,
        'unused_block_WU': BLOCK_WU - used,
        'one_more_check_minimum_block_WU': next_lower_bound,
        'old_to_template_check_count_ratio': {'numerator': R623_CHECKS, 'denominator': capacity},
    }


def main():
    assert [len(compact(i)) for i in (252, 253, 65535, 65536)] == [1, 3, 3, 5]
    assert len(PAYOUT_SCRIPT) == 34
    assert reference_weight(ML_SIG_B) + ML_PK_B + len(compact(ML_PK_B)) == 3973
    name, pk_len, sig_len = slh_fixture()
    ref_wu = reference_weight(sig_len)
    disclosure_wu = pk_len + len(compact(pk_len))
    input_only = {'shared_reference_upper_bound': BLOCK_WU // ref_wu, 'all_first_use_upper_bound': BLOCK_WU // (ref_wu + disclosure_wu)}
    assert ref_wu == 8094 and tuple(input_only.values()) == (494, 492)
    cb = coinbase_weight()
    results = {}
    for label, cap in [('consensus_weight', BLOCK_WU), ('standard_tx_weight', STANDARD_TX_WU)]:
        results[label] = {mode: solve(ref_wu, disclosure_wu, distinct, cap, cb) for mode, distinct in [('one_disclosed_key_per_tx', False), ('distinct_key_per_input', True)]}
    for mode in results['consensus_weight']:
        assert results['standard_tx_weight'][mode]['max_checks'] <= results['consensus_weight'][mode]['max_checks']
    print(json.dumps({'status': 'PASS', 'mechanism': name, 'signature_B': sig_len, 'public_key_B': pk_len, 'reference_input_WU': ref_wu, 'first_use_input_WU': ref_wu + disclosure_wu, 'coinbase_WU': cb, 'input_only': input_only, 'results': results, 'scope': 'One P2TR payout per sweep; coinbase has a payout and a witness commitment. Uses the council carrier input weights. Standard case applies the transaction weight limit only. CPU time, relay eligibility, miner template reserves and full-node acceptance are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
