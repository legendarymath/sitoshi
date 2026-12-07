"""Check exact reuse of an accepted SLH-DSA-SHA2-128s top XMSS statement.

The cache is local to a verification panel. It holds exact byte strings. Every
payment still evaluates H_msg, FORS and the first six XMSS layers. Measurements
count address-hash compression work with the public-seed prefix precomputed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
PUBLIC = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
PROFILE = 'SLH_DSA_PURE_SHA2_128S'
N = 16
WOTS_BYTES = 35 * N
LAYER_BYTES = WOTS_BYTES + 9 * N
SIGNATURE_BYTES = 7856
MARKER = '// release-slh128s-top-verification-cache-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def integer(data):
    return int.from_bytes(data, 'big')


def word(value):
    return value.to_bytes(4, 'big')


def address(layer, tree, kind, keypair, height_or_chain, index_or_step):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
            + word(keypair) + word(height_or_chain) + word(index_or_step))


class AddressHash:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))
        self.count_top = False
        self.top_blocks = 0

    def __call__(self, addr, value):
        context = self.prefix.copy()
        context.update(addr)
        context.update(value)
        if self.count_top:
            self.top_blocks += (len(addr) + len(value) + 9 + 63) // 64
        return context.digest()[:N]


def merkle(h, node, path, layer, tree, kind, keypair, index):
    for height, offset in enumerate(range(0, len(path), N), 1):
        sibling = path[offset:offset + N]
        children = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = h(address(layer, tree, kind, keypair, height, index), children)
    return node


def fors(h, digest, sig, tree, leaf):
    roots = bytearray()
    digits = integer(digest)
    for i in range(14):
        local_index = (digits >> (12 * (13 - i))) & 4095
        index = (i << 12) + local_index
        start = i * 13 * N
        node = h(address(0, tree, 3, leaf, 0, index), sig[start:start + N])
        path = sig[start + N:start + 13 * N]
        roots.extend(merkle(h, node, path, 0, tree, 3, leaf, index))
    return h(address(0, tree, 4, leaf, 0, 0), roots)


def xmss(h, message, sig, layer, tree, leaf):
    digits = [digit for b in message for digit in (b >> 4, b & 15)]
    checksum = sum(15 - digit for digit in digits)
    digits.extend((checksum >> shift) & 15 for shift in (8, 4, 0))
    endpoints = bytearray()
    for chain, digit in enumerate(digits):
        node = sig[chain * N:(chain + 1) * N]
        for step in range(digit, 15):
            node = h(address(layer, tree, 0, leaf, chain, step), node)
        endpoints.extend(node)
    node = h(address(layer, tree, 1, leaf, 0, 0), endpoints)
    return merkle(h, node, sig[WOTS_BYTES:], layer, tree, 2, 0, leaf)


class AcceptedTop:
    def __init__(self, capacity):
        require(capacity > 0, 'cache capacity')
        self.capacity = capacity
        self.entries = {}

    def remember(self, key):
        if key in self.entries:
            return
        if len(self.entries) == self.capacity:
            del self.entries[next(iter(self.entries))]
        self.entries[key] = True


def verify(pk, message, sig, cache=None):
    if len(pk) != 32 or len(sig) != SIGNATURE_BYTES:
        return False, False, 0
    randomizer = sig[:N]
    inner = sha(randomizer + pk + b'\x00\x00' + message)
    digest = sha(randomizer + pk[:N] + inner + word(0))[:30]
    tree = integer(digest[21:28]) & ((1 << 54) - 1)
    leaf = integer(digest[28:30]) & 511
    h = AddressHash(pk[:N])
    offset = N + 14 * 13 * N
    node = fors(h, digest[:21], sig[N:offset], tree, leaf)
    for layer in range(6):
        node = xmss(h, node, sig[offset:offset + LAYER_BYTES], layer, tree, leaf)
        offset += LAYER_BYTES
        leaf, tree = tree & 511, tree >> 9
    suffix = sig[offset:]
    require(tree == 0 and len(suffix) == LAYER_BYTES, 'top layer framing')
    key = (pk, leaf, node, suffix)
    if cache is not None and key in cache.entries:
        return True, True, 0
    h.count_top = True
    accepted = xmss(h, node, suffix, 6, 0, leaf) == pk[N:]
    if accepted and cache is not None:
        cache.remember(key)
    return accepted, False, h.top_blocks


def solve(label, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{label}: expected {expected}, got {actual}')
    return str(actual)


def proofs():
    # An arbitrary cache slot represents any retained entry. The key denotes
    # the complete exact tuple in verify(). Good is the uncached top verdict.
    key_sort = z3.DeclareSort('CompleteTopStatement')
    good = z3.Function('GoodTop', key_sort, z3.BoolSort())
    old, new, query = z3.Consts('old new query', key_sort)
    occupied, replace, evict = z3.Bools('occupied replace evict')
    invariant = z3.Implies(occupied, good(old))
    insert = z3.And(replace, good(new))
    next_used = z3.Or(insert, z3.And(occupied, z3.Not(evict)))
    next_key = z3.If(insert, new, old)
    hit = z3.And(next_used, next_key == query)
    facts = {'empty_cache_invalid_slot': solve('empty', [z3.BoolVal(False), z3.Not(good(old))], z3.unsat),
             'bad_slot_after_update': solve('update', [invariant, next_used, z3.Not(good(next_key))], z3.unsat),
             'changed_verdict': solve('verdict', [invariant, z3.Or(hit, good(query)) != good(query)], z3.unsat)}
    # s is the sum of unused steps in the 32 message chains. The other
    # three chains encode s in hexadecimal. Address T_35 costs ten blocks
    # after the cached prefix. Each of nine binary parents costs one.
    s = z3.Int('checksum')
    digit_sum = s / 256 + (s / 16) % 16 + s % 16
    cost = s + 45 - digit_sum + 10 + 9
    domain = [s >= 0, s <= 32 * 15]
    facts['outside_saved_work_interval'] = solve('work interval', domain + [z3.Or(cost < 64, cost > 529)], z3.unsat)
    facts['all_ff_input_lower_endpoint'] = solve('lower endpoint', [s == 0, cost == 64], z3.sat)
    facts['all_00_input_upper_endpoint'] = solve('upper endpoint', [s == 480, cost == 529], z3.sat)
    # Check both endpoints against actual hash invocations in the XMSS code.
    for value, expected in [(255, 64), (0, 529)]:
        meter = AddressHash(bytes(N))
        meter.count_top = True
        xmss(meter, bytes([value]) * N, bytes(LAYER_BYTES), 6, 0, 0)
        require(meter.top_blocks == expected, 'instrumented endpoint mismatch')
    return facts


def make_panel(shared, count):
    rows = []
    with oqs.Signature(PROFILE) as signer:
        for i in range(count):
            if i == 0 or not shared:
                pk = bytes(signer.generate_keypair())
            msg = sha(b'Sitoshi SLH top cache panel v1' + bytes([shared]) + word(i))
            rows.append((pk, msg, bytes(signer.sign(msg))))
    require(len({r[1] for r in rows}) == count, 'repeated payment digest')
    require(len({r[0] for r in rows}) == (1 if shared else count), 'key layout')
    return rows


def measure(rows, oracle):
    cache = AcceptedTop(64)
    saved = []
    cold_total = warm_total = 0
    for pk, msg, sig in rows:
        require(oracle.verify(msg, sig, pk), 'liboqs rejected generated payment')
        cold, _, full = verify(pk, msg, sig)
        warm, hit, used = verify(pk, msg, sig, cache)
        require(cold and warm and 64 <= full <= 529, 'independent verification')
        require(used == (0 if hit else full), 'compression accounting')
        cold_total += full
        warm_total += used
        if hit:
            saved.append(full)
    require(cold_total - warm_total == sum(saved), 'panel accounting')
    require(len(cache.entries) <= cache.capacity, 'cache bound')
    return {'payments': len(rows), 'distinct_payment_hits': len(saved), 'uncached_top_blocks': cold_total,
            'cached_top_blocks': warm_total, 'avoided_top_blocks': sum(saved),
            'observed_saving_per_hit': [min(saved), max(saved)] if saved else None}


def flip(value, index):
    data = bytearray(value)
    data[index] ^= 1
    return bytes(data)


def controls(rows, oracle):
    cache = AcceptedTop(1)
    pk, msg, sig = rows[0]
    require(verify(pk, msg, sig, cache)[:2] == (True, False), 'cold control')
    require(verify(pk, msg, sig, cache) == (True, True, 0), 'exact replay')
    cases = [(pk, flip(msg, 0), sig), (flip(pk, 0), msg, sig), (flip(pk, 31), msg, sig)]
    for i in [0, N, SIGNATURE_BYTES - LAYER_BYTES - 1, SIGNATURE_BYTES - LAYER_BYTES, SIGNATURE_BYTES - 1]:
        cases.append((pk, msg, flip(sig, i)))
    for candidate_pk, candidate_msg, candidate_sig in cases:
        require(not oracle.verify(candidate_msg, candidate_sig, candidate_pk), 'liboqs mutation control')
        require(verify(candidate_pk, candidate_msg, candidate_sig, cache)[:2] == (False, False), 'warm mutation control')
    for bad_length in (sig[:-1], sig + b'\x00'):
        require(verify(pk, msg, bad_length, cache) == (False, False, 0), 'signature length boundary')
    require(verify(pk, msg, sig, cache) == (True, True, 0), 'failed checks changed accepted cache')
    require(verify(*rows[1], cache)[:2] == (True, False), 'second independent key')
    require(verify(pk, msg, sig, cache)[:2] == (True, False), 'eviction failed')
    return {'oracle_checked_mutations': len(cases), 'length_controls': 2, 'exact_replay': True, 'capacity_one_eviction': True}


def check_public():
    release = ROOT / 'specs/releases'
    name = 'Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256((release / name).read_bytes()).hexdigest() == PUBLIC, 'public v1.3 digest')
    lines = (release / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC in line.lower() and name in line for line in lines), 'v1.3 manifest entry')


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    if MARKER.encode() in before:
        return 'already recorded'
    shared = result['shared_key']
    text = f'''\n\n{MARKER}
== SLH-DSA verification across independent payments

For SLH-DSA-SHA2-128s, the last XMSS layer has tree address zero. After checking FORS and six XMSS layers, a verifier can look up the complete public key, the top leaf index, the computed child root and all 704 bytes of the top signature. A verifier that has already accepted this exact tuple can reuse that verdict. Each input still binds its own payment digest through the lower layers. The cache starts empty and holds at most 64 accepted tuples.

Turn 2395 measured 58,724 fewer relay bytes for 256 signatures from one key. The separate verifier experiment leaves witness serialization unchanged. On its first archived run, {shared['distinct_payment_hits']} of 64 distinct payments from one key hit the cache, avoiding {shared['avoided_top_blocks']} top-layer SHA-256 compressions. All 16 independently keyed payments missed. Each hit avoids 64 to 529 compressions when the public-seed prefix is cached. The bound counts WOTS chains, endpoint compression and nine Merkle parents. Lookup, copying and whole-node CPU time remain unmeasured. The panel uses synthetic payment digests and fresh liboqs keys.

The SIT-BIP-0002 charge remains under review. F10 passed the single-host timing gate in Turn 2385, and A1 retained seven candidate verifiers in Turn 2390. The external-report intake veto and independent cross-CPU evidence remain open. A cold or independently keyed block receives no assumed cache credit.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Place the temporary source next to the original so relative asset
        # paths keep their meaning. Preserve the live draft until compilation.
        fd, name = tempfile.mkstemp(suffix='.typ', dir=draft.parent)
        stage = Path(name)
        try:
            with os.fdopen(fd, 'wb') as stream:
                stream.write(before + text.encode('utf-8'))
            stage.chmod(draft.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(tmp) / 'check.pdf')], check=True, cwd=ROOT)
            require(draft.read_bytes() == before, 'draft changed during compilation')
            os.replace(stage, draft)
        finally:
            stage.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    check_public()
    formal = proofs()
    shared = make_panel(True, 64)
    independent = make_panel(False, 16)
    with oqs.Signature(PROFILE) as oracle:
        result = {'proofs': formal, 'shared_key': measure(shared, oracle), 'independent_keys': measure(independent, oracle),
                  'controls': controls(independent, oracle), 'public_v13_sha256': PUBLIC, 'z3': z3.get_version_string()}
    require(result['independent_keys']['distinct_payment_hits'] == 0, 'cross-key reuse')
    result['scope'] = 'Exact top-layer SHA-256 compression count. Fresh randomized keys and signatures can change the hit count. No block timing or evidence for lowering a consensus charge.'
    result['draft'] = archive(result) if args.update_draft else 'verification only'
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
