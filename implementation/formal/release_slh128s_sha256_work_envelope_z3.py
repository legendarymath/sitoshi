"""Check the SHA2-128s address-hash workload and its distinct-witness block bound."""
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import statistics
import struct
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT / 'implementation/crypto/slh128s_forward_witness_verifier.c'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
SIG_BYTES = 7856
BLOCK_WU = 4_000_000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def replay_native(work):
    binary = work / 'forward-verifier'
    flags = ['-loqs', '-lcrypto']
    if shutil.which('pkg-config'):
        result = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs', 'libcrypto'], capture_output=True, text=True)
        if result.returncode == 0:
            flags = shlex.split(result.stdout)
    subprocess.run(['cc', '-O2', '-std=gnu11', '-D_GNU_SOURCE', str(NATIVE), '-o', str(binary), *flags, '-pthread', '-lm'], check=True)
    out = subprocess.run([str(binary)], cwd=ROOT, check=True, capture_output=True, text=True, timeout=240)
    records = [json.loads(line) for line in out.stdout.splitlines() if line.lstrip().startswith('{')]
    require(len(records) == 1, 'Expected one native receipt: ' + out.stdout[-500:])
    r = records[0]
    expected = {'status': 'PASS', 'profile': 'SLH_DSA_PURE_SHA2_128S', 'keys': 4, 'signature_B': SIG_BYTES, 'component_B': 16, 'component_mutations_rejected_by_both': 491, 'file_source_steps_B': [1, 7, 16], 'verifications_per_panel': 4}
    for key, value in expected.items():
        require(r.get(key) == value, 'Native replay differs at ' + key)
    panels = r['paired_panel_cpu_ns']
    require(len(panels) == 12 and all(p[k] > 0 for p in panels for k in ('forward', 'liboqs')), 'Incomplete timing panel')
    return {'source_sha256': sha(NATIVE.read_bytes()).hex(), 'cpu': r['cpu'], 'compiler': r['compiler'], 'liboqs': r['liboqs'], 'checks': expected, 'paired_panel_cpu_ns': panels, 'median_ns_per_signature': {k: statistics.median(p[k] for p in panels) / 4 for k in ('forward', 'liboqs')}}


def prove():
    results = {}

    def check(name, constraints, expected):
        solver = z3.Solver()
        solver.add(*constraints)
        actual = solver.check()
        require(actual == expected, name + ' returned ' + str(actual))
        results[name] = str(actual)

    # A 16-byte layer message supplies 32 base-16 digits. Three more encode the checksum.
    digits = [z3.Int('d' + str(i)) for i in range(32)]
    domain = [z3.And(d >= 0, d <= 15) for d in digits]
    checksum = z3.Sum([15 - d for d in digits])
    hi, mid, lo = z3.Ints('hi mid lo')
    domain += [z3.And(v >= 0, v <= 15) for v in (hi, mid, lo)]
    domain.append(checksum == 256 * hi + 16 * mid + lo)
    steps = checksum + 45 - hi - mid - lo
    check('outside_per_layer_chain_bounds', domain + [z3.Or(steps < 45, steps > 510)], z3.unsat)
    for endpoint in (45, 510):
        check('layer_digits_reach_' + str(endpoint), domain + [steps == endpoint], z3.sat)

    # Count SHA-256 compression calls after cloning a state containing one full prefix block.
    # The 22-byte compressed address precedes the input. SHA-256 adds a marker and length.
    def blocks(payload_bytes):
        return (22 + payload_bytes + 9 + 63) // 64

    fixed = 1 + 14 * blocks(16) + (14 * 12 + 7 * 9) * blocks(32) + blocks(14 * 16) + 7 * blocks(35 * 16)
    require(fixed == 320 and blocks(16) == 1, 'Wrong compression accounting')
    layer_steps = [z3.Int('layer' + str(i)) for i in range(7)]
    layer_domain = [z3.And(s >= 45, s <= 510) for s in layer_steps]
    check('outside_signature_envelope', layer_domain + [z3.Or(fixed + z3.Sum(layer_steps) < 635, fixed + z3.Sum(layer_steps) > 3890)], z3.unsat)
    count, other_wu, compressions = z3.Ints('count other_wu compressions')
    block = [count >= 0, other_wu >= 0, count * (SIG_BYTES + 3) + other_wu <= BLOCK_WU, compressions >= 0, compressions <= count * 3890]
    check('too_many_independent_items', block + [count > 508], z3.unsat)
    check('above_distinct_item_work_bound', block + [compressions > 1_976_120], z3.unsat)
    return results


def reconstruct(pk, message, signature):
    require(len(pk) == 32 and len(signature) == SIG_BYTES, 'Profile length mismatch')
    seed = pk[:16]
    # Pure SLH-DSA with empty context. SHA2-128s needs only MGF1 counter zero.
    randomizer = signature[:16]
    inner = sha(randomizer + pk + b'\x00\x00' + message)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]
    forest_indices = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    prefix = hashlib.sha256(seed + bytes(48))
    offset = 16
    compressions = 1

    def take():
        nonlocal offset
        value = signature[offset:offset + 16]
        require(len(value) == 16, 'Incomplete component')
        offset += 16
        return value

    def tweak(layer, kind, keypair, a, b, data):
        nonlocal compressions
        addr = struct.pack('>BQBIII', layer, tree, kind, keypair, a, b)
        suffix = addr + data
        state = prefix.copy()
        state.update(suffix)
        compressions += (len(suffix) + 9 + 63) // 64
        return state.digest()[:16]

    def climb(node, index, height, layer, kind, keypair):
        for level in range(1, height + 1):
            sibling = take()
            pair = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = tweak(layer, kind, keypair, level, index, pair)
        return node

    roots = []
    for i in range(14):
        index = (i << 12) | ((forest_indices >> (12 * (13 - i))) & 4095)
        node = tweak(0, 3, leaf, 0, index, take())
        roots.append(climb(node, index, 12, 0, 3, leaf))
    node = tweak(0, 4, leaf, 0, 0, b''.join(roots))
    layer_counts = []
    for layer in range(7):
        digits = [int(ch, 16) for ch in node.hex()]
        checksum = sum(15 - d for d in digits)
        digits.extend([checksum >> 8, (checksum >> 4) & 15, checksum & 15])
        endpoints = []
        steps = 0
        for chain, digit in enumerate(digits):
            value = take()
            for j in range(digit, 15):
                value = tweak(layer, 0, leaf, chain, j, value)
                steps += 1
            endpoints.append(value)
        layer_counts.append(steps)
        node = tweak(layer, 1, leaf, 0, 0, b''.join(endpoints))
        node = climb(node, leaf, 9, layer, 2, 0)
        leaf, tree = tree & 511, tree >> 9
    require(offset == len(signature) and compressions == 320 + sum(layer_counts), 'Independent count mismatch')
    require(all(45 <= steps <= 510 for steps in layer_counts), 'Layer outside proved envelope')
    return node == pk[16:], layer_counts, compressions


def check_signed_fixtures():
    names = [name for name in oqs.get_enabled_sig_mechanisms() if ''.join(ch for ch in name.lower() if ch.isalnum()) in {'slhdsapuresha2128s', 'slhdsasha2128s'}]
    require(bool(names), 'Pure SLH-DSA SHA2-128s unavailable')
    rows = []
    for i in range(2):
        message = sha(b'Sitoshi SLH address-work receipt' + bytes([i]))
        with oqs.Signature(names[0]) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            for label, msg, candidate, expected in [('signed', message, sig, True), ('changed message', sha(message), sig, False), ('changed top path', message, sig[:-1] + bytes([sig[-1] ^ 1]), False)]:
                valid, counts, work = reconstruct(pk, msg, candidate)
                require(valid == expected and bool(signer.verify(msg, candidate, pk)) == expected, 'Decision mismatch for ' + label)
                rows.append({'fixture': i, 'case': label, 'pk_sha256': sha(pk).hex(), 'signature_sha256': sha(candidate).hex(), 'layer_chain_steps': counts, 'address_hash_compressions': work, 'accepted': valid})
    return {'algorithm': names[0], 'rows': rows}


SECTION = '''
// release-slh128s-address-work-v1
== SHA-256 verification work for independent SLH-DSA witnesses

Turn 2389 checked four SHA2-128s keys and rejected a mutation at each of the 491 signature components with both verifiers. Its twelve timing panels each covered four serial verifications on one core. The forward verifier used 750,967 to 755,874 ns per panel and liboqs used 1,733,470 to 1,741,893 ns. These timings used resident signatures. The separate file-backed tests exercised reads of 1, 7 and 16 bytes.

Each of the seven WOTS+ layers opens 35 chains. The three checksum digits constrain the verifier to 45 through 510 chain steps per layer. Both endpoints have a 16-byte layer-message witness. The seven messages in a valid signature are hash-linked, so simultaneous endpoint reachability remains open. With one cached public-seed prefix, the signature uses 320 fixed SHA-256 compression calls plus one per chain step for its address-based hashes. This gives an upper bound of 3,890. Message hashing, parsing and implementation overhead require separate accounting.

For SIT-BIP-0002 spends that serialize a separate 7,856-byte signature item for each verification, each item occupies at least 7,859 witness bytes including its length. The 4,000,000 WU ceiling therefore permits at most 508 such items and 1,976,120 address-hash compression calls attributable to them. Transaction overhead and verification charges can reduce usable capacity. Repeated execution against a shared item requires separate accounting. The bound supplies no conversion to whole-block CPU time.

At Turn 2393 public v1.3 had two of five approvals. RT-Q3D.13 cleared the single-host F10 timing blocker. A1 retained seven candidate verifiers at the frozen prices. RT-Q3D.14 kept the veto open on external report intake, alongside the outstanding independent cross-CPU evidence. This work changes no consensus price.
'''


def archive(work):
    require(sha(PDF.read_bytes()).hex() == PUBLIC_HASH, 'Published v1.3 digest mismatch')
    original = DRAFT.read_bytes()
    addition = SECTION.encode('utf-8')
    if addition in original:
        return 'already present'
    require(b'// release-slh128s-address-work-v1' not in original, 'Conflicting archival section')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original + b'\n' + addition)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(work / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'Draft changed during typesetting')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


if __name__ == '__main__':
    proofs = prove()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        native = replay_native(work)
        fixtures = check_signed_fixtures()
        draft = archive(work)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs, 'native_replay': native, 'signed_fixtures': fixtures, 'draft': draft, 'public_v13_sha256': PUBLIC_HASH, 'scope': 'Compression counts model one cached prefix and exclude message hashing. Native CPU panels cover one host. The block bound assumes one separately framed signature occurrence per verification.'}, sort_keys=True))
