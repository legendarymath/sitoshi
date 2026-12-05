import hashlib
import io
import json
import os
import tempfile
from contextlib import ExitStack
from pathlib import Path

import oqs


SCHEMES = ('ML-DSA-44', 'Falcon-padded-512', 'MAYO-2', 'SQIsign-p324-3')
INPUTS = 16
VERSION = (2).to_bytes(4, 'little')
LOCKTIME = bytes(4)
MARKER_FLAG = bytes((0, 1))
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_signed_key_reference_crossover.json'


def sha(data):
    return hashlib.sha256(data).digest()


def txid(data):
    return sha(sha(data))[::-1].hex()


def compact(n):
    if n < 253:
        return bytes((n,))
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes((prefix,)) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def read_exact(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise ValueError('truncated fixture')
    return data


def read_size(stream):
    prefix = read_exact(stream, 1)[0]
    if prefix < 253:
        return prefix
    raw = read_exact(stream, {253: 2, 254: 4, 255: 8}[prefix])
    value = int.from_bytes(raw, 'little')
    if compact(value) != bytes((prefix,)) + raw:
        raise ValueError('noncanonical CompactSize')
    return value


def check(condition, message):
    if not condition:
        raise ValueError(message)


def key_program(scheme, public_key):
    # Experimental witness-v2 program for this serialization fixture.
    commitment = sha(field(scheme.encode('ascii')) + field(public_key))
    return bytes((0x52, 32)) + commitment


def spend_body(programs):
    coins = []
    inputs = []
    for i, program in enumerate(programs):
        coin = (100_000).to_bytes(8, 'little') + field(program)
        coins.append(coin)
        outpoint = sha(b'Sitoshi fixture prevout' + bytes((i,)) + coin) + bytes(4)
        inputs.append(outpoint + bytes(1) + bytes.fromhex('fdffffff'))
    output_script = bytes((0x51, 32)) + sha(b'Sitoshi fixture destination')
    output = (1_599_000).to_bytes(8, 'little') + field(output_script)
    body = compact(len(inputs)) + b''.join(inputs) + compact(1) + output
    return body, b''.join(coins)


def digest(body, coins, index):
    tag = sha(b'Sitoshi/benchmark/key-reference/v1')
    return sha(tag + tag + sha(VERSION + body + LOCKTIME) + sha(coins) + index.to_bytes(4, 'little'))


def serialize(body, stacks):
    witness = b''.join(compact(2) + field(sig) + field(operand) for sig, operand in stacks)
    return VERSION + MARKER_FLAG + body + witness + LOCKTIME


def expand_wire(wire, body, programs, scheme):
    stream = io.BytesIO(wire)
    prefix = VERSION + MARKER_FLAG + body
    check(read_exact(stream, len(prefix)) == prefix, 'different transaction body')
    disclosures = {}
    expanded = []
    reference_count = 0
    for i, program in enumerate(programs):
        check(read_size(stream) == 2, 'expected two witness items')
        sig = read_exact(stream, read_size(stream))
        operand = read_exact(stream, read_size(stream))
        if len(operand) == 2:
            source = int.from_bytes(operand, 'little')
            check(source in disclosures, 'reference must name an earlier literal key')
            key = disclosures[source]
            reference_count += 1
        else:
            key = operand
            disclosures[i] = key
        check(key_program(scheme, key) == program, 'key does not match spent output')
        expanded.append((sig, key))
    check(read_exact(stream, 4) == LOCKTIME and not stream.read(1), 'bad transaction ending')
    return expanded, reference_count


def fixture(scheme, signers, keys, verifier, k):
    owners = [i % k for i in range(INPUTS)]
    programs = [key_program(scheme, keys[owner]) for owner in owners]
    body, coins = spend_body(programs)
    stripped = VERSION + body + LOCKTIME
    full = []
    referenced = []
    first = {}
    messages = [digest(body, coins, i) for i in range(INPUTS)]
    check(len(set(messages)) == INPUTS, 'input digest collision')
    for owner, message in zip(owners, messages):
        sig = signers[owner].sign(message)
        public_key = keys[owner]
        full.append((sig, public_key))
        if owner in first:
            operand = first[owner].to_bytes(2, 'little')
        else:
            first[owner] = len(referenced)
            operand = public_key
        referenced.append((sig, operand))

    full_wire = serialize(body, full)
    ref_wire = serialize(body, referenced)
    literals, zero = expand_wire(full_wire, body, programs, scheme)
    expanded, refs = expand_wire(ref_wire, body, programs, scheme)
    check(zero == 0 and refs == INPUTS - k, 'wrong disclosure count')
    check(literals == expanded and serialize(body, expanded) == full_wire, 'signed wire round trip failed')
    check((full_wire == ref_wire) == (k == INPUTS), 'distinct-key endpoint failed')
    for i, (sig, key) in enumerate(expanded):
        check(verifier.verify(messages[i], sig, key), 'signature failed after expansion')
    changed_body = body[:-1] + bytes((body[-1] ^ 1,))
    sig, key = expanded[0]
    check(not verifier.verify(digest(changed_body, coins, 0), sig, key), 'changed output accepted')
    if k == 2:
        wrong = referenced.copy()
        wrong[2] = (wrong[2][0], (1).to_bytes(2, 'little'))
        try:
            expand_wire(serialize(body, wrong), body, programs, scheme)
        except ValueError as exc:
            check(str(exc) == 'key does not match spent output', 'unexpected reference rejection')
        else:
            raise ValueError('wrong earlier key accepted')
    return {
        'distinct_keys': k, 'references': refs, 'stripped_bytes': len(stripped),
        'full_bytes': len(full_wire), 'reference_bytes': len(ref_wire),
        'full_wu': 3 * len(stripped) + len(full_wire),
        'reference_wu': 3 * len(stripped) + len(ref_wire),
        'txid': txid(stripped), 'full_wtxid': txid(full_wire), 'reference_wtxid': txid(ref_wire),
    }


def benchmark():
    results = {}
    for scheme in SCHEMES:
        with ExitStack() as stack:
            verifier = stack.enter_context(oqs.Signature(scheme))
            signers = [stack.enter_context(oqs.Signature(scheme)) for _ in range(INPUTS)]
            keys = [signer.generate_keypair() for signer in signers]
            check(len(set(keys)) == INPUTS and all(len(key) > 2 for key in keys), 'invalid key pool')
            results[scheme] = [fixture(scheme, signers, keys, verifier, k) for k in range(1, INPUTS + 1)]
    baseline = results['ML-DSA-44']
    lighter = {}
    for scheme, rows in results.items():
        lighter[scheme] = {}
        for metric in ('full_wu', 'reference_wu'):
            counts = []
            for row, control in zip(rows, baseline, strict=True):
                check(row['distinct_keys'] == control['distinct_keys'] and row['stripped_bytes'] == control['stripped_bytes'], 'unmatched control')
                if row[metric] < control[metric]:
                    counts.append(row['distinct_keys'])
            lighter[scheme][metric] = counts
    check(all(not counts for counts in lighter['ML-DSA-44'].values()), 'baseline tie counted as a saving')
    return {
        'schema_version': 1, 'inputs': INPUTS, 'outputs': 1,
        'source_sha256': sha(Path(__file__).read_bytes()).hex(),
        'fixture': 'Synthetic prevouts, reusable keys, two-item witness [signature, public key or uint16le earlier disclosure index]. Fixture-specific digest binds stripped transaction, all spent outputs and input index. Measures BIP-141 serialization weight. No Core admission or R6.20 charged-weight claim.',
        'key_assignment': 'input index modulo distinct key count',
        'strictly_lighter_than_ml_dsa_44_at_key_counts': lighter, 'measurements': results,
    }


def main():
    report = benchmark()
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as tmp:
        temp_path = Path(tmp.name)
    try:
        temp_path.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        check(json.loads(temp_path.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'dataset_sha256': sha(DATASET.read_bytes()).hex(), 'strictly_lighter_at': report['strictly_lighter_than_ml_dsa_44_at_key_counts']}, sort_keys=True))


if __name__ == '__main__':
    main()
