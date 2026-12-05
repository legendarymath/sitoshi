from __future__ import annotations

import argparse
import hashlib
import json
import os
import stat
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
PACKED = 'implementation/crypto/hd_recovery_packed_master_hmac.py'
RETENTION = 'implementation/formal/release_confirmation_depth_retention_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
DIGESTS = {
    PACKED: 'c5fe0c551b1617a716063f8d33e69a98db9b8b633938954f1a219e0b1dd78797',
    RETENTION: '2bac76382f6dc0953d80317c9a5d7eded9092056a1053b5520f823caa1ca9b7f',
}
LIMIT = 4_000_000
ZERO32 = bytes(32)
VERIFY = 'python3 implementation/formal/release_packed_hd_block_budget_z3.py'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def replay(path):
    digest = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
    require(digest == DIGESTS[path], f'Source changed since the council receipt: {path}')
    run = subprocess.run([sys.executable, path], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True, timeout=150)
    decoder = json.JSONDecoder()
    for pos, char in enumerate(run.stdout):
        if char == '{':
            try:
                report, _ = decoder.raw_decode(run.stdout, pos)
            except ValueError:
                continue
            if isinstance(report, dict) and report.get('result') == 'PASS' and report.get('verify_cmd', '').endswith(path):
                return report
    raise ValueError(f'No passing report for {path}')


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for prefix, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if 0 <= n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize out of range')


def vector(data):
    return compact(len(data)) + data


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def make_tx(coin, script_pubkey, witness):
    version = struct.pack('<I', 2)
    inputs = b'\x01' + coin + b'\xff' * 4
    outputs = b'\x01' + struct.pack('<Q', 0) + vector(script_pubkey)
    locktime = bytes(4)
    stack = compact(len(witness)) + b''.join(vector(item) for item in witness)
    stripped = version + inputs + outputs + locktime
    full = version + b'\x00\x01' + inputs + outputs + stack + locktime
    return stripped, full


def wire(proof_size, extra=None):
    # Opaque stand-ins measure framing. Proof verification is performed by the pinned producer.
    items = [bytes(proof_size)]
    if extra is not None:
        items.append(bytes(extra))
    prevout = b'\x11' * 32 + bytes(4) + vector(b'')
    spend, spend_wit = make_tx(prevout, b'\x51\x20' + b'\x22' * 32, items)
    witness_root = hash256(ZERO32 + hash256(spend_wit))
    commitment = bytes.fromhex('6a24aa21a9ed') + hash256(witness_root + ZERO32)
    height_script = vector((840000).to_bytes(3, 'little'))
    coinbase_input = ZERO32 + b'\xff' * 4 + vector(height_script)
    cb, cb_wit = make_tx(coinbase_input, commitment, [ZERO32])
    tx_root = hash256(hash256(cb) + hash256(spend))
    header = struct.pack('<I', 4) + ZERO32 + tx_root + bytes(12)
    require(len(header) == 80, 'header length')
    prefix = header + compact(2)
    stripped = len(prefix + cb + spend)
    total = len(prefix + cb_wit + spend_wit)
    return {'stripped_block_bytes': stripped, 'total_block_bytes': total,
            'block_wu': 3 * stripped + total, 'tx_wu': 3 * len(spend) + len(spend_wit)}


def prefix_width(n):
    return z3.If(n < 253, 1, z3.If(n < 65536, 3, z3.If(n < 2**32, 5, 9)))


def solver_check(constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'Expected {expected}, got {result}')
    return str(result)


def budget(size):
    base = wire(size)
    remaining = LIMIT - base['block_wu']
    require(remaining > 0, 'First transcript exceeds fixture budget')
    # Weight is monotone in extra payload size, including across CompactSize transitions.
    low, high = 0, remaining
    while low < high:
        mid = (low + high + 1) // 2
        if mid + len(compact(mid)) <= remaining:
            low = mid
        else:
            high = mid - 1
    maximum = low
    at_limit, next_byte = wire(size, maximum), wire(size, maximum + 1)
    require(at_limit['block_wu'] == LIMIT and next_byte['block_wu'] == LIMIT + 1, 'wire cutoff mismatch')
    for length in [0, 252, 253, 65535, 65536, maximum, maximum + 1]:
        width = z3.simplify(prefix_width(z3.IntVal(length))).as_long()
        require(wire(size, length)['block_wu'] == base['block_wu'] + length + width, f'wire/model disagreement at {length}')
    extra = z3.Int('additional_payload_bytes')
    fits = base['block_wu'] + extra + prefix_width(extra) <= LIMIT
    checks = {
        'reported_payload_fits': solver_check([extra == maximum, fits], z3.sat),
        'larger_payload_fits': solver_check([extra > maximum, extra < 2**64, fits], z3.unsat),
        'two_full_transcripts_fit_even_without_framing': solver_check([extra >= 0, 2 * size + extra <= LIMIT], z3.unsat),
    }
    return {'one_item': base, 'remaining_wu': remaining, 'max_second_payload_bytes': maximum,
            'at_cutoff': at_limit, 'one_byte_over': next_byte, 'z3': checks}


def stage(section):
    begin = '// BEGIN release-packed-hd-block-budget\n'
    end = '// END release-packed-hd-block-budget\n'
    old = DRAFT.read_bytes()
    body = old.decode('utf-8')
    require(body.count(begin) == body.count(end) and body.count(begin) <= 1, 'ambiguous archival markers')
    block = begin + section + end
    if begin in body:
        first = body.index(begin)
        last = body.index(end, first) + len(end)
        candidate = body[:first] + block + body[last:]
    else:
        candidate = body.rstrip('\n') + '\n\n' + block
    with tempfile.TemporaryDirectory() as output, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        src = Path(temp.name)
        try:
            temp.write(candidate.encode('utf-8'))
            temp.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(src), str(Path(output) / 'check.pdf')], cwd=ROOT, check=True, timeout=90)
            require(DRAFT.read_bytes() == old, 'draft changed during verification')
            if candidate != body:
                os.chmod(src, stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(src, DRAFT)
        finally:
            temp.close()
            src.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    packed = replay(PACKED)
    size = packed['serialized_proof_bytes']
    controls = packed['rejection_controls']
    require((size, packed['repetitions'], packed['public_statement_bytes']) == (3307784, 219, 64), 'Turn 820 replay mismatch')
    require(set(controls) == {'changed_chain_code', 'changed_neighbor_word', 'changed_seed_share', 'changed_session', 'changed_view_commitment', 'trailing', 'truncated'}, 'Turn 820 controls changed')
    retention = replay(RETENTION)
    require('sit_bip_0102_unmined_signed_child_exact_copy_retained_histories_indistinguishable' in json.dumps(retention), 'missing original sweep retention case')
    require(wire(32601222)['tx_wu'] == 32601606, 'Turn 814 framing regression')
    result = budget(size)
    fixture = result['one_item']
    section = (
        '= Block space for the packed BIP32 master-chain-code proof\n\n'
        f'Turn 820 reproduced a {size:,}-byte transcript for the right half of the BIP32 master HMAC using 219 repetitions. '
        'Turn 812 measured 32,601,222 bytes for the earlier encoding. The packed verifier also receives a 64-byte public statement.\n\n'
        f'The packed transcript occupies {fixture["tx_wu"]:,} WU in a one-input, one-output transaction framing fixture. '
        f'With a block header, transaction count and witness-commitment coinbase, the fixture weighs {fixture["block_wu"]:,} WU. '
        f'That leaves {result["remaining_wu"]:,} WU. One more length-prefixed item in the same witness can carry {result["max_second_payload_bytes"]:,} bytes. '
        'Serializing one more payload byte crosses the block limit. Two complete packed transcripts exceed the limit even before framing.\n\n'
        'The weight fixture uses opaque payloads. It assigns no space to a separately transmitted public statement, hardened derivation proof, funded-outpoint binding or authorization script. '
        'Script admission, end-to-end ownership, zero knowledge and quantum soundness remain open.\n\n'
        'For detached wallet approvals, Turn 819 tested 24 payments across eight variants each. Restricting verified approver hash types to DEFAULT, ALL and ANYONECANPAY with ALL gave gated AS-3, gated AS-4 and AS-2r the same decisions in those trials. The drafts inspected in that turn still admitted SINGLE variants. The Red-Team veto remained open at that checkpoint.\n'
    )
    if args.stage_draft:
        stage(section)
    print(json.dumps({'result': 'PASS', 'source_sha256': DIGESTS, 'packed_proof_bytes': size,
                      'turn820_rejection_controls': controls, 'wallet_retention_replay': retention['result'],
                      'block_limit_wu': LIMIT, 'budget': result, 'draft_staged': args.stage_draft,
                      'scope': 'Serialized weight fixture with an opaque payload. No spend validation, funding, mining, or composed ownership proof.',
                      'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
