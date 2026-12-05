"""Check a complete Turn 524 wire transaction against a fee approval and archive receipt."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
FREEZE = ROOT / 'specs/drafts/sit_bip_0102_v04_r53_freeze.py'
SHA256 = hashlib.sha256
# Turn 523 fixture amounts. Both reviews are fixed before invoking the signer.
INPUT_SAT = 1_300_546
QUOTES = {'original': (1_000, (70_000, 1_229_546)),
          'replacement': (2_000, (70_000, 1_228_546))}
CEILING = 4_000


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def hash256(raw):
    return SHA256(SHA256(raw).digest()).digest()


def decode(raw):
    stream = io.BytesIO(raw)

    def take(n):
        require(n <= len(raw) - stream.tell(), 'truncated transaction')
        return stream.read(n)

    def count():
        prefix = take(1)[0]
        if prefix < 253:
            return prefix
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 2**32)}[prefix]
        value = int.from_bytes(take(width), 'little')
        require(value >= minimum, 'noncanonical CompactSize')
        return value

    version = take(4)
    require(take(2) == b'\x00\x01', 'SegWit marker or flag')
    inputs = count()
    require(inputs == 13, 'fixture input count')
    outpoints = []
    for _ in range(inputs):
        outpoints.append(take(36))
        take(count())
        take(4)
    require(len(set(outpoints)) == inputs, 'duplicate input')
    require(count() == 2, 'fixture output count')
    amounts = []
    for _ in range(2):
        amounts.append(int.from_bytes(take(8), 'little'))
        take(count())
    base_end = stream.tell()
    witness_byte = None
    for _ in range(inputs):
        items = count()
        require(items <= len(raw) - stream.tell(), 'witness count')
        for _ in range(items):
            size = count()
            if size and witness_byte is None:
                witness_byte = stream.tell()
            take(size)
    locktime = take(4)
    require(stream.tell() == len(raw) and witness_byte is not None, 'witness framing')
    stripped = version + raw[6:base_end] + locktime
    return {'tx_hash': hash256(stripped), 'wire_hash': hash256(raw),
            'amounts': tuple(amounts), 'witness_byte': witness_byte,
            'weight': 3 * len(stripped) + len(raw)}


def rebuild_rows(value):
    if isinstance(value, dict):
        if (value.get('identical_bytes') is True and value.get('inputs') == 13
                and 'txid' in value and 'wtxid' in value):
            yield value
        for child in value.values():
            yield from rebuild_rows(child)
    elif isinstance(value, list):
        for child in value:
            yield from rebuild_rows(child)


def frozen_wire():
    # The frozen CLI prints identifiers. Observe whole SegWit buffers passed to
    # its hash provider so the receipt uses the precise bytes behind those IDs.
    candidates = set()

    def observed(data=b'', **kwargs):
        digest = SHA256(data, **kwargs)
        if 6 < len(data) <= 6388 and data[4:6] == b'\x00\x01':
            candidates.add(bytes(data))
        return digest

    output = io.StringIO()
    with patch.object(hashlib, 'sha256', observed), contextlib.redirect_stdout(output), patch.object(sys, 'path', [str(FREEZE.parent), *sys.path]):
        runpy.run_path(str(FREEZE), run_name='__main__')
    transcript = output.getvalue()
    rows = []
    # Accept an optional provider banner before the gate's JSON document.
    for start in re.finditer(r'(?m)^\{', transcript):
        try:
            report, _ = json.JSONDecoder().raw_decode(transcript[start.start():])
        except json.JSONDecodeError:
            continue
        rows.extend(rebuild_rows(report))
    require(len(rows) == 1, 'expected one seed-rebuild receipt in frozen gate output')
    row = rows[0]
    matches = []
    for raw in candidates:
        try:
            parsed = decode(raw)
        except ValueError:
            continue
        tx, wit = parsed['tx_hash'], parsed['wire_hash']
        published = (row['txid'], row['wtxid'])
        if published in ((tx.hex(), wit.hex()), (tx[::-1].hex(), wit[::-1].hex())):
            matches.append(raw)
    require(len(matches) == 1, 'could not recover unique complete wire bytes for both published IDs')
    require(decode(matches[0])['weight'] == 6388, 'Turn 524 weight mismatch')
    return matches[0]


def review(raw, quote_name, ceiling):
    parsed = decode(raw)
    fee, expected_outputs = QUOTES[quote_name]
    require(parsed['amounts'] == expected_outputs, 'outputs differ from approval')
    require(INPUT_SAT - sum(parsed['amounts']) == fee, 'fee differs from approval')
    require(fee <= ceiling, 'fee exceeds ceiling')
    return {'quote': quote_name, 'fee_sat': fee, 'ceiling_sat': ceiling,
            'txid': parsed['tx_hash'][::-1].hex(), 'wtxid': parsed['wire_hash'][::-1].hex()}


def recover(archive, trusted_receipt):
    receipt = json.loads(trusted_receipt.read_text(encoding='utf-8'))
    raw = archive.read_bytes()
    require(review(raw, receipt['quote'], receipt['ceiling_sat']) == receipt,
            'released witness differs from receipt')
    return raw


def test():
    raw = frozen_wire()
    parsed = decode(raw)
    names = [name for name, (_, amounts) in QUOTES.items() if amounts == parsed['amounts']]
    require(len(names) == 1, 'frozen transaction matches neither predeclared review')
    name = names[0]
    receipt = review(raw, name, CEILING)
    other = next(key for key in QUOTES if key != name)
    for quote, cap, expected in [(other, CEILING, 'outputs differ from approval'),
                                 (name, receipt['fee_sat'] - 1, 'fee exceeds ceiling')]:
        try:
            review(raw, quote, cap)
        except ValueError as err:
            require(str(err) == expected, 'unexpected fee refusal')
        else:
            raise AssertionError('incompatible approval accepted')

    with tempfile.TemporaryDirectory() as directory:
        archive = Path(directory) / 'watch-only.tx'
        trusted = Path(directory) / 'signer-receipt.json'
        archive.write_bytes(raw)
        trusted.write_text(json.dumps(receipt), encoding='utf-8')
        command = [sys.executable, str(Path(__file__).resolve()), '--recover', str(archive), str(trusted)]
        result = subprocess.run(command, capture_output=True, check=True)
        require(result.stdout == raw, 'readback differs from the signer fixture')
        altered = bytearray(raw)
        altered[parsed['witness_byte']] ^= 1
        changed = decode(bytes(altered))
        require(changed['tx_hash'] == parsed['tx_hash'] and changed['wire_hash'] != parsed['wire_hash'], 'substitution control')
        archive.write_bytes(altered)
        refused = subprocess.run(command, capture_output=True)
        require(refused.returncode == 2 and not refused.stdout and
                refused.stderr.strip() == b'released witness differs from receipt', 'substituted archive released')
    print(json.dumps({'schema': 'sitoshi/frozen-witness-fee-readback/1', 'approval': receipt,
                      'wire_bytes_recovered': len(raw), 'weight_wu': parsed['weight'],
                      'same_txid_witness_substitution': 'refused before readback',
                      'scope': 'Synthetic R5 prevouts and an intact trusted receipt. Checks post-signing readback. The frozen signer fee policy and physical storage durability require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--recover']:
        try:
            recovered = recover(Path(sys.argv[2]), Path(sys.argv[3]))
        except (OSError, ValueError, KeyError) as exc:
            print(str(exc), file=sys.stderr)
            sys.exit(2)
        sys.stdout.buffer.write(recovered)
    else:
        test()
