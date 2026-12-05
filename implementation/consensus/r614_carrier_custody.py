"""Preserve an R6.14 source bundle and independently replay its carrier layer.

Run from any directory. The reader also works standalone:
    python3 r614_carrier_custody.py --read /path/to/inputs.json
To nominate an archived file, pass --bundle /path/to/bundle.json.
A generated replacement has its own identity. The old receipt published only
an abbreviated hash. Carrier success does not credit a signing-digest verdict.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
PRODUCER = Path('specs/drafts/sit_bip_0002_r614_spend_bundle.py')
SOURCE_HASH = '060d2fcae93c70eaad207e8c569e019eb78b833726de959d34f025ae4f6cbde4'
HISTORICAL_PREFIX = 'e086033180f9e9b5'
FIELDS = ('signed_tx_hex', 'spent_outputs', 'input_index')
DEST = ROOT / 'benchmarks' / 'r614_carrier_custody'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')


def require(test, message):
    if not test:
        raise ValueError(message)


def core_rows(obj):
    """Find the complete 77-row collection. Never select a sample or pad it."""
    matches = []
    def visit(node):
        if isinstance(node, dict):
            children = list(node.values())
        elif isinstance(node, list):
            children = node
        else:
            return
        if len(children) == 77 and all(isinstance(r, dict) and all(k in r for k in FIELDS) for r in children):
            matches.append(children)
            return
        for child in children:
            visit(child)
    visit(obj)
    require(len(matches) == 1, f'expected one 77-spend collection, found {len(matches)}')
    return matches[0]


def capture_producer(checkout, output):
    """Capture the producer's own serialization even if its CLI only prints a hash."""
    script = checkout / PRODUCER
    require(sha(script.read_bytes()) == SOURCE_HASH, 'unexpected R6.14 producer revision')
    original_dumps = json.dumps
    candidates = {}
    def observe(value, *args, **kwargs):
        result = original_dumps(value, *args, **kwargs)
        if isinstance(value, (dict, list)) and 'signed_tx_hex' in result and len(result) > 100000:
            try:
                core_rows(value)
            except ValueError:
                return result
            raw = result.encode('utf-8')
            candidates.setdefault(sha(raw), raw)
        return result
    os.chdir(checkout)
    sys.path[:0] = [str(script.parent), str(checkout)]
    sys.argv = [str(script)]
    json.dumps = observe
    try:
        try:
            runpy.run_path(str(script), run_name='__main__')
        except SystemExit as end:
            if end.code not in (None, 0):
                raise
    finally:
        json.dumps = original_dumps
    # Prefer actual files, including their original whitespace and final newline.
    emitted = []
    for path in checkout.rglob('*r614*.json'):
        raw = path.read_bytes()
        try:
            core_rows(json.loads(raw))
        except (ValueError, UnicodeError):
            continue
        emitted.append(raw)
    options = emitted + list(candidates.values())
    require(options, 'pinned producer did not emit or serialize a complete bundle')
    raw = next((b for b in options if sha(b).startswith(HISTORICAL_PREFIX)), options[0])
    output.write_bytes(raw)


def select_source(nominated, scratch):
    if nominated is not None:
        raw = nominated.read_bytes()
        core_rows(json.loads(raw))
        return raw, 'caller_supplied'
    known = [ROOT / PRODUCER.with_suffix('.json'), ROOT / 'benchmarks' / PRODUCER.with_suffix('.json').name]
    known.extend(sorted(DEST.glob('*/source.json')))
    available = []
    for path in known:
        if path.is_file():
            raw = path.read_bytes()
            core_rows(json.loads(raw))
            available.append(raw)
    if available:
        return next((b for b in available if sha(b).startswith(HISTORICAL_PREFIX)), available[0]), 'retained_file'
    checkout = scratch / 'repo'
    # Run the fixture producer in a private tree so concurrent council work and
    # published corpus files are never used as output destinations by this job.
    for directory in ('specs', 'implementation', 'benchmarks'):
        shutil.copytree(ROOT / directory, checkout / directory, ignore=shutil.ignore_patterns('__pycache__', '*.pdf', 'r614_carrier_custody'))
    output = scratch / 'captured.json'
    subprocess.run([sys.executable, str(SELF), '--capture', str(checkout), str(output)], cwd=checkout, check=True, timeout=100, stdout=subprocess.DEVNULL)
    return output.read_bytes(), 'generated_in_private_checkout'


class Reader:
    def __init__(self, raw):
        self.stream = io.BytesIO(raw)
        self.size = len(raw)

    def take(self, n):
        if n < 0 or n > self.size - self.stream.tell():
            raise ValueError('truncated transaction')
        return self.stream.read(n)

    def compact(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 4294967296)}[first]
        value = int.from_bytes(self.take(width), 'little')
        require(value >= minimum, 'nonminimal CompactSize')
        return value

    def vector(self):
        return self.take(self.compact())

    def finished(self):
        require(self.stream.tell() == self.size, 'trailing serialized bytes')


def selected_witness(raw, index):
    r = Reader(raw)
    r.take(4)
    require(r.take(2) == b'\x00\x01', 'expected a witness transaction')
    count = r.compact()
    require(type(index) is int and 0 <= index < count, 'input index outside transaction')
    for _ in range(count):
        r.take(36)
        r.vector()
        r.take(4)
    for _ in range(r.compact()):
        r.take(8)
        r.vector()
    selected = None
    for i in range(count):
        start = r.stream.tell()
        stack = [r.vector() for _ in range(r.compact())]
        if i == index:
            selected = (stack, r.stream.tell() - start)
    r.take(4)
    r.finished()
    return count, selected


def prevout_script(item):
    if isinstance(item, str):
        # A bare script is unambiguous for the 34-byte P2MR fixture. Other
        # string entries must be complete serialized Bitcoin transaction outputs.
        raw = bytes.fromhex(item)
        if len(raw) == 34 and raw[:2] == b'\x52\x20':
            return raw
        r = Reader(raw)
        r.take(8)
        script = r.vector()
        r.finished()
        return script
    if isinstance(item, list) and len(item) == 2 and type(item[0]) is int:
        return bytes.fromhex(item[1])
    require(isinstance(item, dict), 'unsupported spent output representation')
    aliases = ('scriptpubkey', 'scriptpubkeyhex', 'script', 'scripthex', 'spk', 'spkhex')
    scripts = []
    for key, value in item.items():
        if key.lower().replace('_', '') in aliases:
            if isinstance(value, dict):
                value = value['hex']
            scripts.append(bytes.fromhex(value))
    require(len(set(scripts)) == 1, f'missing or conflicting script fields in {sorted(item)}')
    return scripts[0]


def tagged(tag, payload):
    seed = hashlib.sha256(tag.encode('ascii')).digest()
    return hashlib.sha256(seed + seed + payload).digest()


def carrier(row):
    require(set(row) == set(FIELDS), 'blind reader received extra or missing fields')
    raw = bytes.fromhex(row['signed_tx_hex'])
    index = row['input_index']
    ninputs, (stack, wire_size) = selected_witness(raw, index)
    prevouts = row['spent_outputs']
    require(isinstance(prevouts, list) and len(prevouts) == ninputs, 'incomplete spent outputs')
    has_annex = bool(stack and stack[-1].startswith(b'\x50'))
    items = stack[:-1] if has_annex else stack
    require(len(items) == 4, 'R6.14 disclosure witness item count')
    signature, pk, leaf, control = items
    require(len(pk) == 1312, 'ML-DSA-44 key width')
    if len(signature) == 2420:
        hash_type = 0
    else:
        require(len(signature) == 2421 and signature[-1] in (1, 2, 3, 129, 130, 131), 'invalid explicit hash type')
        hash_type = signature[-1]
    require(len(leaf) == 34 and leaf[0] == 32, 'committed leaf shape')
    require(leaf[1:33] == tagged('SitoshiPQ/KeyCommit', b'\x01' + pk), 'row key does not match leaf commitment')
    require(len(control) == 33 and control[0] == 193, 'expected canonical depth-one control block')
    leaf_hash = tagged('TapLeaf', b'\xc0\x22' + leaf)
    root = tagged('TapBranch', b''.join(sorted((leaf_hash, control[1:]))))
    require(prevout_script(prevouts[index]) == b'\x52\x20' + root, 'Merkle path does not open the selected P2MR output')
    return {'input_sha256': sha(encode(row)), 'transaction_bytes': len(raw), 'selected_witness_bytes': wire_size, 'hash_type': hash_type, 'annex': has_annex, 'leaf_opcode_byte': leaf[-1], 'p2mr_root_hex': root.hex()}


def blind_read(path):
    raw = path.read_bytes()
    rows = json.loads(raw)
    require(isinstance(rows, list) and len(rows) == 77, 'expected 77 blind rows')
    results = [carrier(row) for row in rows]
    cells = {(r['hash_type'], r['annex']) for r in results}
    require(cells == {(t, a) for t in (0, 1, 2, 3, 129, 130, 131) for a in (False, True)}, 'incomplete signing-mode coverage')
    require(len({r['leaf_opcode_byte'] for r in results}) == 1, 'inconsistent leaf opcode in fixture family')
    return {'inputs_sha256': sha(raw), 'input_file_bytes': len(raw), 'carrier_rows': len(results), 'cells': len(cells), 'rows': results}


def publish(path, data):
    # A concurrent rerun may publish identical content. Never replace another
    # run's bytes, and never expose a partially written JSON file.
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        try:
            os.link(tmp, path)
        except FileExistsError:
            require(path.read_bytes() == data, f'content conflict at {path}')
    finally:
        tmp.unlink(missing_ok=True)


def reader_process(path, cwd):
    output = subprocess.check_output([sys.executable, '-I', str(SELF), '--read', str(path)], cwd=cwd, timeout=30)
    return json.loads(output)


def benchmark(bundle):
    with tempfile.TemporaryDirectory(prefix='sitoshi-carrier-') as temp:
        scratch = Path(temp)
        raw, origin = select_source(bundle, scratch)
        source_id = sha(raw)
        rows = core_rows(json.loads(raw))
        # Preserve duplicates. File order, mutation names and expected verdicts
        # are all excluded from the reader's input interface.
        blind = [{k: row[k] for k in FIELDS} for row in rows]
        blind.sort(key=encode)
        inputs = encode(blind) + b'\n'
        staged = scratch / 'inputs.json'
        staged.write_bytes(inputs)
        first = reader_process(staged, scratch)
        require(first['inputs_sha256'] == sha(inputs), 'reader used different bytes')
        bad = dict(blind[0], expected_accept=True)
        try:
            carrier(bad)
        except ValueError as error:
            require(str(error) == 'blind reader received extra or missing fields', 'wrong schema failure')
        else:
            raise ValueError('reader accepted an answer field')
        folder = DEST / source_id
        publish(folder / 'source.json', raw)
        publish(folder / 'inputs.json', inputs)
        second = reader_process(folder / 'inputs.json', scratch)
        require(first == second, 'retained input did not reproduce the carrier receipt')
        require(sha((folder / 'source.json').read_bytes()) == source_id, 'retained source mismatch')
        receipt = dict(second, source_sha256=source_id, source_bytes=len(raw), historical_prefix=HISTORICAL_PREFIX, matches_historical_prefix=source_id.startswith(HISTORICAL_PREFIX), historical_full_hash_available=False, independent_spend_verdicts=0, scope='Depth-one R6.14 ML-DSA disclosure framing, key commitment and selected P2MR root. Opcode execution, R6.10 digest and signature verification are outside this receipt.')
        publish(folder / 'receipt.json', encode(receipt) + b'\n')
        print(json.dumps({'source_acquisition': origin, 'source_sha256': source_id, 'matches_historical_prefix': receipt['matches_historical_prefix'], 'inputs_sha256': first['inputs_sha256'], 'checked_carriers': first['carrier_rows'], 'cells': first['cells'], 'independent_spend_verdicts': 0, 'receipt': str((folder / 'receipt.json').relative_to(ROOT)), 'receipt_sha256': sha((folder / 'receipt.json').read_bytes())}, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--read', type=Path)
    mode.add_argument('--capture', nargs=2, type=Path, help=argparse.SUPPRESS)
    mode.add_argument('--bundle', type=Path)
    args = parser.parse_args()
    if args.read is not None:
        print(json.dumps(blind_read(args.read), sort_keys=True))
    elif args.capture is not None:
        capture_producer(*args.capture)
    else:
        benchmark(args.bundle)
