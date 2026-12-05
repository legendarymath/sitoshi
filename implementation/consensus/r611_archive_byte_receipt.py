"""Inventory an existing R6.11 archive and replay attributable ML-DSA byte triples.

Run from any directory. The fixture generator is deliberately never invoked.
The output records JSON pointers so another implementation can recover the bytes.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from collections import Counter, defaultdict

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = Path('specs/drafts/sit_bip_0002_r611_cell_vectors.json')
OUTPUT = ROOT / 'benchmarks/r611_archive_byte_receipt.json'
PK, SIG = 1312, 2420
MODES = {1, 2, 3, 129, 130, 131}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pointer(parent, key):
    return parent + '/' + str(key).replace('~', '~0').replace('/', '~1')


def norm(name):
    return ''.join(c for c in name.lower() if c.isalnum())


def walk(value, path=''):
    yield path, value
    if isinstance(value, (list, dict)):
        items = enumerate(value) if isinstance(value, list) else value.items()
        for key, child in items:
            yield from walk(child, pointer(path, key))


def octets(value):
    if not isinstance(value, str):
        return None
    value = value.removeprefix('0x')
    if not value or len(value) % 2 or not value.isascii():
        return None
    try:
        data = bytes.fromhex(value)
    except ValueError:
        return None
    return data if len(data) * 2 == len(value) else None


class Reader:
    def __init__(self, raw):
        self.raw = raw
        self.pos = 0

    def take(self, n):
        if n > len(self.raw) - self.pos:
            raise ValueError('truncated transaction')
        start = self.pos
        self.pos += n
        return self.raw[start:self.pos]

    def size(self):
        marker = self.take(1)[0]
        if marker < 253:
            return marker
        width, floor = {253: (2, 253), 254: (4, 65536), 255: (8, 4294967296)}[marker]
        n = int.from_bytes(self.take(width), 'little')
        if n < floor:
            raise ValueError('nonminimal CompactSize')
        return n

    def blob(self):
        return self.take(self.size())


def transaction(raw):
    r = Reader(raw)
    version = r.take(4)
    witness = raw[r.pos:r.pos + 2] == bytes([0, 1])
    if witness:
        r.take(2)
    start = r.pos
    inputs = r.size()
    if not inputs:
        raise ValueError('empty input vector or unsupported witness flag')
    for _ in range(inputs):
        r.take(36)
        r.blob()
        r.take(4)
    outputs = r.size()
    for _ in range(outputs):
        r.take(8)
        r.blob()
    body = raw[start:r.pos]
    stacks = [[r.blob() for _ in range(r.size())] for _ in range(inputs)] if witness else []
    if witness and not any(stacks):
        raise ValueError('superfluous witness serialization')
    locktime = r.take(4)
    if r.pos != len(raw):
        raise ValueError('trailing transaction bytes')
    def txhash(data):
        return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()
    return {'txid': txhash(version + body + locktime), 'wtxid': txhash(raw),
            'inputs': inputs, 'outputs': outputs, 'has_witness': witness}, stacks


class Native:
    def __init__(self):
        errors = []
        for name in filter(None, [ctypes.util.find_library('oqs'), '/usr/local/lib/liboqs.so', 'liboqs.so']):
            try:
                self.lib = ct.CDLL(name)
                self.library = name
                break
            except OSError as err:
                errors.append(str(err))
        else:
            raise RuntimeError(errors)
        p, n = ct.c_void_p, ct.c_size_t
        for fn, result, args in [('OQS_version', ct.c_char_p, []), ('OQS_SIG_new', p, [ct.c_char_p]),
                                 ('OQS_SIG_free', None, [p]), ('OQS_SIG_verify', ct.c_int, [p,p,n,p,n,p])]:
            symbol = getattr(self.lib, fn)
            symbol.restype, symbol.argtypes = result, args
        self.handle = self.lib.OQS_SIG_new(b'ML-DSA-44')
        if not self.handle:
            raise RuntimeError('ML-DSA-44 unavailable')
        self.version = self.lib.OQS_version().decode()

    def verify(self, pk, sig, msg):
        if (len(pk), len(sig), len(msg)) != (PK, SIG, 32):
            raise ValueError('width mismatch before native call')
        return self.lib.OQS_SIG_verify(self.handle, msg, len(msg), sig, len(sig), pk) == 0

    def close(self):
        self.lib.OQS_SIG_free(self.handle)


VERDICTS = {'expected', 'expectedvalid', 'expectedverify', 'expectedverdict', 'expectedresult', 'expect',
            'expectvalid', 'shouldverify', 'shouldpass', 'valid', 'verifies', 'accept', 'expectedaccept'}
FIELDS = {
    'pk': {'pk', 'pubkey', 'publickey', 'mldsapubkey', 'mldsa44pk', 'pqpubkey'},
    'sig': {'sig', 'signature', 'pqsig', 'pqsignature', 'mldsasignature', 'signaturefield'},
    'digest': {'digest', 'expecteddigest', 'verifydigest', 'verificationdigest', 'mutateddigest',
               'candidatedigest', 'pqdigest', 'expectedpqdigest', 'sighashdigest'},
    'tx': {'tx', 'transaction', 'rawtx', 'rawtransaction', 'serializedtx', 'serializedtransaction', 'signedtx'},
}


def decision(row):
    values = set()
    for k, v in row.items():
        if norm(k) not in VERDICTS:
            continue
        if isinstance(v, bool):
            values.add(v)
        elif isinstance(v, str):
            word = v.lower()
            if word in ('accept', 'valid', 'pass', 'true', 'verify'):
                values.add(True)
            if word in ('reject', 'invalid', 'fail', 'false'):
                values.add(False)
    return values.pop() if len(values) == 1 else None


def case_rows(nodes):
    labeled = [(p, v) for p, v in nodes if isinstance(v, dict) and decision(v) is not None]
    # A single 77-record collection gives an explicit row boundary even if its
    # verdict vocabulary is unknown. Multiple collections must stay distinct.
    collections = []
    for p, v in nodes:
        if not isinstance(v, (list, dict)) or len(v) != 77:
            continue
        items = list(enumerate(v) if isinstance(v, list) else v.items())
        if all(isinstance(row, dict) for _, row in items):
            collections.append([(pointer(p, key), row) for key, row in items])
    if len(collections) == 1:
        return 'one 77-record collection', collections[0]
    return 'records with an explicit recognized verdict', labeled


def examine(path, row, native):
    found = defaultdict(list)
    txs = []
    indices = {v for k, v in row.items() if norm(k) in {'inputindex', 'vinindex', 'spendindex', 'inputidx'} and type(v) is int}
    for k, value in row.items():
        field = norm(k).removesuffix('hex')
        role = next((r for r, names in FIELDS.items() if field in names), None)
        data = octets(value) if role else None
        if data is None:
            continue
        origin = pointer(path, k)
        if role != 'tx':
            found[role].append((data, origin))
            continue
        try:
            info, stacks = transaction(data)
        except ValueError as err:
            txs.append({'path': origin, 'decode_error': str(err)})
            continue
        txs.append(dict(info, path=origin))
        index = next(iter(indices)) if len(indices) == 1 else None
        if not indices and info['inputs'] == 1:
            index = 0
        if index is None or not 0 <= index < len(stacks):
            continue
        for j, item in enumerate(stacks[index]):
            src = f'{origin} [witness input {index}, item {j}]'
            if len(item) == PK:
                found['pk'].append((item, src))
            if len(item) in (SIG, SIG + 1):
                found['sig'].append((item, src))
    report = {'row': path, 'published_expectation': decision(row), 'transactions': txs, 'operands': {}}
    operands = {}
    for role, width in [('pk', PK), ('sig', SIG), ('digest', 32)]:
        candidates = defaultdict(list)
        invalid = []
        for data, src in found[role]:
            if role == 'sig' and len(data) == SIG + 1 and data[-1] in MODES:
                src += f' [removed hash type 0x{data[-1]:02x}]'
                data = data[:-1]
            if len(data) == width:
                candidates[data].append(src)
            else:
                invalid.append({'path': src, 'bytes': len(data)})
        report['operands'][role] = {'candidates': [{'sha256': sha(b), 'sources': paths} for b, paths in candidates.items()], 'other_widths': invalid}
        if len(candidates) == 1 and not invalid:
            operands[role] = next(iter(candidates))
    report['native_on_stored_digest'] = native.verify(operands['pk'], operands['sig'], operands['digest']) if len(operands) == 3 else None
    return report


def controls(native):
    import oqs
    digest = bytes(range(32))
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(digest)
    def size(n):
        return bytes([253]) + n.to_bytes(2, 'little')
    body = bytes([1]) + bytes(36) + bytes([0]) + bytes([255])*4 + bytes([1]) + bytes(8) + bytes([0])
    prefix = bytes([2,0,0,0])
    lock = bytes(4)
    raw = prefix + bytes([0,1]) + body + bytes([2]) + size(SIG + 1) + sig + bytes([1]) + size(PK) + pk + lock
    row = {'raw_tx_hex': raw.hex(), 'digest_hex': digest.hex(), 'expected': True}
    result = examine('/control', row, native)
    assert result['native_on_stored_digest'] is True
    stripped_info, _ = transaction(prefix + body + lock)
    assert result['transactions'][0]['txid'] == stripped_info['txid'] != result['transactions'][0]['wtxid']
    assert examine('/control', dict(row, digest_hex=digest[::-1].hex()), native)['native_on_stored_digest'] is False
    assert examine('/control', dict(row, pubkey_hex=bytes(PK).hex()), native)['native_on_stored_digest'] is None
    for bad in (raw[:-1], raw + bytes(1), prefix + bytes([253,1,0]) + body[1:] + lock):
        try:
            transaction(bad)
        except ValueError:
            continue
        raise AssertionError('wire decoder accepted a malformed control')


def schema(nodes):
    groups = defaultdict(Counter)
    for path, value in nodes:
        # Group list positions but preserve object field names and byte widths.
        shape = '/'.join('*' if s.isdecimal() else s for s in path.split('/'))
        data = octets(value)
        kind = f'hex[{len(data)}]' if data is not None else type(value).__name__
        groups[shape][kind] += 1
    return dict(groups)


def collect(native):
    name = ARCHIVE.as_posix()
    blob = subprocess.run(['git', 'show', 'HEAD:' + name], cwd=ROOT, capture_output=True)
    current = ROOT / ARCHIVE
    report = {'archive_path': name, 'provider': native.library, 'liboqs_version': native.version,
              'generated_control_passed': True, 'independent_spend_verdicts_credited': 0,
              'scope': 'Replay of explicit stored message bytes with row-local operands. Shared fixtures and references require an explicit binding. Schema counts describe the entire file.'}
    if current.is_file():
        raw = current.read_bytes()
        origin = 'worktree'
    elif blob.returncode == 0:
        raw = blob.stdout
        origin = 'HEAD blob'
    else:
        report['archive_status'] = 'unavailable at designated path in worktree and HEAD'
        return report
    report.update(archive_status='read', origin=origin, archive_sha256=sha(raw),
                  head_blob_sha256=sha(blob.stdout) if blob.returncode == 0 else None)
    nodes = list(walk(json.loads(raw)))
    method, rows = case_rows(nodes)
    cases = [examine(p, row, native) for p, row in rows]
    native_decisions = [r['native_on_stored_digest'] for r in cases]
    report.update(row_selection=method, schema=schema(nodes), rows_examined=len(cases), cases=cases,
                  stored_digest_accepts=native_decisions.count(True), stored_digest_rejects=native_decisions.count(False),
                  rows_without_native_call=native_decisions.count(None),
                  decoded_transaction_occurrences=sum('txid' in tx for r in cases for tx in r['transactions']))
    return report


def main():
    native = Native()
    try:
        controls(native)
        report = collect(native)
    finally:
        native.close()
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUTPUT.parent, delete=False, encoding='utf8') as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf8')
        stored = json.loads(tmp.read_bytes())
        assert stored == report
        os.replace(tmp, OUTPUT)
    finally:
        tmp.unlink(missing_ok=True)
    summary = {k: v for k, v in report.items() if k not in ('cases', 'schema')}
    summary['dataset'] = str(OUTPUT.relative_to(ROOT))
    summary['dataset_sha256'] = sha(OUTPUT.read_bytes())
    if 'schema' in report:
        summary['first_field_paths'] = list(report['schema'])[:70]
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
