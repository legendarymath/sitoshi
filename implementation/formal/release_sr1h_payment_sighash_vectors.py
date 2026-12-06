"""Cross-check the R9.11 signature message. Run from the repository root.

The Core corpus anchors key-path DEFAULT. The R9.11 differential covers
script-path DEFAULT, no annex, key version zero and no OP_CODESEPARATOR.
The R9.11 fields are observed at its hashing boundary. This does not test
UTXO lookup, transaction extraction by a node, or the QuickSilver relation.
"""
import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from urllib.request import urlopen

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
REF = ROOT / 'specs/drafts/sit_bip_0501_r9_11_payment_bound_envelope.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
CORE_URL = 'https://raw.githubusercontent.com/bitcoin/bitcoin/v27.1/src/test/data/bip341_wallet_vectors.json'
SHA = hashlib.sha256
MARKER = '// release-sr1h-payment-sighash-vectors-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def h(data):
    return SHA(data).digest()


def tagged(tag, data):
    prefix = h(tag.encode('ascii'))
    return h(prefix + prefix + data)


def le(n, width):
    return n.to_bytes(width, 'little')


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (width * 8):
            return bytes([marker]) + le(n, width)
    raise ValueError('CompactSize out of range')


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        end = self.pos + n
        require(n >= 0 and end <= len(self.data), 'short serialized field')
        value = self.data[self.pos:end]
        self.pos = end
        return value

    def integer(self, n):
        return int.from_bytes(self.take(n), 'little')

    def size(self):
        lead = self.integer(1)
        if lead < 253:
            return lead
        n = self.integer({253: 2, 254: 4, 255: 8}[lead])
        require(compact(n)[0] == lead, 'noncanonical CompactSize')
        return n

    def script(self):
        return self.take(self.size())

    def done(self):
        return self.pos == len(self.data)


def ser_script(script):
    return compact(len(script)) + script


def read_output(r):
    return (r.integer(8), r.script())


def default_message(version, lock, inputs, outputs, index, leaf=None):
    # Input tuples carry a serialized outpoint, spent value, spent script and sequence.
    require(0 <= index < len(inputs), 'input index outside supplied transaction')
    streams = [b''.join(row[0] for row in inputs),
               b''.join(le(row[1], 8) for row in inputs),
               b''.join(ser_script(row[2]) for row in inputs),
               b''.join(le(row[3], 4) for row in inputs),
               b''.join(le(value, 8) + ser_script(script) for value, script in outputs)]
    common = bytes([0, 0]) + le(version, 4) + le(lock, 4) + b''.join(map(h, streams))
    if leaf is None:
        return common + bytes([0]) + le(index, 4)
    require(len(leaf) == 32, 'wrong tapleaf length')
    return common + bytes([2]) + le(index, 4) + leaf + bytes([0]) + le(0xffffffff, 4)


def core_vectors():
    # An offline pod can supply the unmodified v27.1 Core corpus via this variable.
    path = os.environ.get('SITOSHI_CORE_BIP341_VECTORS')
    if path:
        raw = Path(path).read_bytes()
        origin = str(Path(path).resolve())
    else:
        with urlopen(CORE_URL, timeout=20) as response:
            raw = response.read()
        origin = CORE_URL
    cases = []
    for group in json.loads(raw)['keyPathSpending']:
        given = group['given']
        r = Reader(bytes.fromhex(given['rawUnsignedTx']))
        version = r.integer(4)
        input_count = r.size()
        require(input_count == len(given['utxosSpent']), 'Core prevout count')
        inputs = []
        for spent in given['utxosSpent']:
            prevout = r.take(36)
            r.script()
            sequence = r.integer(4)
            inputs.append((prevout, spent['amountSats'], bytes.fromhex(spent['scriptPubKey']), sequence))
        outputs = [read_output(r) for _ in range(r.size())]
        lock = r.integer(4)
        require(r.done(), 'trailing Core fixture bytes')
        for case in group['inputSpending']:
            fields = case['given']
            if fields['hashType'] != 0:
                continue
            idx = fields['txinIndex']
            msg = default_message(version, lock, inputs, outputs, idx)
            expected = case['intermediary']
            require(msg.hex() == expected['sigMsg'].lower(), 'Core DEFAULT signature-message mismatch')
            digest = tagged('TapSighash', msg).hex()
            require(digest == expected['sigHash'].lower(), 'Core DEFAULT digest mismatch')
            cases.append({'input': idx, 'digest': digest})
    require(cases, 'no SIGHASH_DEFAULT vector in corpus')
    return {'source': origin, 'sha256': h(raw).hex(), 'cases': cases}


def observe_reference():
    # Record actual SHA-256 preimages, including incremental and copied hashes.
    # The wrapper delegates every digest to the original implementation.
    preimages = {}
    returned = set()

    class RecordingHash:
        name = 'sha256'
        digest_size = 32
        block_size = 64

        def __init__(self, data=b'', **kwargs):
            self.inner = SHA(data, **kwargs)
            self.data = bytearray(data)

        def update(self, data):
            self.inner.update(data)
            self.data.extend(data)

        def digest(self):
            value = self.inner.digest()
            preimages[value] = bytes(self.data)
            return value

        def hexdigest(self):
            return self.digest().hex()

        def copy(self):
            other = RecordingHash()
            other.inner = self.inner.copy()
            other.data = self.data.copy()
            return other

    def profiler(frame, event, value):
        if event != 'return' or frame.f_code.co_filename != str(REF):
            return
        if 'sighash' not in frame.f_code.co_name.lower():
            return
        if isinstance(value, bytes) and len(value) == 32:
            returned.add(value)

    saved_argv, saved_profiler = sys.argv, sys.getprofile()
    saved_path = list(sys.path)
    capture = io.StringIO()
    try:
        sys.argv = [str(REF)]
        sys.path.insert(0, str(REF.parent))
        hashlib.sha256 = RecordingHash
        sys.setprofile(profiler)
        with contextlib.redirect_stdout(capture):
            try:
                runpy.run_path(str(REF), run_name='__main__')
            except SystemExit as exc:
                require(exc.code in (None, 0), 'R9.11 self-test failed: ' + capture.getvalue()[-1200:])
    finally:
        sys.setprofile(saved_profiler)
        hashlib.sha256 = SHA
        sys.argv = saved_argv
        sys.path[:] = saved_path
    require(len(returned) >= 2, 'could not identify multiple actual R9.11 sighash returns')
    return preimages, returned


def compare_reference(preimages, returned):
    prefix = h(b'TapSighash') * 2
    layouts = set()
    for digest in sorted(returned):
        tagged_input = preimages.get(digest, b'')
        require(tagged_input.startswith(prefix), 'R9.11 digest lacks the TapSighash tag')
        msg = tagged_input[len(prefix):]
        r = Reader(msg)
        require(r.take(2) == bytes(2), 'unexpected epoch or hash type')
        version, lock = r.integer(4), r.integer(4)
        components = [r.take(32) for _ in range(5)]
        require(all(key in preimages for key in components), 'missing transaction component preimage')
        points, amounts, scripts, sequences, outs = [Reader(preimages[key]) for key in components]
        inputs = []
        while not points.done():
            inputs.append((points.take(36), amounts.integer(8), scripts.script(), sequences.integer(4)))
        require(amounts.done() and scripts.done() and sequences.done(), 'unequal input-vector lengths')
        outputs = []
        while not outs.done():
            outputs.append(read_output(outs))
        require(r.integer(1) == 2, 'unexpected ext_flag or annex')
        idx, leaf = r.integer(4), r.take(32)
        require(r.integer(1) == 0 and r.integer(4) == 0xffffffff and r.done(), 'tapscript extension mismatch')
        rebuilt = default_message(version, lock, inputs, outputs, idx, leaf)
        require(rebuilt == msg and tagged('TapSighash', rebuilt) == digest, 'R9.11 differential mismatch')
        layouts.add((len(inputs), len(outputs), idx))
    return {'distinct_returned_digests': len(returned), 'transaction_shapes': sorted(layouts),
            'sorted_digest_set_sha256': h(b''.join(sorted(returned))).hex()}


def compact_size_proof():
    # Injectivity of the actual CompactSize width classes used for script lengths.
    x, y = z3.BitVecs('size_x size_y', 64)
    def encoding(v):
        def tagged_width(prefix, width):
            return z3.Concat(z3.BitVecVal(prefix, 8), z3.ZeroExt(64-width, z3.Extract(width-1, 0, v)))
        return z3.If(z3.ULT(v, 253), z3.Concat(z3.Extract(7, 0, v), z3.BitVecVal(0, 64)),
                     z3.If(z3.ULE(v, 65535), tagged_width(253, 16),
                           z3.If(z3.ULE(v, 0xffffffff), tagged_width(254, 32), z3.Concat(z3.BitVecVal(255, 8), v))))
    solver = z3.Solver()
    solver.add(x != y, encoding(x) == encoding(y))
    require(solver.check() == z3.unsat, 'CompactSize class/payload collision')
    for n in (0, 1, 252, 253, 254, 65535, 65536, 2**32-1, 2**32, 2**64-1):
        reader = Reader(compact(n))
        require(reader.size() == n and reader.done(), 'CompactSize codec boundary')
    return 'unsat'


def archive(core, ref):
    before = DRAFT.read_bytes()
    paragraph = (MARKER + '\n== SR-1H payment digest replay\n'
                 + f"The independent serializer matched {len(core['cases'])} Bitcoin Core BIP-341 SIGHASH_DEFAULT key-path vector(s) through the final digest. "
                 + f"It also reconstructed {ref['distinct_returned_digests']} distinct tapscript digests returned by the R9.11 reference from the observed transaction-field encodings and supplied tapleaf hashes. "
                 + 'This checks the commitment at the hashing interface. Node extraction of spent outputs, tapleaf provenance and end-to-end verification of the payment-bound recovery proof remain open under F36.\n')
    addition = paragraph.encode('utf-8')
    if MARKER.encode() in before:
        require(addition in before, 'existing archive entry differs from this replay')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(before + b'\n' + addition)
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(d)/'private.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'archive changed during private compile')
        os.chmod(tmp, DRAFT.stat().st_mode & 0o777)
        os.replace(tmp, DRAFT)
    finally:
        tmp.unlink(missing_ok=True)
    return 'added after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(h(PDF.read_bytes()).hex() == V09, 'published v0.9 digest mismatch')
    core = core_vectors()
    images, actual = observe_reference()
    reference = compare_reference(images, actual)
    proof = compact_size_proof()
    replays = {}
    for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py'):
        script = FORMAL / name
        result = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
        require(result.returncode == 0, name + ' failed: ' + result.stdout[-1200:])
        replays[name] = h(script.read_bytes()).hex()
    report = {'status': 'PASS', 'core_keypath': core, 'r911_tapscript': reference,
              'r911_source_sha256': h(REF.read_bytes()).hex(), 'compact_size_collision': proof,
              'formal_replays_sha256': replays, 'public_v09_sha256': V09,
              'scope': 'R9.11 component preimages and caller-supplied leaf. Core golden cases are key path. No independent UTXO lookup or payment-proof execution.',
              'full_payment_verify_ms': None, 'vote': 'WORKING'}
    if args.archive:
        report['archive'] = archive(core, reference)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
