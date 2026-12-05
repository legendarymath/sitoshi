"""Reproduce the two Hourglass table digests and emit their exact input bytes.

Run with --emit-r20 to write only the R20 preimage to stdout. The default
prints a JSON receipt. --update-draft also installs the checked archival text.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve()
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
RELEASES = Path('specs/releases')
PUBLIC = RELEASES / 'Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_PIN = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PRODUCERS = {
    'R19.4': ('specs/drafts/sit_bip_0401_r19_4_pinned_depth_table.py', '51cf3c50ac91eea8'),
    'R20': ('specs/drafts/sit_bip_0401_r20_canonical_rule.py', 'a87cd0f76845cbbe'),
}
R194_SOURCE = '7fa79abd4224948f200bd8495f15dd7df3a084a2926129078330bbdbe72638e0'
MODELS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
)
START = '// BEGIN release_hourglass_r20_digest_receipt\n'
END = '// END release_hourglass_r20_digest_receipt\n'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def trace_producer(revision, destination):
    # Runs in a child process. Delegate every hash operation to hashlib.
    # Capture the complete stream, including incremental updates and copies.
    source, prefix = PRODUCERS[revision]
    native = hashlib.sha256
    hits = set()

    class ObservedSHA256:
        def __init__(self, data=b'', **kwargs):
            self.inner = native(data, **kwargs)
            self.stream = bytearray(data)

        def update(self, data):
            self.inner.update(data)
            self.stream.extend(data)

        def copy(self):
            other = object.__new__(type(self))
            other.inner = self.inner.copy()
            other.stream = self.stream.copy()
            return other

        def capture(self):
            if self.inner.hexdigest().startswith(prefix):
                hits.add(bytes(self.stream))

        def digest(self):
            self.capture()
            return self.inner.digest()

        def hexdigest(self):
            self.capture()
            return self.inner.hexdigest()

        def __getattr__(self, name):
            return getattr(self.inner, name)

    target = Path(source).resolve()
    sys.argv = [str(target)]
    sys.path.insert(0, str(target.parent))
    hashlib.sha256 = ObservedSHA256
    try:
        try:
            runpy.run_path(str(target), run_name='__main__')
        except SystemExit as exc:
            if exc.code not in (None, 0):
                raise
    finally:
        hashlib.sha256 = native
    require(len(hits) == 1, f'{revision} yielded {len(hits)} distinct matching hash inputs')
    destination.write_bytes(hits.pop())


def checked(args, cwd, data=None):
    result = subprocess.run(args, cwd=cwd, input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, check=False)
    if result.returncode:
        detail = (result.stdout[-1000:] + result.stderr[-3000:]).decode(errors='replace')
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{detail}')
    return result.stdout


def replay(work, temp):
    receipts = {}
    vectors = {}
    for revision, (source, prefix) in PRODUCERS.items():
        source_hash = digest((work / source).read_bytes())
        if revision == 'R19.4':
            require(source_hash == R194_SOURCE, 'Turn 213 producer source changed')
        dest = temp / (revision + '.bin')
        log = checked([sys.executable, '-B', str(HERE), '--trace', revision, str(dest)], work)
        require(any(b'PASS' in line and prefix.encode() in line for line in log.splitlines()),
                f'{revision} did not report the expected digest in its passing summary')
        data = dest.read_bytes()
        full = digest(data)
        independent = checked(['sha256sum'], work, data).split()[0].decode('ascii')
        require(full.startswith(prefix) and full == independent, f'{revision} digest mismatch')
        receipts[revision] = {'producer': source, 'producer_sha256': source_hash,
                              'input_bytes': len(data), 'sha256': full}
        vectors[revision] = data
    return receipts, vectors


def public_hash(work):
    result = digest((work / PUBLIC).read_bytes())
    require(result == PUBLIC_PIN, 'v0.1 PDF differs from the published digest')
    lines = (work / RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    entries = [line.split(maxsplit=1) for line in lines if line.strip()]
    require(any(len(e) == 2 and e[0].lower() == result and
                Path(e[1].lstrip('*')).name == PUBLIC.name for e in entries),
            'v0.1 digest and filename missing from the release manifest')
    return result


def archive_section(rows):
    parts = [START.rstrip(), '== Hourglass wallet table checksums',
             'SIT-BIP-0401 R20 counts omissions over 2,016 blocks. Its wallet table advises 9 confirmations at zero omissions and 14 at 80. At 549 omissions the wallet switches to full validation. These are advisory decisions under the published omission and catch-up models.',
             'Turn 218 independently matched all 144 R19.4 depth cutoffs using the Rosenfeld model and an annual union bound. Turn 217 reported the same rows in R20. The following checksums identify the exact byte streams recovered from the two producers. Use the R20 digest when importing the R20 serialization.']
    for name, row in rows.items():
        parts.extend([f'{name} hashes {row["input_bytes"]} bytes.',
                      '#text(size: 8pt)[#raw("' + row['sha256'] + '")]'])
    parts.extend(['The release verifier can export the R20 hash input with `--emit-r20`. Hash the exported bytes directly, including any framing bytes.',
                  '== Migration receipt evidence',
                  'Turn 215 measured 419 bytes for a joint funding and spending proof in one block, compared with 574 bytes for individual proofs in the same fixture. Both assume a cached approval. Turn 216 tested a different receipt using a 125-byte stripped parent and a 151-byte spending-transaction inclusion proof. Transferring the signed payload brought that receipt to 4,166 bytes. Enrollment priority and the completeness of competing openings remain open. Turn 219 produced no verified post-pruning result.',
                  END.rstrip()])
    return '\n\n'.join(parts) + '\n'


def amended(original, section):
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    text = text.replace('\r\n', '\n')
    require(text.count(START) == text.count(END) <= 1, 'ambiguous archival markers')
    if START in text:
        first = text.index(START)
        last = text.index(END, first) + len(END)
        text = text[:first] + section + text[last:]
    else:
        text = text.rstrip('\n') + '\n\n' + section
    return text.replace('\n', newline).encode('utf-8')


def render(work, temp, candidate):
    (work / DRAFT).write_bytes(candidate)
    pdf = temp / 'archival-preview.pdf'
    if shutil.which('typst'):
        checked(['typst', 'compile', '--root', str(work), str(work / DRAFT), str(pdf)], work)
    else:
        import typst
        typst.compile(str(work / DRAFT), output=str(pdf), root=str(work))
    require(pdf.read_bytes().startswith(b'%PDF-'), 'archival Typst render failed')


def install(original, candidate):
    target = ROOT / DRAFT
    if original == candidate:
        return
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(target, staged)
        require(target.read_bytes() == original, 'archival draft changed during replay')
        os.replace(staged, target)
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--trace', nargs=2, help=argparse.SUPPRESS)
    modes.add_argument('--emit-r20', action='store_true')
    modes.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    if args.trace:
        trace_producer(args.trace[0], Path(args.trace[1]))
        return
    with tempfile.TemporaryDirectory(prefix='sitoshi-r20-receipt-') as name:
        temp = Path(name)
        work = temp / 'repository'
        for folder in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / folder, work / folder, ignore=shutil.ignore_patterns('__pycache__'))
        original = (work / DRAFT).read_bytes()
        public = public_hash(work)
        rows, vectors = replay(work, temp)
        old, new = vectors['R19.4'], vectors['R20']
        require(old != new, 'both producers hashed identical bytes')
        if args.emit_r20:
            sys.stdout.buffer.write(new)
            return
        proofs = {}
        for path in MODELS:
            output = checked([sys.executable, '-B', path], work)
            proofs[path] = {'source_sha256': digest((work / path).read_bytes()), 'exit_code': 0,
                            'output_sha256': digest(output)}
        candidate = amended(original, archive_section(rows))
        require(amended(candidate, archive_section(rows)) == candidate, 'archival edit is not idempotent')
        render(work, temp, candidate)
        require(public_hash(ROOT) == public, 'public release changed during replay')
        if args.update_draft:
            install(original, candidate)
        first = next((i for i, pair in enumerate(zip(old, new)) if pair[0] != pair[1]),
                     min(len(old), len(new)))
        print(json.dumps({'table_receipts': rows, 'first_different_byte_or_eof': first,
                          'formal_replays': proofs, 'archival_source_sha256': digest(candidate),
                          'public_v01_sha256': public}, sort_keys=True))
        print('PASS both table preimages, independent SHA-256 checks, formal replays and archival render')


if __name__ == '__main__':
    main()
