from collections import Counter
from pathlib import Path
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'implementation/consensus/mldsa44_transaction_key_preparation.cpp'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
OBJECT_BYTES = 20544
ARCHIVED_LIVE_BYTES = {1: 20544, 8: 164352, 64: 1314816}
BEGIN = '// BEGIN release-mldsa44-prepared-key-lifetime'
END = '// END release-mldsa44-prepared-key-lifetime'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def native_layout(work):
    # Compile the benchmark translation unit itself. No timing benchmark is repeated.
    dump = work / 'classes.txt'
    compiler = shutil.which('g++')
    require(compiler, 'GNU C++ compiler needed for the class layout receipt')
    flags = []
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    subprocess.run([compiler, '-std=c++17', '-O0', '-pthread', *flags,
                    '-fdump-lang-class=' + str(dump), '-c', str(SOURCE),
                    '-o', str(work / 'benchmark.o')], cwd=work, check=True)
    source = SOURCE.read_text()
    declared = set(re.findall(r'\b(?:struct|class)\s+(?:alignas\([^)]*\)\s*)?(\w+)\b', source))
    matches = []
    for name, size in re.findall(r'^Class ([^\n]+)\n\s*size=(\d+)\s+align=', dump.read_text(), re.M):
        short = name.rsplit('::', 1)[-1]
        if short in declared and int(size) == OBJECT_BYTES:
            matches.append(name)
    require(len(matches) == 1, 'Expected one source-declared C++ class at the T2652 size, found ' + repr(matches))
    return {'class': matches[0], 'bytes': OBJECT_BYTES,
            'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
            'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]}


def scheduled(keys):
    # Input order is fixed. The caller has resolved and authenticated every key.
    # Slot identities model prepared objects. Stock verification is checked separately.
    remaining = Counter(keys)
    live = {}
    next_slot = 0
    active_counts = []
    for key in keys:
        if key not in live:
            live[key] = next_slot
            next_slot += 1
        active_counts.append(len(live))
        remaining[key] -= 1
        if remaining[key] == 0:
            del live[key]
    require(not live and next_slot == len(set(keys)), 'A key survived or was prepared twice')
    return active_counts


def interval_oracle(keys):
    first, last = {}, {}
    for i, key in enumerate(keys):
        first.setdefault(key, i)
        last[key] = i
    return [sum(first[k] <= i <= last[k] for k in first) for i in range(len(keys))]


def extremal_order(n, distinct):
    crossing = min(distinct - 1, n - distinct)
    left = list(range(crossing))
    keys = left + [crossing] + left + list(range(crossing + 1, distinct))
    return keys + [crossing] * (n - len(keys))


def restricted_orders(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for key in range(max(prefix) + 2):
        yield from restricted_orders(n, prefix + (key,))


def formal():
    # At one input, classify every OTHER key by occurrences to the left,
    # to the right, or on both sides. Each crossing key needs a retained slot.
    left, right, left_only, right_only, both = z3.Ints('left right left_only right_only both')
    n = left + right + 1
    distinct = 1 + left_only + right_only + both
    peak_here = 1 + both
    solver = z3.Solver()
    solver.add(left_only >= 0, right_only >= 0, both >= 0,
               left >= left_only + both, right >= right_only + both)
    claims = {'distinct_key_limit': peak_here > distinct,
              'extra_occurrence_limit': peak_here > n - distinct + 1,
              'sixty_four_input_limit': z3.And(n == 64, peak_here > 32)}
    for name, violation in claims.items():
        solver.push()
        solver.add(violation)
        require(solver.check() == z3.unsat, name)
        solver.pop()
    cases = 0
    for width in range(1, 65):
        for count in range(1, width + 1):
            keys = extremal_order(width, count)
            require(len(keys) == width and len(set(keys)) == count, 'Invalid extremal order')
            trace = scheduled(keys)
            require(trace == interval_oracle(keys), 'Interval oracle mismatch')
            require(max(trace) == min(count, width - count + 1), 'Bound was not reached')
            cases += 1
    partitions = 0
    for width in range(1, 9):
        for keys in restricted_orders(width):
            trace = scheduled(keys)
            require(trace == interval_oracle(keys), 'Exhaustive partition mismatch')
            require(max(trace) <= min(len(set(keys)), width - len(set(keys)) + 1), 'Partition exceeded bound')
            partitions += 1
    return {'unsat': list(claims), 'sharp_length_and_key_count_pairs': cases,
            'all_partitions_through_eight_inputs': partitions}


def signed_cases():
    profiles = {'one_key': [0] * 64, 'eight_grouped': [i // 8 for i in range(64)],
                'eight_interleaved': [i % 8 for i in range(64)],
                'all_distinct': list(range(64)), 'maximum_overlap': extremal_order(64, 32)}
    expected = {'one_key': 1, 'eight_grouped': 1, 'eight_interleaved': 8,
                'all_distinct': 1, 'maximum_overlap': 32}
    from contextlib import ExitStack
    rows = {}
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature('ML-DSA-44')) for _ in range(64)]
        verifier = stack.enter_context(oqs.Signature('ML-DSA-44'))
        public = [s.generate_keypair() for s in signers]
        require(len(set(public)) == 64 and all(len(k) == 1312 for k in public), 'Key fixture')
        for name, order in profiles.items():
            keys = [public[index] for index in order]
            # Bind the ordered key list and input index in this lab payment fixture.
            payment = hashlib.sha256(name.encode() + b''.join(keys)).digest()
            for i, index in enumerate(order):
                message = payment + i.to_bytes(4, 'little')
                sig = signers[index].sign(message)
                require(len(sig) == 2420 and verifier.verify(message, sig, keys[i]), 'Stock verification')
                if i == 0:
                    require(not verifier.verify(message, sig, public[(index + 1) % 64]), 'Wrong-key control')
            trace = scheduled(keys)
            require(trace == interval_oracle(keys) and max(trace) == expected[name], name)
            count = len(set(keys))
            retained = count * OBJECT_BYTES
            if count in ARCHIVED_LIVE_BYTES:
                require(retained == ARCHIVED_LIVE_BYTES[count], 'T2652 byte control')
            rows[name] = {'stock_signatures_verified': len(keys), 'distinct_keys': count,
                          'retain_all_object_bytes': retained, 'peak_live_objects': max(trace),
                          'scheduled_object_bytes': max(trace) * OBJECT_BYTES}
    return rows


def verify_manifest():
    entries = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*').strip()).name
        require(re.fullmatch(r'[0-9a-fA-F]{64}', digest) and name not in entries, 'Malformed manifest')
        entries[name] = digest.lower()
    require(set(entries) == {p.name for p in RELEASES.glob('*.pdf')}, 'Manifest coverage')
    for name, digest in entries.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == digest, name)
    require(entries.get('Sitoshi-PQ-BTC-v1.3.pdf', '').startswith('857942bd84ac'), 'Public v1.3 identity')
    return len(entries)


def archive(rows, work):
    row = rows['maximum_overlap']
    section = '\n'.join([BEGIN, '== Prepared ML-DSA keys across one transaction', '',
        'Turn 2652 measured a 20,544-byte prepared key in its independent C++ verifier. Preparing one shared key once took 0.468 times the CPU of preparing it for every input on the paired median. That path still took 2.180 times the CPU of stock liboqs. These timings cover the original benchmark.', '',
        'Once the verifier knows the authenticated key for every input, it can prepare each distinct key on first use and release it immediately after final use. At any input it needs the current key and every other key used on both sides. Each such other key consumes at least one repeat occurrence. For $n$ inputs and $d$ distinct keys the sharp worst-case count is $min(d, n - d + 1)$. The construction places the crossing keys before the current input and repeats them afterward.', '',
        f'For 64 inputs the largest peak is {row["peak_live_objects"]} objects, or {row["scheduled_object_bytes"]:,} bytes of prepared objects. With 64 distinct keys the peak is one object, against 1,314,816 bytes when all keys are retained. Eight grouped keys also peak at one object. Interleaving those eight keys reaches eight objects. The calculation covers prepared objects only. It assumes a prepass over resolved key identities and fixed input order. Allocator overhead, the key index, temporary verification buffers, process memory and the CPU cost of this schedule require separate measurement.', '',
        'The RunPod check compiled the Turn 2652 translation unit for its class layout, compared slot lifetimes with first-to-last-use intervals, and verified stock signatures for all five input orders. The stock checks establish fixture validity. The lifetime model establishes the object count.', '',
        'The R6.5 veto remains open. Turn 2655 measured the same 9,730-WU control block twice on stock x86-64 Core. Those two observations share a block identity. A release comparison still needs a designated honest block, paired timings for accepted frozen-rule workloads and physical Linux arm64, Apple M and riscv64 receipts.', END])
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'Ambiguous archive markers')
    if BEGIN in text:
        start, finish = text.index(BEGIN), text.index(END)
        require(start < finish, 'Reversed archive markers')
        updated = text[:start] + section + text[finish + len(END):]
    else:
        updated = text.rstrip('\r\n') + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', prefix='.prepared-key-', delete=False) as f:
        preview = Path(f.name)
    try:
        preview.write_bytes(updated.encode('utf-8'))
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(work / 'preview.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'Draft changed during preview compile')
        if updated != text:
            shutil.copymode(DRAFT, preview)
            os.replace(preview, DRAFT)
    finally:
        preview.unlink(missing_ok=True)


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        layout = native_layout(work)
        proof = formal()
        rows = signed_cases()
        manifest_count = verify_manifest()
        archive(rows, work)
    print(json.dumps({'status': 'passed', 'native_layout': layout, 'formal': proof,
                      'signed_profiles': rows, 'public_pdfs_hash_checked': manifest_count,
                      'draft': 'preview compiled and section archived',
                      'scope': 'Peak live prepared-object bytes with a known authenticated key sequence. Timing, RSS, key-index memory and consensus charges were not measured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
