"""Replay the T2376 signer at smaller guarded pthread stack sizes on Linux."""
import argparse
import hashlib
import json
import os
import platform
import resource
import shlex
import shutil
import signal
import subprocess
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'implementation/crypto/slh128s_streamed_payment_signer.c'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BUDGETS = (32768, 16384, 20480, 24576, 28672)
BEGIN = '// BEGIN release_slh128s_guarded_stack_and_witness_z3\n'
END = '// END release_slh128s_guarded_stack_and_witness_z3\n'

# Keep the fixture's stack base and its lower guard. Only the upper endpoint
# given to pthreads moves. Verify the attribute actually passed to create.
WRAPPER = r'''
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

int __real_pthread_attr_setstack(pthread_attr_t *, void *, size_t);
int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);

static size_t budget(void) {
    const char *value = getenv("SITOSHI_SLH_STACK_BYTES");
    if (!value) abort();
    char *end = NULL;
    unsigned long n = strtoul(value, &end, 10);
    if (*end || n < 16384 || n > 32768 || n % 4096) abort();
    return (size_t)n;
}

static int has_lower_guard(void *base) {
    uintptr_t boundary = (uintptr_t)base;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || boundary < (uintptr_t)page) return 0;
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) return 0;
    char line[1024], perms[5];
    unsigned long lo, hi;
    int found = 0;
    while (fgets(line, sizeof line, maps)) {
        if (sscanf(line, "%lx-%lx %4s", &lo, &hi, perms) != 3) continue;
        if (lo <= boundary - (uintptr_t)page && hi == boundary &&
            perms[0] == '-' && perms[1] == '-' && perms[2] == '-') {
            found = 1;
            break;
        }
    }
    fclose(maps);
    return found;
}

int __wrap_pthread_attr_setstack(pthread_attr_t *attr, void *base, size_t bytes) {
    if (!base || bytes != 32768 || !has_lower_guard(base)) {
        fputs("Unexpected fixture stack mapping\n", stderr);
        abort();
    }
    return __real_pthread_attr_setstack(attr, base, budget());
}

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          void *(*entry)(void *), void *arg) {
    void *base = NULL;
    size_t bytes = 0;
    if (!attr || pthread_attr_getstack(attr, &base, &bytes) ||
        !base || bytes != budget() || !has_lower_guard(base)) {
        fputs("Worker stack attribute or guard differs from request\n", stderr);
        abort();
    }
    fprintf(stderr, "SLH_GUARDED_WORKER %zu\n", bytes);
    fflush(stderr);
    return __real_pthread_create(thread, attr, entry, arg);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def witness_proofs():
    # FIPS 205 SHA2-128s has one R, 14 FORS trees, and 7 hypertree layers.
    # Each FORS tree has one secret value and 12 path nodes. Each hypertree
    # layer has 35 WOTS+ values and 9 path nodes. All values are 16 bytes.
    kind, group, slot, byte = z3.Ints('kind group slot byte')
    valid = z3.And(byte >= 0, byte < 16, z3.Or(
        z3.And(kind == 0, group == 0, slot == 0),
        z3.And(kind == 1, group >= 0, group < 14, slot >= 0, slot < 13),
        z3.And(kind == 2, group >= 0, group < 7, slot >= 0, slot < 44)))

    def encode(k, g, s, b):
        return 16 * z3.If(k == 0, 0, z3.If(k == 1, 1 + 13*g + s, 183 + 44*g + s)) + b

    def decode(offset):
        i = offset / 16
        k = z3.If(i == 0, 0, z3.If(i < 183, 1, 2))
        g = z3.If(i == 0, 0, z3.If(i < 183, (i-1)/13, (i-183)/44))
        s = z3.If(i == 0, 0, z3.If(i < 183, (i-1)%13, (i-183)%44))
        return k, g, s, offset % 16

    pos = encode(kind, group, slot, byte)
    fields = (kind, group, slot, byte)
    offset, base, block = z3.Ints('offset base block')
    decoded = decode(offset)
    valid_decoded = z3.substitute(valid, *zip(fields, decoded))
    item = z3.And(base >= 0, base + 7856 <= block, block <= 4000000)
    queries = {
        'no_component_outside_item': z3.And(valid, z3.Or(pos < 0, pos >= 7856)),
        'unique_component_for_each_encoded_byte': z3.And(valid, z3.Or(*[a != b for a, b in zip(fields, decode(pos))])),
        'every_item_byte_has_a_component': z3.And(offset >= 0, offset < 7856, z3.Or(z3.Not(valid_decoded), encode(*decoded) != offset)),
        'no_component_read_outside_borrowed_item': z3.And(item, valid, z3.Or(base + pos < base, base + pos >= base + 7856, base + pos >= block)),
        'last_byte_reachable_at_block_end': z3.And(item, valid, block == 4000000, base + pos == block-1, pos == 7855),
    }
    answers = {}
    for name, query in queries.items():
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(query)
        answer = str(solver.check())
        expected = 'sat' if name == 'last_byte_reachable_at_block_end' else 'unsat'
        require(answer == expected, f'{name} returned {answer}, expected {expected}')
        answers[name] = answer
    return answers


def build(directory):
    wrapper = directory / 'stack_budget.c'
    binary = directory / 'stack_receipt'
    wrapper.write_text(WRAPPER, encoding='utf-8')
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = []
    for package, fallback in [('liboqs', '-loqs'), ('openssl', '-lcrypto')]:
        if shutil.which('pkg-config'):
            probe = subprocess.run(['pkg-config', '--cflags', '--libs', package], capture_output=True, text=True)
            if probe.returncode == 0:
                flags.extend(shlex.split(probe.stdout))
                continue
        prefix = os.environ.get('OQS_INSTALL_PATH') if package == 'liboqs' else None
        if prefix:
            flags.extend(['-I' + str(Path(prefix)/'include'), '-L' + str(Path(prefix)/'lib'), '-L' + str(Path(prefix)/'lib64')])
        flags.append(fallback)
    command = [*cc, '-O2', '-std=gnu11', '-D_GNU_SOURCE', str(SOURCE), str(wrapper), '-Wl,--wrap=pthread_attr_setstack', '-Wl,--wrap=pthread_create', *flags, '-pthread', '-lm', '-ldl', '-o', str(binary)]
    subprocess.run(command, check=True, cwd=ROOT)
    compiler = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return binary, compiler, flags


def replay(binary, budget):
    env = dict(os.environ, SITOSHI_SLH_STACK_BYTES=str(budget))
    proc = subprocess.run([str(binary)], env=env, cwd=ROOT, capture_output=True, text=True, timeout=90)
    guards = [line for line in proc.stderr.splitlines() if line.startswith('SLH_GUARDED_WORKER ')]
    require(guards and all(line == f'SLH_GUARDED_WORKER {budget}' for line in guards), f'No verified {budget}-byte worker or inconsistent stack attributes: {proc.stderr[-1200:]}')
    row = {'pthread_stack_B': budget, 'guarded_worker_creates_attempted': len(guards)}
    if proc.returncode in (-signal.SIGSEGV, -signal.SIGBUS) and budget < 32768:
        row.update(result='process_signal', signal=signal.Signals(-proc.returncode).name)
        return row
    require(proc.returncode == 0, f'{budget}-byte run exited {proc.returncode}: {proc.stdout[-1200:]} {proc.stderr[-1200:]}')
    receipts = [json.loads(line) for line in proc.stdout.splitlines() if line.strip().startswith('{')]
    require(len(receipts) == 1, 'Expected one complete signer receipt')
    receipt = receipts[0]
    expected = {'status': 'PASS', 'suite': 'SLH_DSA_PURE_SHA2_128S', 'signature_B': 7856, 'sink_component_B': 16, 'components_per_signature': 491, 'exact_matches': 2, 'negative_controls_rejected': 6}
    require(all(receipt.get(k) == v for k, v in expected.items()), f'Unexpected signer result: {receipt}')
    row.update(result='pass', liboqs=receipt['liboqs'], matches=receipt['exact_matches'], controls_rejected=receipt['negative_controls_rejected'])
    return row


def archive(report, directory):
    passing = ', '.join(str(x['pthread_stack_B']//1024) for x in report['rows'] if x['result'] == 'pass')
    signals = ', '.join(str(x['pthread_stack_B']//1024) + ' KiB (' + x['signal'] + ')' for x in report['rows'] if x['result'] == 'process_signal')
    section = '\n'.join([BEGIN.rstrip(), '=== Guarded stack budgets for streamed SLH-DSA payments', '',
        'The Linux SHA2-128s worker reproduced both liboqs signatures and rejected all six negative controls at these tested stack sizes, in KiB: ' + passing + '. Each successful run retained the original payment fixtures and emitted 491 components of 16 bytes per signature.',
        'The smallest passing budget on this grid was ' + str(report['smallest_passing_B']//1024) + ' KiB. The measurement covers a guarded pthread stack. Peak stack use, device RAM, host sink storage and physical leakage remain unmeasured.',
        ('The process terminated by signal at ' + signals + '. The receipt did not identify the faulting address.') if signals else 'All five guarded budgets passed.',
        'For the proposed SIT-BIP-0002 borrowed witness item, Z3 checked a one-to-one mapping between the component layout and all 7,856 byte offsets. The last byte is reachable even when the item ends exactly at the block boundary. The proof assumes the parser has already validated the item length and its position in the block.',
        'The published v1.3 PDF remains the release of record. RT-Q3D.11 requested QRUOV-q31-SHAKE prices of 40,884 WU per reference and 40,953 WU per first spend. The Red-Team timing veto remains open.', END.rstrip(), ''])
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'Ambiguous archive markers')
    if BEGIN in text:
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        candidate = text[:start] + section + text[stop:]
    else:
        candidate = text + '\n\n' + section
    if candidate == text:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='slh_stack_', suffix='.typ', delete=False) as out:
        path = Path(out.name)
        out.write(candidate.encode('utf-8'))
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(directory/'draft-check.pdf')], check=True, cwd=ROOT)
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation')
        shutil.copymode(DRAFT, path)
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(platform.system() == 'Linux', 'Linux /proc stack mappings required')
    require(sha(PDF) == PUBLIC_HASH, 'Published v1.3 checksum differs')
    manifest = (PDF.parent/'SHA256SUMS.txt').read_text().splitlines()
    require(any(line.split() and line.split()[0] == PUBLIC_HASH and line.rstrip().endswith(PDF.name) for line in manifest), 'v1.3 digest absent from release manifest')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    proofs = witness_proofs()
    with tempfile.TemporaryDirectory(prefix='sitoshi-slh-budget-') as temp:
        directory = Path(temp)
        binary, compiler, flags = build(directory)
        rows = [replay(binary, n) for n in BUDGETS]
        require(rows[0]['result'] == 'pass', 'Original 32 KiB control failed')
        passing = [row['pthread_stack_B'] for row in rows if row['result'] == 'pass']
        report = {'status': 'PASS', 'machine': platform.machine(), 'compiler': compiler, 'library_flags': flags, 'signer_source_sha256': sha(SOURCE), 'public_v13_sha256': PUBLIC_HASH, 'z3': z3.get_version_string(), 'witness_proofs': proofs, 'rows': rows, 'smallest_passing_B': min(passing), 'scope': 'Tested guarded stack capacities for the unchanged T2376 host signer. A signal identifies a failed run only. The Z3 model checks item offsets, not cryptographic correctness or the production parser.'}
        if args.archive:
            report['draft'] = archive(report, directory)
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
