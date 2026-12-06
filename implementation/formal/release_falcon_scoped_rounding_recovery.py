"""Measure Falcon recovery under four caller rounding modes on the Core pod.

The deterministic entropy source below is exclusively for public test fixtures.
Each native process handles one fixture. Only public-key fingerprints leave it.
"""
import argparse
import concurrent.futures
import hashlib
import itertools
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
MODES = ('nearest', 'down', 'up', 'zero')
FORMATS = ('Falcon-512', 'Falcon-padded-512')
FIXTURES = range(4)
MARK = '// release-falcon-scoped-rounding-recovery-v1'
NATIVE = r'''
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON

/* SHA-256(domain || fixture || uint64_be(counter)), consumed as a byte stream. */
static uint8_t fixture, block[32];
static uint64_t counter;
static size_t pos = 32;
static void public_fixture_bytes(uint8_t *out, size_t n) {
    static const char domain[] = "Sitoshi/public/Falcon-rounding/v1";
    while (n) {
        if (pos == sizeof block) {
            uint8_t input[sizeof domain - 1 + 1 + 8];
            memcpy(input, domain, sizeof domain - 1);
            input[sizeof domain - 1] = fixture;
            for (int i = 0; i < 8; ++i)
                input[sizeof domain + i] = (uint8_t)(counter >> (56 - 8*i));
            ++counter;
            SHA256(input, sizeof input, block);
            pos = 0;
        }
        size_t take = sizeof block - pos;
        if (take > n) take = n;
        memcpy(out, block + pos, take);
        out += take; pos += take; n -= take;
    }
}
static int mode(const char *s) {
    if (!strcmp(s,"nearest")) return FE_TONEAREST;
    if (!strcmp(s,"down")) return FE_DOWNWARD;
    if (!strcmp(s,"up")) return FE_UPWARD;
    if (!strcmp(s,"zero")) return FE_TOWARDZERO;
    return -1;
}
int main(int argc, char **argv) {
    if (argc != 5) return 1;
    const int caller = mode(argv[1]), guarded = !strcmp(argv[2],"guarded");
    fixture = (uint8_t)atoi(argv[4]);
    setvbuf(stdout, NULL, _IONBF, 0);
    if (caller == -1 || fesetround(caller) || fegetround() != caller) return 2;
    fenv_t saved;
    if (fegetenv(&saved)) return 3;
    if (guarded && fesetround(FE_TONEAREST)) return 4;
    const int selected = guarded ? FE_TONEAREST : caller;
    OQS_init();
    OQS_randombytes_custom_algorithm(public_fixture_bytes);
    OQS_SIG *alg = OQS_SIG_new(argv[3]);
    if (!alg || alg->length_public_key != 897 || fegetround() != selected) return 5;
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    uint8_t *sig = malloc(alg->length_signature), msg[32] = {0}, fp[32];
    size_t siglen = 0;
    if (!pk || !sk || !sig) return 6;
    puts("phase keypair");
    if (OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS) return 7;
    puts("phase fingerprint");
    SHA256(pk, alg->length_public_key, fp);
    printf("pk ");
    for (size_t j = 0; j < sizeof fp; ++j) printf("%02x",fp[j]);
    printf("\n");
    if (guarded) {
        if (fegetround() != FE_TONEAREST) return 8;
        msg[0] = fixture;
        puts("phase signing");
        if (OQS_SIG_sign(alg, sig, &siglen, msg, sizeof msg, sk) != OQS_SUCCESS) return 9;
        puts("phase verification");
        if (OQS_SIG_verify(alg, msg, sizeof msg, sig, siglen, pk) != OQS_SUCCESS) return 10;
        msg[31] ^= 1;
        if (OQS_SIG_verify(alg, msg, sizeof msg, sig, siglen, pk) == OQS_SUCCESS) return 11;
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk); free(sig); OQS_SIG_free(alg); OQS_destroy();
    if (fesetenv(&saved) || fegetround() != caller) return 12;
    puts("done");
    return 0;
}
'''

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(tmp):
    source = tmp / 'rounding.c'
    binary = tmp / 'rounding'
    source.write_text(NATIVE, encoding='utf-8')
    try:
        flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', '--libs', 'liboqs'], text=True, stderr=subprocess.DEVNULL))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    subprocess.run(['cc', '-O2', '-std=c11', '-frounding-math', str(source), '-o', str(binary), *flags, '-lcrypto', '-lm'], check=True, timeout=20)
    return binary


def run_case(binary, case):
    policy, mode, fmt, fixture = case
    limit = 5 if policy == 'raw' else 10
    row = dict(policy=policy, mode=mode, format=fmt, fixture=fixture, deadline_s=limit)
    try:
        proc = subprocess.run([str(binary), mode, policy, fmt, str(fixture)], capture_output=True, timeout=limit)
        output = proc.stdout.decode().splitlines()
    except subprocess.TimeoutExpired as exc:
        output = (exc.stdout or b'').decode().splitlines()
        phases = [s[6:] for s in output if s.startswith('phase ')]
        if policy != 'raw' or phases != ['keypair']:
            raise RuntimeError(f'Incomplete case {case}, phases {phases}') from exc
        return dict(row, outcome='deadline_in_keypair')
    if proc.returncode == 7 and policy == 'raw' and output == ['phase keypair']:
        return dict(row, outcome='keypair_returned_error')
    if proc.returncode or output[-1:] != ['done']:
        raise RuntimeError(f'{case} exited {proc.returncode}: {output}, {proc.stderr[-500:]!r}')
    fingerprints = [line[3:] for line in output if line.startswith('pk ')]
    if len(fingerprints) != 1 or len(bytes.fromhex(fingerprints[0])) != 32:
        raise ValueError(f'invalid fingerprint for {case}')
    return dict(row, outcome='completed', pk_sha256=fingerprints[0])


def summarize(rows):
    by_case = {(r['policy'], r['mode'], r['format'], r['fixture']): r for r in rows}
    baseline = {}
    for fmt, fixture in itertools.product(FORMATS, FIXTURES):
        control = by_case['raw', 'nearest', fmt, fixture]
        if control['outcome'] != 'completed':
            raise RuntimeError(f'Nearest enrollment control incomplete: {control}')
        baseline[fmt, fixture] = control['pk_sha256']
    for fmt in FORMATS:
        if len({baseline[fmt, f] for f in FIXTURES}) != len(FIXTURES):
            raise RuntimeError('Distinct fixture streams produced duplicate enrollment controls')
    summary = {}
    for mode in MODES:
        counts = dict(raw_match=0, raw_different=0, raw_deadline=0, raw_error=0, guarded_match=0)
        for fmt, f in itertools.product(FORMATS, FIXTURES):
            raw = by_case['raw', mode, fmt, f]
            if raw['outcome'] == 'deadline_in_keypair':
                counts['raw_deadline'] += 1
            elif raw['outcome'] == 'keypair_returned_error':
                counts['raw_error'] += 1
            else:
                counts['raw_match' if raw['pk_sha256'] == baseline[fmt, f] else 'raw_different'] += 1
            guarded = by_case['guarded', mode, fmt, f]
            if guarded['pk_sha256'] != baseline[fmt, f]:
                raise RuntimeError(f'Guarded restore differs from raw nearest enrollment: {guarded}')
            counts['guarded_match'] += 1
        summary[mode] = counts
    return summary


def record(summary):
    lines = [MARK, '= Falcon wallet recovery under caller rounding modes',
             'Four public entropy fixtures per Falcon format were enrolled under round-to-nearest on the Core pod. Each recovery ran in a fresh process. The guarded wallet selected round-to-nearest, regenerated the enrolled public-key fingerprint, signed a fresh fixture payment, rejected a changed payment, and restored the caller’s rounding mode. The raw recovery deadline was five seconds per process.', '',
             '#table(columns: 6, [Caller mode], [Raw matches], [Different keys], [Deadline in keygen], [Keygen errors], [Guarded matches],']
    for mode, c in summary.items():
        lines.append(f"[{mode}], [{c['raw_match']}], [{c['raw_different']}], [{c['raw_deadline']}], [{c['raw_error']}], [{c['guarded_match']}],")
    lines += [')', 'Each row covers eight enrollments across Falcon-512 and Falcon-padded-512. A deadline leaves the eventual key unknown. The fingerprints belong to this public fixture stream. Hardware-device leakage, total device RAM, and FN-DSA conformance remain open.', '',
              'Turn 1620 independently located the FE-1 work boundary at 2301/2090 with 2,508 FE-1 checks and six stock-floor checks. ARM64 validation remains pending. Turn 1626 measured 7,144 touched stack bytes for streaming SLH-DSA signing and 15,080 for buffered signing on the Linux host. Both emitted the stock 7,856-byte signature. Annex P remains under Red-Team veto for transaction relay. AP-F14 closed on P.4. AP-F13, AP-F16, and AP-F17 still require reviewed rule text.', '']
    return '\n'.join(lines).encode('utf-8')


def archive(summary):
    before = DRAFT.read_bytes()
    if MARK.encode() in before:
        return 'first measured panel already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        tmp = Path(work)
        # Keep the candidate beside the original so relative Typst imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.falcon-round-', suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(before + b'\n\n' + record(summary))
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'private.pdf')], cwd=ROOT, check=True, timeout=40)
            if DRAFT.read_bytes() != before:
                raise RuntimeError('Working draft changed during private typesetting')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'measured panel archived in private draft'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if digest(PDF) != V08:
        raise RuntimeError('Published v0.8 checksum mismatch')
    with tempfile.TemporaryDirectory() as work:
        binary = build(Path(work))
        cases = list(itertools.product(('guarded', 'raw'), MODES, FORMATS, FIXTURES))
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            rows = list(pool.map(lambda case: run_case(binary, case), cases))
    summary = summarize(rows)
    print(json.dumps(dict(falcon_cases=rows, counts=summary)), flush=True)
    gate = ROOT / 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
    subprocess.run([sys.executable, str(gate)], cwd=ROOT, check=True, timeout=60)
    if digest(PDF) != V08:
        raise RuntimeError('Archive hash changed during replay')
    note = archive(summary) if args.archive else 'read-only replay'
    print(json.dumps(dict(guarded_wallet_panel='PASS', raw_recovery_by_mode=summary, r65_mixed_row_replay='PASS', r65_source_sha256=digest(gate), fixture_source_sha256=digest(Path(__file__)), published_v08_sha256=V08, archive=note, public_release=False)))


if __name__ == '__main__':
    main()
