"""Replay NIST ACVP external pure-mode sigVer cases against the installed liboqs.

Run from any directory. The default selects the last NIST repository revision
before a fixed date. Pass --revision with the printed commit to repeat a run.
--vector-root accepts an offline copy of gen-val/json-files from that revision.
Every receipt includes the SHA-256 of the actual prompt and answer bytes.
"""
import argparse
import ctypes as C
import ctypes.util
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from urllib.request import Request, urlopen

REPO = 'usnistgov/ACVP-Server'
CUTOFF = '2025-12-31T23:59:59Z'
PROFILES = (
    ('ML-DSA-sigVer-FIPS204', 'ML-DSA-44', 1312, 2420),
    ('SLH-DSA-sigVer-FIPS205', 'SLH-DSA-SHA2-128s', 32, 7856),
)


def fetch(url):
    req = Request(url, headers={'User-Agent': 'sitoshi-acvp-replay'})
    with urlopen(req, timeout=120) as response:
        return response.read()


def resolve_revision(value):
    if value is None:
        url = f'https://api.github.com/repos/{REPO}/commits?until={CUTOFF}&per_page=1'
        value = json.loads(fetch(url))[0]['sha']
    if not re.fullmatch(r'[0-9a-f]{40}', value):
        raise ValueError('a full Git commit is required')
    return value


def read_document(root, revision, suite, name):
    if root is None:
        url = f'https://raw.githubusercontent.com/{REPO}/{revision}/gen-val/json-files/{suite}/{name}'
        raw = fetch(url)
    else:
        raw = (root / suite / name).read_bytes()
    obj = json.loads(raw)
    records = obj if isinstance(obj, list) else [obj]
    docs = [r for r in records if isinstance(r, dict) and 'testGroups' in r]
    if len(docs) != 1:
        raise ValueError(f'{suite}/{name}: expected one vector set')
    return docs[0], hashlib.sha256(raw).hexdigest()


def bind(lib, name, result, *args):
    func = getattr(lib, name)
    func.restype = result
    func.argtypes = list(args)
    return func


class Provider:
    def __init__(self):
        lib = C.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
        self.lib = lib
        bind(lib, 'OQS_init', None)()
        self.version = bind(lib, 'OQS_version', C.c_char_p)().decode()
        count = bind(lib, 'OQS_SIG_alg_count', C.c_int)()
        identifier = bind(lib, 'OQS_SIG_alg_identifier', C.c_char_p, C.c_size_t)
        enabled = bind(lib, 'OQS_SIG_alg_is_enabled', C.c_int, C.c_char_p)
        names = [identifier(i) for i in range(count)]
        self.names = [n.decode() for n in names if n and enabled(n)]
        self.create = bind(lib, 'OQS_SIG_new', C.c_void_p, C.c_char_p)
        self.free = bind(lib, 'OQS_SIG_free', None, C.c_void_p)
        binary = C.c_char_p
        length = C.c_size_t
        self.raw = bind(lib, 'OQS_SIG_verify', C.c_int, C.c_void_p, binary, length, binary, length, binary)
        self.ctx = bind(lib, 'OQS_SIG_verify_with_ctx_str', C.c_int, C.c_void_p, binary, length, binary, length, binary, length, binary)

    def paths(self, profile):
        norm = lambda name: re.sub('[^a-z0-9]', '', name.lower())
        native = {norm(profile)}
        if profile.startswith('SLH'):
            native.update(('slhdsapuresha2128s', 'slhdsasha2128spure'))
        paths = [(n, 'native pure') for n in self.names if norm(n) in native]
        if profile.startswith('SLH'):
            paths.extend((n, 'SPHINCS+ with explicit FIPS 205 framing') for n in self.names if norm(n) == 'sphincssha2128ssimple')
        if not paths:
            raise RuntimeError(f'no eligible installed provider for {profile}: {self.names}')
        return paths


def read_cases(prompt, answers, profile):
    if prompt.get('vsId') != answers.get('vsId'):
        raise ValueError('prompt and answer vector set IDs differ')
    verdicts = {}
    for group in answers['testGroups']:
        for test in group['tests']:
            key = (group['tgId'], test['tcId'])
            verdict = test['testPassed']
            if key in verdicts or type(verdict) is not bool:
                raise ValueError(f'invalid answer record {key}')
            verdicts[key] = verdict
    seen = set()
    for group in prompt['testGroups']:
        if group.get('parameterSet', '').lower() != profile.lower():
            continue
        if group.get('signatureInterface', '').lower() != 'external' or group.get('preHash', '').lower() != 'pure':
            continue
        for test in group['tests']:
            key = (group['tgId'], test['tcId'])
            if key in seen:
                raise ValueError(f'duplicate prompt record {key}')
            seen.add(key)
            fields = {**group, **test}
            pk, msg, sig, ctx = (bytes.fromhex(fields[k]) for k in ('pk', 'message', 'signature', 'context'))
            if len(ctx) > 255:
                raise ValueError(f'context exceeds the external interface at {key}')
            yield key, verdicts[key], pk, msg, sig, ctx


def replay(provider, name, path, cases, pk_width, sig_width):
    handle = provider.create(name.encode())
    if not handle:
        raise RuntimeError(f'OQS_SIG_new failed for {name}')
    legacy = path.startswith('SPHINCS+')
    counts = Counter()
    lengths = set()
    failures = []

    def verify(pk, msg, sig, ctx):
        if legacy:
            framed = bytes((0, len(ctx))) + ctx + msg
            return provider.raw(handle, framed, len(framed), sig, len(sig), pk) == 0
        return provider.ctx(handle, msg, len(msg), sig, len(sig), ctx, len(ctx), pk) == 0

    try:
        for key, expected, pk, msg, sig, ctx in cases:
            counts['published_accept' if expected else 'published_reject'] += 1
            # OQS_SIG_verify takes a public-key pointer without a length.
            if len(pk) != pk_width or len(sig) != sig_width:
                counts['rejected_by_wallet_width_gate'] += 1
                result = False
            else:
                counts['submitted_to_provider'] += 1
                result = verify(pk, msg, sig, ctx)
            if result != expected:
                failures.append([key, 'published verdict', expected, result])
            if not (expected and result):
                continue
            lengths.add((len(pk), len(sig)))
            counts['positive_nonempty_context'] += int(bool(ctx))
            changed = bytes((ctx[0] ^ 1,)) + ctx[1:] if ctx else b'\x00'
            if verify(pk, msg, sig, changed):
                failures.append([key, 'accepted changed context'])
            else:
                counts['changed_context_rejected'] += 1
            if legacy:
                if provider.raw(handle, msg, len(msg), sig, len(sig), pk) == 0:
                    failures.append([key, 'accepted without FIPS 205 framing'])
                else:
                    counts['unframed_message_rejected'] += 1
    finally:
        provider.free(handle)
    for required in ('published_accept', 'published_reject', 'positive_nonempty_context', 'changed_context_rejected'):
        if not counts[required]:
            failures.append(['coverage missing', required])
    return {'provider': name, 'path': path, 'counts': dict(counts), 'positive_pk_sig_bytes': sorted(lengths), 'failure_count': len(failures), 'first_failures': failures[:10]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--revision')
    parser.add_argument('--vector-root', type=Path)
    args = parser.parse_args()
    if args.vector_root and not args.revision:
        parser.error('--vector-root requires the source --revision')
    revision = resolve_revision(args.revision)
    provider = Provider()
    receipt = {'repository': REPO, 'revision': revision, 'liboqs': provider.version, 'suites': {}}
    good = True
    for suite, profile, pk_width, sig_width in PROFILES:
        entry = {}
        receipt['suites'][suite] = entry
        try:
            prompt, entry['prompt_sha256'] = read_document(args.vector_root, revision, suite, 'prompt.json')
            answers, entry['answers_sha256'] = read_document(args.vector_root, revision, suite, 'expectedResults.json')
            cases = list(read_cases(prompt, answers, profile))
            del prompt, answers
            entry['profiles_tested'] = []
            for name, path in provider.paths(profile):
                result = replay(provider, name, path, cases, pk_width, sig_width)
                entry['profiles_tested'].append(result)
                good = good and result['failure_count'] == 0
        except Exception as exc:
            entry['error'] = f'{type(exc).__name__}: {exc}'
            good = False
    receipt['passed'] = good
    print(json.dumps(receipt, sort_keys=True), flush=True)
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
