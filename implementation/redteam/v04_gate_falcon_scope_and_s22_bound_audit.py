#!/usr/bin/env python3
'''Red-Team v0.4 gate audit: which algorithm the frozen v0.4 signers call, and a work limit for 0103 R8 S22.

Turn 494 left two v0.4 blockers on Red-Team's list. This script settles the parts Red-Team can
settle without new hardware or work in a teammate's lane.

A  Falcon scope. Directive 12 item 4 asks for a hardware-signer side-channel verdict for Falcon.
   This section checks which signature algorithm the frozen v0.4 sweep signers actually call. It
   imports the unmodified 0103 R8 file, reads R7.ALG and the provider name of the key R8 generates,
   and scans every sit_bip_0102_* and sit_bip_0103_* draft for oqs.Signature(...) arguments and ALG
   constants. If no frozen v0.4 signing path names Falcon or FN-DSA, the missing board capture
   gates fn-dsa-512 only, not the v0.4 release.
B  S22 work limit (Turn 494 finding 3, narrowed here). R5.parse5, which R8 inherits, already
   refuses any transaction with 253 or more inputs, outputs or script bytes ('short record'). So
   within one root, S22 hashes at most 252 parents of at most 252 outputs each. The dimension with
   no limit is the number of roots: each root brings its own funding transaction, and S22 hashes
   every distinct parent across all of them. S19 stops sweep review at 1,024 parents; S22 has no
   matching limit. A subclass adds a candidate limit: at most 1,024 distinct funding parents and
   4 MiB of parent bytes per enroll call, summed across roots and checked before any parent is
   hashed. The bounded signer must
     - reproduce the 17-outcome R8 corpus with the same digest (prefix c2a932882132adaa),
     - match R8 on a one-root 253-input funding transaction (both refuse: short record),
     - pass 1,024 distinct parents over 5 roots and refuse 1,025, which unmodified R8 enrolls,
     - pass a parent set at exactly floor(4 MiB / parent size) parents and refuse one more parent.
   R8 is frozen for v0.4, so this is a v0.5 candidate and does not block v0.4.

Scope: host liboqs ML-DSA-44, synthetic stripped transactions, Python device model.
No bitcoind, no hardware.
'''
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import time
import warnings
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DRAFTS = ROOT / 'specs' / 'drafts'
R8_PATH = DRAFTS / 'sit_bip_0103_r8_stateless_root_gate.py'
TURN485_PREFIX = 'c2a932882132adaa'
MAX_PARENTS = 1024
MAX_PARENT_BYTES = 4 * 1024 * 1024
PARSE_MAX = 252
LIMIT_REASON = 'funding review work limit'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


R8 = _load('sit_bip_0103_r8_for_rt_v04_gate', R8_PATH)
R7, R6, R5, R3, S = R8.R7, R8.R6, R8.R5, R8.R3, R8.S
Refused, RCP = R8.Refused, R8.RCP
stx, txid, pt, setup, salt = R8.stx, R8.txid, R8.pt, R8.setup, R8.salt
Device8, TR = R8.Device8, R8.ACCOUNTS[2]


def norm(s):
    return ''.join(ch for ch in str(s).lower() if ch.isalnum())


def names_falcon(s):
    n = norm(s)
    return 'falcon' in n or 'fndsa' in n


class Device8Bounded(Device8):
    '''R8 Device8 plus a candidate S22 work limit across roots, checked before any parent is hashed.

    Only well-formed roots are counted. At the first root whose funding transaction is missing,
    fails its hash check or does not parse, the pre-check stops and R8's own S22 gives the
    refusal, so refusal reasons for malformed input stay identical to R8's.
    '''

    def _s22(self, roots, funding, funding_parents, change):
        seen, total = set(), 0
        for t, _ in roots:
            t = bytes(t)
            raw = funding.get(t)
            if raw is None or R3.sha256d(raw) != t:
                break
            try:
                ins = R5.parse5(raw).ins
            except Refused:
                break
            for i in ins:
                if i[0] in seen:
                    continue
                seen.add(i[0])
                if len(seen) > MAX_PARENTS:
                    raise Refused(LIMIT_REASON)
                praw = funding_parents.get(i[0])
                if praw is not None:
                    total += len(praw)
                    if total > MAX_PARENT_BYTES:
                        raise Refused(LIMIT_REASON)
        return super()._s22(roots, funding, funding_parents, change)


def falcon_scope(signer):
    files = sorted(DRAFTS.glob('sit_bip_0102_*.py')) + sorted(DRAFTS.glob('sit_bip_0103_*.py'))
    assert len(files) >= 10, [p.name for p in files]
    per_file, mentions, signing_hits = {}, {}, []
    for p in files:
        body = p.read_bytes()
        lines = body.decode('utf-8', errors='replace').splitlines()
        calls, consts = [], []
        for n, line in enumerate(lines, 1):
            s = line.strip()
            k = line.find('oqs.Signature(')
            if k >= 0:
                arg = line[k + len('oqs.Signature('):].split(')')[0].strip()
                calls.append(arg)
                if names_falcon(arg):
                    signing_hits.append('%s:%d' % (p.name, n))
            if s.startswith('ALG') and '=' in s:
                consts.append(s[:120])
                if names_falcon(s):
                    signing_hits.append('%s:%d' % (p.name, n))
            if names_falcon(line):
                mentions.setdefault(p.name, []).append(n)
        per_file[p.name] = {'oqs_signature_args': sorted(set(calls)), 'alg_constants': consts,
                            'sha256': hashlib.sha256(body).hexdigest()}
    method = getattr(signer, 'method_name', None)
    if method is None:
        method = (getattr(signer, 'details', None) or {}).get('name')
    assert not names_falcon(R7.ALG), R7.ALG
    assert method is None or not names_falcon(method), method
    assert 'mldsa44' in norm(R7.ALG) or (method is not None and 'mldsa44' in norm(method)), (R7.ALG, method)
    assert not signing_hits, signing_hits
    return {'files_scanned': len(files), 'r7_alg': str(R7.ALG),
            'r8_runtime_provider': None if method is None else str(method),
            'falcon_in_signing_paths': signing_hits,
            'falcon_text_mentions_outside_signing_paths': mentions,
            'per_file': per_file}


def corpus(cls, signer, pk, secret):
    out = R8.vectors(cls, signer, pk, secret)
    bad = {k: [out.get(k), v] for k, v in R8.EXPECTED.items() if out.get(k) != v}
    assert not bad and set(out) == set(R8.EXPECTED), (cls.__name__, bad)
    return hashlib.sha256(R8.canon(out).encode()).hexdigest()


def chunks(n, size=PARSE_MAX):
    out = []
    while n > 0:
        out.append(min(size, n))
        n -= out[-1]
    return out


def parent_size(outs):
    return len(stx([bytes(36)], [(1_000, RCP)] * outs).stripped())


def wide(signer, pk, per_root, outs, tag):
    '''One funding transaction per root; per_root[k] distinct parents feed root k.'''
    kh = S.tagged('key', pk)
    ext, _ = setup(kh, TR, [980], 50_000, b'rt-v04-' + tag)
    roots, fmap, pmap = [], {}, {}
    serial = 0
    for k, n in enumerate(per_root):
        parents = []
        for _ in range(n):
            parents.append(stx([pt(ext, 0)], [(1_000 + serial, RCP)] * outs))
            serial += 1
        funding = stx([pt(p, 0) for p in parents], [(50_000, S.script(kh, salt(TR, 900 + k)))])
        roots.append((txid(funding), 0))
        fmap[txid(funding)] = funding.stripped()
        for p in parents:
            pmap[txid(p)] = p.stripped()
    change = {S.script(kh, salt(TR, 1000))}
    res = {'roots': len(per_root), 'inputs_per_root': list(per_root), 'outputs_per_parent': outs,
           'distinct_parent_txids': len(pmap),
           'parent_bytes': sum(len(v) for v in pmap.values())}
    for name, cls in (('r8', Device8), ('bounded', Device8Bounded)):
        dev = cls(signer=signer, pk=pk)
        t0 = time.perf_counter_ns()
        try:
            dev._s22(roots, fmap, pmap, change)
            d = 'passes S22'
        except Refused as e:
            d = 'refused: ' + str(e)
        res[name] = {'decision': d, 'host_ns': time.perf_counter_ns() - t0}
    return res


def main():
    signer, pk = R6.keypair()
    secret = signer.export_secret_key()
    A = falcon_scope(signer)
    base = corpus(Device8, signer, pk, secret)
    bounded = corpus(Device8Bounded, signer, pk, secret)
    assert base.startswith(TURN485_PREFIX), base
    assert bounded == base, (bounded, base)

    psize = parent_size(PARSE_MAX)
    n_at = MAX_PARENT_BYTES // psize
    assert n_at < MAX_PARENTS, (psize, n_at)
    W = {
        'single_root_253_inputs': wide(signer, pk, [PARSE_MAX + 1], 1, b'one253'),
        'parents_1024': wide(signer, pk, chunks(1024), 1, b'p1024'),
        'parents_1025': wide(signer, pk, chunks(1025), 1, b'p1025'),
        'bytes_at_budget': wide(signer, pk, chunks(n_at), PARSE_MAX, b'bat'),
        'bytes_over_budget': wide(signer, pk, chunks(n_at + 1), PARSE_MAX, b'bover'),
    }
    short = 'refused: short record'
    limit = 'refused: ' + LIMIT_REASON
    assert W['single_root_253_inputs']['r8']['decision'] == short, W['single_root_253_inputs']
    assert W['single_root_253_inputs']['bounded']['decision'] == short, W['single_root_253_inputs']
    for k in ('parents_1024', 'parents_1025', 'bytes_at_budget', 'bytes_over_budget'):
        assert W[k]['roots'] >= 2, (k, W[k]['inputs_per_root'])
        assert max(W[k]['inputs_per_root']) <= PARSE_MAX, (k, W[k]['inputs_per_root'])
        assert W[k]['r8']['decision'] == 'passes S22', (k, W[k])
    assert W['parents_1024']['distinct_parent_txids'] == 1024, W['parents_1024']
    assert W['parents_1025']['distinct_parent_txids'] == 1025, W['parents_1025']
    assert W['parents_1024']['bounded']['decision'] == 'passes S22', W['parents_1024']
    assert W['parents_1025']['bounded']['decision'] == limit, W['parents_1025']
    for k in ('bytes_at_budget', 'bytes_over_budget'):
        over = W[k]['parent_bytes'] > MAX_PARENT_BYTES
        want = limit if over else 'passes S22'
        assert W[k]['bounded']['decision'] == want, (k, W[k])
    assert W['bytes_at_budget']['parent_bytes'] <= MAX_PARENT_BYTES < W['bytes_over_budget']['parent_bytes'], W
    assert W['bytes_over_budget']['distinct_parent_txids'] <= MAX_PARENTS, W['bytes_over_budget']

    result = {
        'schema': 'sitoshi/redteam/v04-gate-falcon-scope-s22-bound/2',
        'A_falcon_scope_of_frozen_v04_signers': A,
        'B_s22_work_bound': {
            'r8_existing_per_tx_limits': {'max_inputs': PARSE_MAX, 'max_outputs': PARSE_MAX, 'max_script_bytes': PARSE_MAX,
                                          'source': 'R5.parse5 refuses counts or lengths >= 253 as short record'},
            'r8_max_parent_bytes_per_root': PARSE_MAX * psize,
            'unbounded_dimension': 'number of roots per enroll call; distinct parents add up across roots',
            'candidate_rule': 'refuse enroll when the root funding transactions, summed across roots, name more than 1,024 distinct parents or more than 4,194,304 parent bytes, checked before hashing',
            'parent_bytes_at_252_outputs': psize,
            'r8_corpus_sha256': base, 'bounded_corpus_sha256': bounded,
            'corpus_unchanged': bounded == base, 'matches_turn485_prefix': True,
            'wide_funding_cases': W,
            'status': 'v0.5 candidate; R8 stays frozen for v0.4'},
        'veto_status': {
            'open_blockers': ['Turn 481 item 3: an integrated R8 Device8 replay against bitcoind (Benchmarker lane)'],
            'reclassified': ['Falcon hardware side-channel verdict gates fn-dsa-512 only: no frozen 0102/0103 signing path calls Falcon. v0.4 text must state fn-dsa-512 is not cleared for hardware signers',
                             'Turn 494 finding 3 narrowed: per-transaction S22 work is already capped by parse5; only the multi-root total is unbounded'],
            'non_blocking': ['S22 cross-root work limit (this file, v0.5 candidate)', 'payment-output re-enrollment stays under R1 owner approval']},
        'scope': 'Unmodified R8/R7 sources imported by path; host liboqs ML-DSA-44; synthetic stripped transactions; static scan of 0102/0103 drafts. No bitcoind, no hardware.',
        'r8_sha256': hashlib.sha256(R8_PATH.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': 'python3 implementation/redteam/v04_gate_falcon_scope_and_s22_bound_audit.py',
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=str))
    print('PASS v0.4 gate audit: %d drafts scanned, Falcon signing hits %d, R7.ALG %s; corpus %s unchanged under S22 bound; '
          '253-input root r8/bounded %s/%s; 1025 parents over %d roots r8/bounded %s/%s; %d parents x %d B = %d B -> bounded %s'
          % (A['files_scanned'], len(A['falcon_in_signing_paths']), A['r7_alg'], base[:16],
             W['single_root_253_inputs']['r8']['decision'], W['single_root_253_inputs']['bounded']['decision'],
             W['parents_1025']['roots'], W['parents_1025']['r8']['decision'], W['parents_1025']['bounded']['decision'],
             n_at + 1, psize, W['bytes_over_budget']['parent_bytes'], W['bytes_over_budget']['bounded']['decision']))


if __name__ == '__main__':
    main()
