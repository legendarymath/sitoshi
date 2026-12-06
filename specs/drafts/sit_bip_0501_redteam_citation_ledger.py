#!/usr/bin/env python3
"""SIT-BIP-0501 (SR-1) Red-Team citation ledger, v2 (adds executable dispositions). 0 consensus bytes.

The ledger maps every implementation/redteam/sit_bip_0501_* audit to the SR-1 drafts
(specs/drafts/sit_bip_0501_*.py) that cite it.

A finding counts as cited when any SR-1 draft (this file excluded) contains its tag, e.g. F36,
R925-F56 or T-0501-F51. A base tag such as F29 also matches its suffixed forms F29b and F29c.
A suffixed tag such as F27c must appear exactly. Audit files with no _fNN tag in their name
count as cited only if their file stem appears in a draft.

The set of uncited findings is pre-registered from the Turn 1997 scan. The ledger exits 1 if
the live set differs in either direction:
  * a new uncited audit means an unresolved finding was added;
  * a pre-registered finding that is now cited means a resolving draft landed, so this ledger
    must be updated to record it.
A citation shows that a draft refers to the finding, not that the draft resolves it.

v2 (Turn 1998): an uncited finding can also be closed by an EXECUTABLE DISPOSITION in this
ledger. A disposition names the live rule that supersedes the audited one and reruns, on every
verify, (a) the Red-Team audit's own reproduction of the defect, unchanged, and (b) the live
rule's unmodified verifier on the same fixtures. A failing disposition fails the ledger.
A finding is OPEN if it is uncited and has no passing disposition. SR-1 cannot leave
UNDER_REVIEW while any finding is open, unless Red-Team withdraws it.

Disposition F33 (Red-Team r8_f32/f33 audit, Turn 1684 R8): R8.2 compared the untweaked BIP-32
key with the output, so honest BIP-86 owners were rejected. Superseded by R9.3-3, where the
verifier derives spk = BIP86(CKDpub(CKDpub((K_acct, c_acct), branch), child)) itself and compares it
with the spent scriptPubKey. R9.20-R9.24 meter that per-claim tweak. Scope: R9.3 has no
script-root field (wire 78 + 9n bytes), so script-tree P2TR outputs are REJECTED. They are
not accepted wrongly, but SR-1H does not serve those owners.
"""
import hashlib
import importlib.util
import json
import re
import sys
import time
from pathlib import Path

T0 = time.time()
SELF = Path(__file__).resolve()
ROOT = SELF.parents[2]
RT = ROOT / 'implementation' / 'redteam'
DR = ROOT / 'specs' / 'drafts'
PREFIX = 'sit_bip_0501_'

EXPECTED_UNCITED = {
    'F11': 'sit_bip_0501_sr1_f11_batch_cancellation_grind_audit.py',
    'F12': 'sit_bip_0501_sr1_f12_query_profile_conformance_audit.py',
    'F22': 'sit_bip_0501_sr1_f22_full_fri_authenticated_floor_audit.py',
    'F28': 'sit_bip_0501_r1508_f28_terminal_codec_duplicate_query_audit.py',
    'F33': 'sit_bip_0501_r8_f32_multitarget_forgery_bound_and_f33_taptweak_audit.py',
    'F44': 'sit_bip_0501_r98_f44_opening_layer_and_homogenized_reprice_audit.py',
    'F55': 'sit_bip_0501_r924_f55_column_fold_floor_audit.py',
    'sr1_fs_grinding_soundness': 'sit_bip_0501_sr1_fs_grinding_soundness_audit.py',
}
MIN_RT_FILES = 50
MIN_DRAFTS = 50
TAG_RE = re.compile(r'_f(\d+)([a-e]?)(?=_)')

F33_AUDIT = RT / 'sit_bip_0501_r8_f32_multitarget_forgery_bound_and_f33_taptweak_audit.py'
R93 = DR / 'sit_bip_0501_r9_3_account_multi_input_statement.py'
R922 = DR / 'sit_bip_0501_r9_22_frozen_claim_surcharge.py'
# Fixed 32-byte genesis tag for the statement digest (regtest genesis block hash, display order).
GENESIS = bytes.fromhex('0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206')


def log(msg):
    print('[0501-ledger %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def cite_re(num, suf):
    if suf:
        return re.compile(r'(?<![A-Za-z0-9])F%s%s(?![A-Za-z0-9])' % (num, suf))
    return re.compile(r'(?<![A-Za-z0-9])F%s(?![0-9])' % num)


# ------------------------------------------------------------------ disposition: F33 (taptweak)
def f33_disposition():
    before = {F33_AUDIT.name: sha_file(F33_AUDIT), R93.name: sha_file(R93)}
    rt = load(F33_AUDIT, 'rt_f33_ledger_v2')
    r93 = load(R93, 'r93_ledger_v2')
    s = r93.s
    n = rt.FIXTURES
    rt_stt = rt.statement_tests()
    keys = ['honest_accept', 'tweak_cross_impl_match', 'private_relation_ok', 'untweaked_reject',
            'script_tree_reject', 'nonhardened_account_reject', 'foreign_account_reject',
            'bad_coin_type_reject', 'bad_purpose_reject']
    cnt = dict.fromkeys(keys, 0)
    reasons = {}
    wire_len = None

    def run(stmt, tx, spent):
        return r93.outcome(lambda: r93.verify_statement(stmt, tx, spent, GENESIS))

    def rejected(label, res):
        reasons.setdefault(label, res[1] if res[0] == 'reject' else 'ACCEPTED')
        return res[0] == 'reject'

    for j in range(n):
        seed = hashlib.sha512(b'Sitoshi/RT/SR1-F32/fixture/%d' % j).digest()
        st, c_par, K, k_acct, c_acct = rt.honest(seed, 86)
        acct = {'index': rt.HARD, 'node': (s.mul(k_acct), c_acct)}
        stmt = r93.make_stmt(acct, [(0, 0, 0)], coin=0x80000000)
        wire_len = len(r93.wire(stmt))
        spk = r93.coin_script(acct, 0, 0)
        cnt['tweak_cross_impl_match'] += spk == '5120' + rt.taproot_output_x(K).hex()
        cnt['private_relation_ok'] += bool(r93.private_relation(stmt, (st['k_par'], c_par)))
        tx, spent = r93.one_input_tx(spk, j)
        cnt['honest_accept'] += run(stmt, tx, spent)[0] == 'ok'
        # The coin literal R8.2 would have matched: an output committing to the untweaked x(K).
        tx_u, sp_u = r93.one_input_tx('5120' + K[0].to_bytes(32, 'big').hex(), j)
        cnt['untweaked_reject'] += rejected('untweaked', run(stmt, tx_u, sp_u))
        root = hashlib.sha256(b'Sitoshi/RT/leaf/%d' % j).digest()
        tx_t, sp_t = r93.one_input_tx('5120' + rt.taproot_output_x(K, root).hex(), j)
        cnt['script_tree_reject'] += rejected('script_tree', run(stmt, tx_t, sp_t))
        cnt['nonhardened_account_reject'] += rejected('nonhardened', run(dict(stmt, account_index=5), tx, spent))
        cnt['bad_coin_type_reject'] += rejected('coin_type', run(dict(stmt, coin_type=0x80000002), tx, spent))
        cnt['bad_purpose_reject'] += rejected('purpose', run(dict(stmt, purpose=0x80000054), tx, spent))
        _, _, _, k1, c1 = rt.honest(seed, 86, 1)
        acct1 = {'index': rt.HARD + 1, 'node': (s.mul(k1), c1)}
        stmt1 = r93.make_stmt(acct1, [(0, 0, 0)], coin=0x80000000)
        cnt['foreign_account_reject'] += rejected('foreign', run(stmt1, tx, spent))

    r93_text = R93.read_text(encoding='utf-8')
    r922_text = R922.read_text(encoding='utf-8')
    evidence = {
        'R9.3-3 verifier derives BIP-86 output': 'spk = BIP86(CKDpub(CKDpub((K_acct, c_acct), branch), child_index))' in r93_text,
        'R9.3-2 hardened account index': 'account_index >= 2^31' in r93_text,
        'R9.22 charge meters the tweak': 'CKDpub + BIP-86 taptweak + script compare' in r922_text,
    }
    checks = {
        'rt_reproduces_defect_literal_0': rt_stt['bip86_literal'] == 0,
        'rt_r82a_fix_accepts_all': rt_stt['bip86_r85'] == n,
        'rt_tree_needs_root': rt_stt['tree_with_root'] == n and rt_stt['tree_without_root'] == 0,
        'wire_has_no_root_field': wire_len == 78 + 9,
        'evidence_strings': all(evidence.values()),
        'sources_unchanged': before == {F33_AUDIT.name: sha_file(F33_AUDIT), R93.name: sha_file(R93)},
    }
    for k in keys:
        checks['r93_' + k] = cnt[k] == n
    failed = sorted(k for k, v in checks.items() if not v)
    return {
        'finding': 'F33', 'kind': 'SUPERSEDED_BY_LIVE_RULE', 'fixtures': n,
        'rt_statement_tests': rt_stt, 'r93_counts': cnt, 'reject_reasons': reasons,
        'wire_len_one_claim': wire_len, 'evidence': evidence, 'sources_sha256': before,
        'scope': ('R9.3 serves BIP-86 key-path outputs only (no script root on the wire). Script-tree P2TR '
                  'outputs are rejected (fail closed), not accepted wrongly; their owners are outside SR-1H.'),
        'checks': checks, 'failed': failed, 'status': 'FAIL' if failed else 'PASS'}


DISPOSITIONS = {
    'F33': {'resolved_by': 'specs/drafts/sit_bip_0501_r9_3_account_multi_input_statement.py#R9.3-3',
            'check': f33_disposition},
}


def main():
    fails = []
    rt_files = sorted(p for p in RT.glob(PREFIX + '*.py'))
    drafts = sorted(p for p in DR.glob(PREFIX + '*.py') if p.resolve() != SELF)
    if len(rt_files) < MIN_RT_FILES:
        fails.append('only %d SR-1 Red-Team files found (< %d)' % (len(rt_files), MIN_RT_FILES))
    if len(drafts) < MIN_DRAFTS:
        fails.append('only %d SR-1 drafts found (< %d)' % (len(drafts), MIN_DRAFTS))
    texts = {p.name: p.read_text(encoding='utf-8', errors='replace') for p in drafts}
    manifest = hashlib.sha256()
    for p in rt_files:
        manifest.update(p.name.encode() + b'\0' + hashlib.sha256(p.read_bytes()).digest())
    log('scan: %d Red-Team files, %d drafts' % (len(rt_files), len(drafts)))

    rows = []
    for p in rt_files:
        stem = p.stem
        tags = [('F%s%s' % (n, s), n, s) for n, s in TAG_RE.findall(stem)]
        if not tags:
            key = stem[len(PREFIX):]
            if key.endswith('_audit'):
                key = key[:-len('_audit')]
            hits = sorted(n for n, t in texts.items() if stem in t)
            rows.append({'key': key, 'kind': 'PATH', 'redteam_file': p.name,
                         'citing_drafts': hits, 'cited': bool(hits)})
            continue
        for tag, n, s in tags:
            rx = cite_re(n, s)
            hits = sorted(name for name, t in texts.items() if rx.search(t))
            rows.append({'key': tag, 'kind': 'TAG', 'redteam_file': p.name,
                         'citing_drafts': hits, 'cited': bool(hits)})

    uncited = {r['key']: r['redteam_file'] for r in rows if not r['cited']}
    new_uncited = sorted(set(uncited) - set(EXPECTED_UNCITED))
    now_cited = sorted(set(EXPECTED_UNCITED) - set(uncited))
    file_mismatch = sorted(k for k in set(uncited) & set(EXPECTED_UNCITED)
                           if uncited[k] != EXPECTED_UNCITED[k])
    if new_uncited:
        fails.append('new uncited SR-1 findings (no draft cites them): %s' % new_uncited)
    if now_cited:
        fails.append('pre-registered findings are now cited; record the resolving draft and update this ledger: %s' % now_cited)
    if file_mismatch:
        fails.append('uncited finding maps to an unexpected audit file: %s' % file_mismatch)
    keys = [r['key'] for r in rows]
    dup = sorted({k for k in keys if keys.count(k) > 1})

    dispositions = {}
    for key, d in DISPOSITIONS.items():
        if key not in EXPECTED_UNCITED:
            fails.append('disposition for a finding that is not pre-registered: %s' % key)
        try:
            res = d['check']()
        except Exception as exc:  # a crashing disposition is a failing disposition
            res = {'status': 'FAIL', 'failed': ['exception: %r' % (exc,)]}
        res['resolved_by'] = d['resolved_by']
        dispositions[key] = res
        log('disposition %s: %s %s' % (key, res['status'], res.get('failed')))
        if res['status'] != 'PASS':
            fails.append('disposition %s failed: %s' % (key, res.get('failed')))
    closed = sorted(k for k, v in dispositions.items() if v['status'] == 'PASS')
    open_findings = sorted(set(uncited) - set(closed))
    if not fails and len(open_findings) != len(EXPECTED_UNCITED) - len(DISPOSITIONS):
        fails.append('open-finding count drift: %s' % open_findings)

    path_only = sorted(r['key'] for r in rows if r['kind'] == 'PATH' and r['cited'])
    tag_rows = [r for r in rows if r['kind'] == 'TAG']
    out = {
        'spec': 'SIT-BIP-0501 Red-Team citation ledger v2',
        'consensus_bytes': 0,
        'redteam_files': len(rt_files),
        'drafts_scanned': len(drafts),
        'findings_total': len(rows),
        'findings_tagged': len(tag_rows),
        'findings_path_only': len(rows) - len(tag_rows),
        'cited': sum(1 for r in rows if r['cited']),
        'uncited': dict(sorted(uncited.items())),
        'dispositions': dispositions,
        'closed_by_disposition': closed,
        'open_findings': open_findings,
        'path_only_cited': path_only,
        'duplicate_tags_across_files': dup,
        'redteam_manifest_sha256': manifest.hexdigest(),
        'source_sha256': hashlib.sha256(SELF.read_bytes()).hexdigest(),
        'rows': [{'key': r['key'], 'kind': r['kind'], 'redteam_file': r['redteam_file'],
                  'n_citing': len(r['citing_drafts']),
                  'last_citing_draft': r['citing_drafts'][-1] if r['citing_drafts'] else None}
                 for r in rows],
        'next_action': 'Each open finding needs a resolving SR-1 draft, a passing disposition here, or a Red-Team withdrawal before SIT-BIP-0501 can leave UNDER_REVIEW.',
        'fails': fails,
        'status': 'FAIL' if fails else 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    log('uncited %s | new %s | now cited %s | closed %s | open %s' % (
        sorted(uncited), new_uncited, now_cited, closed, open_findings))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if fails:
        print('FAIL: 0501-ledger | ' + ' ; '.join(fails))
        return 1
    f33 = dispositions.get('F33', {})
    c = f33.get('r93_counts', {})
    print('PASS: 0501-ledger v2 | %d Red-Team files -> %d findings | %d cited, %d uncited | closed by disposition %s | open %d %s | '
          'F33: RT literal %d/%d, R9.3 honest %d/%d, tweak match %d/%d, untweaked/tree/nonhardened/foreign rejected %d/%d/%d/%d | %.2f s' % (
              len(rt_files), len(rows), out['cited'], len(uncited), closed, len(open_findings), open_findings,
              f33.get('rt_statement_tests', {}).get('bip86_literal', -1), f33.get('fixtures', 0),
              c.get('honest_accept', 0), f33.get('fixtures', 0), c.get('tweak_cross_impl_match', 0), f33.get('fixtures', 0),
              c.get('untweaked_reject', 0), c.get('script_tree_reject', 0), c.get('nonhardened_account_reject', 0),
              c.get('foreign_account_reject', 0), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
