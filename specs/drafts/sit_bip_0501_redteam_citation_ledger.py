#!/usr/bin/env python3
"""SIT-BIP-0501 (SR-1) Red-Team citation ledger. 0 consensus bytes.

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
A citation shows that a draft refers to the finding, not that the draft resolves it. Closure
still needs a resolving draft or a Red-Team withdrawal for each row.
"""
import hashlib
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


def log(msg):
    print('[0501-ledger %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr)


def cite_re(num, suf):
    if suf:
        return re.compile(r'(?<![A-Za-z0-9])F%s%s(?![A-Za-z0-9])' % (num, suf))
    return re.compile(r'(?<![A-Za-z0-9])F%s(?![0-9])' % num)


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

    path_only = sorted(r['key'] for r in rows if r['kind'] == 'PATH' and r['cited'])
    tag_rows = [r for r in rows if r['kind'] == 'TAG']
    out = {
        'spec': 'SIT-BIP-0501 Red-Team citation ledger',
        'consensus_bytes': 0,
        'redteam_files': len(rt_files),
        'drafts_scanned': len(drafts),
        'findings_total': len(rows),
        'findings_tagged': len(tag_rows),
        'findings_path_only': len(rows) - len(tag_rows),
        'cited': sum(1 for r in rows if r['cited']),
        'uncited': dict(sorted(uncited.items())),
        'path_only_cited': path_only,
        'duplicate_tags_across_files': dup,
        'redteam_manifest_sha256': manifest.hexdigest(),
        'source_sha256': hashlib.sha256(SELF.read_bytes()).hexdigest(),
        'rows': [{'key': r['key'], 'kind': r['kind'], 'redteam_file': r['redteam_file'],
                  'n_citing': len(r['citing_drafts']),
                  'last_citing_draft': r['citing_drafts'][-1] if r['citing_drafts'] else None}
                 for r in rows],
        'next_action': 'Each uncited row needs a resolving SR-1 draft that cites it or a Red-Team withdrawal before SIT-BIP-0501 can leave UNDER_REVIEW.',
        'fails': fails,
        'status': 'FAIL' if fails else 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    log('uncited %s | new %s | now cited %s' % (sorted(uncited), new_uncited, now_cited))
    print(json.dumps(out, indent=1, sort_keys=True))
    if fails:
        print('FAIL: 0501-ledger | ' + ' ; '.join(fails))
        return 1
    print('PASS: 0501-ledger | %d Red-Team files -> %d findings | %d cited, %d uncited %s | path-only %s | %d drafts | %.2f s' % (
        len(rt_files), len(rows), out['cited'], len(uncited), sorted(uncited), path_only,
        len(drafts), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
