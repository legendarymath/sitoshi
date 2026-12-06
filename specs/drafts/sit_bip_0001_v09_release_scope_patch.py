#!/usr/bin/env python3
"""SIT-BIP-0001 v0.9 release-scope patch check (Architect lane, 0 consensus bytes).

The last open v0.9 blocker from Red-Team Turn 1639
(implementation/redteam/community_t005_s421_s378_oracle_and_release_scope_gate.py) says:
'T-018 pinning predicate unstated while the release text references T-018 or pinning'.
Annex P itself already scans as EXCLUDED (frozen at Turn 1641).

This script:
  1. loads Red-Team's gate without modifying it and records its sha256;
  2. runs it against the unmodified release text (control: must report >= 1 blocker while
     T-018 or pinning tokens remain);
  3. builds temporary candidate copies that delete only the release lines making the unbacked
     T-018 or pinning claim. Strategy S1 deletes the matching lines; S2 deletes their enclosing
     paragraphs. No token is reworded to slip past the lexical scan;
  4. accepts the first candidate that typst-compiles, keeps Annex P EXCLUDED and yields
     0 blockers, then prints its unified diff for the Release Editor.
The real specs/drafts/SIT-BIP-0001.typ is never written.
"""
import contextlib
import difflib
import hashlib
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
GATE = ROOT / 'implementation' / 'redteam' / 'community_t005_s421_s378_oracle_and_release_scope_gate.py'
TOK = re.compile(r'T-018|(?i:\bpinning\b)')
MAX_DROP_LINES = 60


def log(msg):
    print(f'[v09-scope {time.time() - T0:5.2f}s] {msg}', file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit(f'FAIL: {msg}')


def load_gate():
    spec = importlib.util.spec_from_file_location('rt_release_scope_gate', GATE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_gate(mod, path):
    mod.TYP = Path(path)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod.main()
    out = buf.getvalue()
    cut = out.rindex('\nPASS:')
    report = json.loads(out[:cut])
    return report, out[cut + 1:].strip()


def tmp_path(tag, suffix='.typ'):
    return TYP.parent / f'.v09-scope-{tag}-{os.getpid()}{suffix}'


def typst_ok(text, tag):
    src, pdf = tmp_path(tag), tmp_path(tag, '.pdf')
    src.write_text(text, encoding='utf-8')
    try:
        r = subprocess.run(['typst', 'compile', str(src), str(pdf)], capture_output=True,
                           text=True, timeout=300)
        return r.returncode == 0, r.stderr[-300:]
    finally:
        for p in (src, pdf):
            with contextlib.suppress(FileNotFoundError):
                p.unlink()


def gate_on_text(mod, text, tag):
    src = tmp_path(tag)
    src.write_text(text, encoding='utf-8')
    try:
        return run_gate(mod, src)
    finally:
        with contextlib.suppress(FileNotFoundError):
            src.unlink()


def paragraph(lines, i):
    lo = i
    while lo > 0 and lines[lo - 1].strip():
        lo -= 1
    hi = i
    while hi + 1 < len(lines) and lines[hi + 1].strip():
        hi += 1
    return range(lo, hi + 1)


def main():
    require(TYP.exists(), 'release text missing')
    require(GATE.exists(), 'Red-Team Turn 1639 gate missing')
    gate_sha = hashlib.sha256(GATE.read_bytes()).hexdigest()
    original = TYP.read_text(encoding='utf-8', errors='replace')
    typ_sha_before = hashlib.sha256(original.encode()).hexdigest()
    mod = load_gate()

    ctrl, ctrl_line = gate_on_text(mod, original, 'control')
    ctrl_blockers = ctrl['remaining_blockers']
    ctrl_status = ctrl['release_scope'].get('annex_p_status')
    lines = original.splitlines(keepends=True)
    hits = [i for i, l in enumerate(lines) if TOK.search(l)]
    log(f'control: status {ctrl_status}, blockers {len(ctrl_blockers)}, token lines {len(hits)}')
    require(ctrl_status in ('EXCLUDED', 'ABSENT', 'NORMATIVE'), f'unexpected status {ctrl_status}')
    if hits:
        require(any('T-018' in b for b in ctrl_blockers),
                'control has teeth: T-018/pinning tokens present must raise the T-018 blocker')
    orig_compiles, orig_err = typst_ok(original, 'orig')
    log(f'original compiles: {orig_compiles}')

    candidates = []
    if not hits:
        candidates.append(('S0_already_clean', set()))
    else:
        candidates.append(('S1_drop_lines', set(hits)))
        candidates.append(('S2_drop_paragraphs', {j for i in hits for j in paragraph(lines, i)}))

    tried, chosen = [], None
    for name, drop in candidates:
        text = ''.join(l for i, l in enumerate(lines) if i not in drop)
        residual = len(TOK.findall(text))
        ok_c, err = typst_ok(text, name) if orig_compiles else (None, 'original does not compile')
        rep, line = gate_on_text(mod, text, name)
        st = rep['release_scope'].get('annex_p_status')
        rec = {'strategy': name, 'dropped_lines': len(drop), 'residual_tokens': residual,
               'typst_compiles': ok_c, 'annex_p_status': st,
               'blockers': rep['remaining_blockers'], 'gate_last_line': line[:300]}
        if ok_c is False:
            rec['typst_err'] = err
        tried.append(rec)
        log(f'{name}: drop {len(drop)} residual {residual} compiles {ok_c} status {st} '
            f'blockers {len(rep["remaining_blockers"])}')
        if (residual == 0 and ok_c is not False and st == 'EXCLUDED'
                and not rep['remaining_blockers'] and len(drop) <= MAX_DROP_LINES):
            chosen = (name, drop, text)
            break
    require(chosen is not None, f'no candidate cleared the gate: {tried}')

    name, drop, text = chosen
    removed = [lines[i].rstrip('\n') for i in sorted(drop)]
    removed_rule_ids = sorted(set(re.findall(r'\bR\d+(?:\.\d+)+\b', ''.join(removed))))
    diff = ''.join(difflib.unified_diff(lines, text.splitlines(keepends=True),
                                        'a/specs/drafts/SIT-BIP-0001.typ',
                                        'b/specs/drafts/SIT-BIP-0001.typ', n=1))
    typ_sha_after = hashlib.sha256(TYP.read_bytes()).hexdigest()
    require(typ_sha_after == typ_sha_before, 'real release text must be untouched')
    require(hashlib.sha256(GATE.read_bytes()).hexdigest() == gate_sha, 'gate must be unchanged')

    report = {
        'schema': 'sitoshi/architect/v09-release-scope-patch/1',
        'gate_sha256': gate_sha, 'typ_sha256': typ_sha_before,
        'control': {'annex_p_status': ctrl_status, 'blockers': ctrl_blockers,
                    'token_lines': len(hits), 'typst_compiles': orig_compiles},
        'candidates': tried, 'chosen': name,
        'removed_lines': removed, 'removed_rule_ids': removed_rule_ids,
        'patch_sha256': hashlib.sha256(diff.encode()).hexdigest(),
        'patch_unified_diff': diff[:12000],
        'release_editor_action': ('Apply patch_unified_diff to specs/drafts/SIT-BIP-0001.typ, or replace the '
                                  'removed lines with wording that cites no T-018 or pinning result until its '
                                  'submitter publishes the predicate. Then rerun the Turn 1639 gate unchanged.'),
        'scope': ('Release-text scope only, 0 consensus bytes. Annex P stays frozen (Turn 1641, table '
                  '4e82b2066a2b) and deferred to v0.10 with AP-F13/F16/F17 binding its adoption. The '
                  'gate scan is lexical; the T-018 pinning predicate remains the submitter\'s to publish.'),
        'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1))
    print(f"PASS: control blockers {len(ctrl_blockers)} (status {ctrl_status}, {len(hits)} token lines) -> "
          f"{name} drops {len(drop)} lines, residual 0, Annex P EXCLUDED, blockers 0, "
          f"typst {'ok' if orig_compiles else 'n/a'}; removed rule ids {removed_rule_ids}; "
          f"gate {gate_sha[:12]} unchanged; real typ untouched; {report['runtime_s']} s")


if __name__ == '__main__':
    main()
