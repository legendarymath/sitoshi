#!/usr/bin/env python3
'''Render check for the SIT-BIP-0001 v0.4 rule text (SIT-BIP-0102 R5.4, SIT-BIP-0103 R8). No rule change.

Turn 541 produced the Typst fragment for both adopted drafts, with every number filled from a
passing gate, but nobody had compiled it. The Release Editor's PDF reader checks (Turns 531, 540)
stopped because pypdf and PyMuPDF are absent on the pod and pip install fails there.

This script:
  1. runs specs/drafts/sit_bip_v04_rule_text.py unmodified and takes its fragment and values;
  2. checks the fragment hash and that TEMPLATE.format(values) reproduces the fragment exactly;
  3. compiles the fragment with typst into a PDF;
  4. reads the PDF back with a standard-library reader (zlib + ToUnicode CMaps, no pypdf) and
     requires every placeholder value and 5 key phrases to appear in the rendered text;
  5. kills 4 mutants: three fragments with one number or hash changed, and a reader that ignores
     ToUnicode; each must lose the targeted value;
  6. if pdftotext exists, cross-checks the same values with it.

'--extract FILE.pdf' prints the stdlib reader's text as JSON, so the Release Editor can read a
compiled release PDF without pypdf.
'''
import hashlib
import importlib.util
import json
import re
import shutil
import string
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RULE_TEXT = 'specs/drafts/sit_bip_v04_rule_text.py'
RULE_PASS = 'PASS v0.4 rule text'
PHRASES = ['refused: bump fee above approved ceiling', 'parent work limit', 'SIT-BIP-0102 R5.4',
           'SIT-BIP-0103 R8', 'ADOPTED for v0.4']
PREAMBLE = ('#set document(title: "SIT-BIP-0001 v0.4 rule text render check")\n'
            '#set page(paper: "us-letter", margin: 0.9in)\n'
            '#set text(size: 10.5pt)\n\n'
            '= SIT-BIP-0001 v0.4 rule text\n\n')

WS = set(b' \t\r\n\f\x00')
DELIMS = set(b'()<>[]{}/%')
OBJ_RE = re.compile(rb'(\d+)\s+(\d+)\s+obj\b')
ESC = {0x6E: 10, 0x72: 13, 0x74: 9, 0x62: 8, 0x66: 12}


# ---------------------------------------------------------------- stdlib PDF reader

def stream_bytes(d, raw):
    if raw is None:
        return None
    if b'/FlateDecode' in d:
        try:
            return zlib.decompress(raw)
        except zlib.error:
            try:
                return zlib.decompressobj().decompress(raw)
            except zlib.error:
                return None
    if b'/Filter' in d:
        return None
    return raw


def parse_objects(data):
    objs, pos = {}, 0
    while True:
        m = OBJ_RE.search(data, pos)
        if not m:
            break
        num, start = int(m.group(1)), m.end()
        e = data.find(b'endobj', start)
        if e == -1:
            break
        s = data.find(b'stream', start)
        if s != -1 and s < e:
            d = data[start:s]
            p = s + 6
            if data[p:p + 2] == b'\r\n':
                p += 2
            elif data[p:p + 1] in (b'\n', b'\r'):
                p += 1
            lm = re.search(rb'/Length\s+(\d+)\s*(\d+\s+R)?', d)
            if lm and lm.group(2) is None:
                n = int(lm.group(1))
                raw, after = data[p:p + n], p + n
            else:
                q = data.find(b'endstream', p)
                raw, after = data[p:q], q
                if raw.endswith(b'\r\n'):
                    raw = raw[:-2]
                elif raw.endswith((b'\n', b'\r')):
                    raw = raw[:-1]
            objs[num] = (d, raw)
            e = data.find(b'endobj', after)
            if e == -1:
                break
        else:
            objs[num] = (data[start:e], None)
        pos = e + 6
    for num, (d, raw) in list(objs.items()):
        if re.search(rb'/Type\s*/ObjStm', d):
            body = stream_bytes(d, raw) or b''
            n = int(re.search(rb'/N\s+(\d+)', d).group(1))
            first = int(re.search(rb'/First\s+(\d+)', d).group(1))
            nums = [int(x) for x in body[:first].split()]
            pairs = [(nums[2 * i], nums[2 * i + 1]) for i in range(n)]
            for i, (on, off) in enumerate(pairs):
                end = pairs[i + 1][1] if i + 1 < n else len(body) - first
                objs.setdefault(on, (body[first + off:first + end], None))
    return objs


def key_value(objs, text, key):
    if not text:
        return None
    m = re.search(rb'/' + key + rb'(?![A-Za-z0-9_.#-])\s*', text)
    if not m:
        return None
    rest = text[m.end():]
    r = re.match(rb'(\d+)\s+\d+\s+R', rest)
    if r:
        return objs.get(int(r.group(1)), (None, None))[0]
    if rest.startswith(b'<<'):
        depth, j = 0, 0
        while j < len(rest):
            if rest.startswith(b'<<', j):
                depth += 1
                j += 2
            elif rest.startswith(b'>>', j):
                depth -= 1
                j += 2
                if depth == 0:
                    return rest[2:j - 2]
            else:
                j += 1
        return rest[2:]
    return None


def name_map(text):
    if not text:
        return {}
    return {m.group(1): int(m.group(2))
            for m in re.finditer(rb'/([^\s/<>\[\]()%]+)\s+(\d+)\s+\d+\s+R', text)}


def u16(h):
    if isinstance(h, bytes):
        h = h.decode()
    if len(h) % 4:
        h = h.zfill(len(h) + 4 - len(h) % 4)
    try:
        return bytes.fromhex(h).decode('utf-16-be', errors='replace')
    except ValueError:
        return '\ufffd'


def parse_cmap(b):
    table, width = {}, 2
    cs = re.search(rb'begincodespacerange\s*<([0-9A-Fa-f]+)>', b)
    if cs:
        width = max(1, len(cs.group(1)) // 2)
    for blk in re.findall(rb'beginbfchar(.*?)endbfchar', b, re.S):
        for src, dst in re.findall(rb'<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]*)>', blk):
            table[int(src, 16)] = u16(dst)
    for blk in re.findall(rb'beginbfrange(.*?)endbfrange', b, re.S):
        for lo, hi, dst in re.findall(rb'<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(<[0-9A-Fa-f]*>|\[[^\]]*\])', blk):
            lo, hi = int(lo, 16), int(hi, 16)
            if dst.startswith(b'['):
                for k, d in enumerate(re.findall(rb'<([0-9A-Fa-f]*)>', dst)):
                    table[lo + k] = u16(d)
            else:
                h = dst[1:-1].decode()
                base = int(h, 16) if h else 0
                for k in range(min(hi - lo, 65535) + 1):
                    table[lo + k] = u16(format(base + k, '0%dX' % max(4, len(h))))
    return table, width


def font_decoder(objs, fnum, cache, use_cmap):
    key = (fnum, use_cmap)
    if key in cache:
        return cache[key]
    body = objs.get(fnum, (b'', None))[0] or b''
    width = 2 if re.search(rb'/Subtype\s*/Type0', body) else 1
    m = re.search(rb'/ToUnicode\s+(\d+)\s+\d+\s+R', body)
    if use_cmap and m:
        table, width = parse_cmap(stream_bytes(*objs.get(int(m.group(1)), (b'', None))) or b'')
    else:
        table = {} if use_cmap else None
    cache[key] = (table, width)
    return cache[key]


def decode(bs, dec):
    table, width = dec
    out = []
    for i in range(0, len(bs) - width + 1, width):
        code = int.from_bytes(bs[i:i + width], 'big')
        if table is None:
            out.append(chr(code) if 32 <= code < 0xD800 else '?')
        elif code in table:
            out.append(table[code])
        else:
            out.append(chr(code) if width == 1 and 32 <= code < 127 else '\ufffd')
    return ''.join(out)


def tokens(c):
    i, n = 0, len(c)
    while i < n:
        b = c[i]
        if b in WS:
            i += 1
        elif b == 0x25:
            while i < n and c[i] not in (10, 13):
                i += 1
        elif b == 0x28:
            depth, j, out = 1, i + 1, bytearray()
            while j < n:
                x = c[j]
                if x == 0x5C:
                    j += 1
                    if j >= n:
                        break
                    y = c[j]
                    if y in ESC:
                        out.append(ESC[y])
                        j += 1
                    elif 0x30 <= y <= 0x37:
                        k, v = j, 0
                        while k < n and k < j + 3 and 0x30 <= c[k] <= 0x37:
                            v = v * 8 + c[k] - 0x30
                            k += 1
                        out.append(v & 0xFF)
                        j = k
                    elif y in (10, 13):
                        j += 1
                        if y == 13 and j < n and c[j] == 10:
                            j += 1
                    else:
                        out.append(y)
                        j += 1
                    continue
                if x == 0x28:
                    depth += 1
                elif x == 0x29:
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                out.append(x)
                j += 1
            yield 'str', bytes(out)
            i = j
        elif b == 0x3C:
            if c[i + 1:i + 2] == b'<':
                yield 'op', b'<<'
                i += 2
                continue
            j = c.find(b'>', i)
            j = n if j == -1 else j
            h = re.sub(rb'\s', b'', c[i + 1:j])
            if len(h) % 2:
                h += b'0'
            try:
                yield 'str', bytes.fromhex(h.decode())
            except ValueError:
                yield 'str', b''
            i = j + 1
        elif b == 0x3E:
            if c[i + 1:i + 2] == b'>':
                yield 'op', b'>>'
                i += 2
            else:
                i += 1
        elif b in (0x5B, 0x5D):
            yield 'op', bytes([b])
            i += 1
        elif b in (0x7B, 0x7D):
            i += 1
        else:
            j = i + 1
            while j < n and c[j] not in WS and c[j] not in DELIMS:
                j += 1
            word = c[i:j]
            if b == 0x2F:
                yield 'name', word[1:]
            elif re.fullmatch(rb'[+-]?(\d+\.?\d*|\.\d+)', word):
                yield 'num', float(word)
            else:
                yield 'op', word
            i = j


def run_content(objs, content, resources, cache, out, use_cmap, depth=0):
    if depth > 8:
        return
    fonts = name_map(key_value(objs, resources, b'Font'))
    xobjs = name_map(key_value(objs, resources, b'XObject'))
    stack, arr, dec = [], None, None
    for kind, val in tokens(content):
        if kind == 'op' and val == b'[':
            arr = []
            continue
        if kind == 'op' and val == b']':
            stack.append(('arr', arr or []))
            arr = None
            continue
        if arr is not None:
            arr.append((kind, val))
            continue
        if kind != 'op':
            stack.append((kind, val))
            continue
        names = [v for k, v in stack if k == 'name']
        if val == b'Tf':
            dec = font_decoder(objs, fonts[names[-1]], cache, use_cmap) if names and names[-1] in fonts else None
        elif val in (b'Tj', b"'", b'"'):
            strs = [v for k, v in stack if k == 'str']
            if strs and dec:
                out.append(decode(strs[-1], dec))
            if val != b'Tj':
                out.append('\n')
        elif val == b'TJ':
            arrs = [v for k, v in stack if k == 'arr']
            if arrs and dec:
                for k, v in arrs[-1]:
                    if k == 'str':
                        out.append(decode(v, dec))
                    elif k == 'num' and v < -250:
                        out.append(' ')
        elif val in (b'Td', b'TD', b'T*', b'Tm', b'BT', b'ET'):
            out.append('\n')
        elif val == b'Do' and names and names[-1] in xobjs:
            d, raw = objs.get(xobjs[names[-1]], (b'', None))
            if d and re.search(rb'/Subtype\s*/Form', d):
                sub = key_value(objs, d, b'Resources')
                run_content(objs, stream_bytes(d, raw) or b'', sub if sub is not None else resources,
                            cache, out, use_cmap, depth + 1)
        stack = []


def extract_text(data, use_cmap=True):
    objs = parse_objects(data)
    cache, pages = {}, []
    for num in sorted(objs):
        d = objs[num][0]
        if not d or not re.search(rb'/Type\s*/Page(?![A-Za-z])', d):
            continue
        res, cur, hops = key_value(objs, d, b'Resources'), d, 0
        while res is None and hops < 16:
            pm = re.search(rb'/Parent\s+(\d+)\s+\d+\s+R', cur or b'')
            if not pm:
                break
            cur = objs.get(int(pm.group(1)), (b'', None))[0]
            res = key_value(objs, cur, b'Resources')
            hops += 1
        cm = re.search(rb'/Contents\s*(\[[^\]]*\]|\d+\s+\d+\s+R)', d)
        refs = [int(x) for x in re.findall(rb'(\d+)\s+\d+\s+R', cm.group(1))] if cm else []
        content = b'\n'.join(stream_bytes(*objs.get(r, (b'', None))) or b'' for r in refs)
        out = []
        run_content(objs, content, res, cache, out, use_cmap)
        pages.append(''.join(out))
    return pages


# ---------------------------------------------------------------- checks

def find_values(text, expected):
    flat = re.sub(r'\s+', ' ', text)
    nows = re.sub(r'\s+', '', text)
    found, loose, missing = [], [], []
    for key, v in sorted(expected.items()):
        if re.fullmatch(r'[\d,]+', v):
            if re.search(r'(?<!\d)(?<!\d,)' + re.escape(v) + r'(?!,?\d)', flat):
                found.append(key)
            elif v in nows:
                loose.append(key)
            else:
                missing.append(key)
        else:
            (found if v in nows else missing).append(key)
    return found, loose, missing


def check_pdf(data, expected, use_cmap=True):
    pages = extract_text(data, use_cmap)
    text = '\n'.join(pages)
    found, loose, missing = find_values(text, expected)
    nows = re.sub(r'\s+', '', text)
    phrases_missing = [p for p in PHRASES if re.sub(r'\s+', '', p) not in nows]
    return {'pages': len(pages), 'chars': len(text), 'found': len(found), 'loose': loose,
            'missing': missing, 'phrases_missing': phrases_missing}, text


def compile_typ(td, name, fragment):
    src = Path(td) / (name + '.typ')
    pdf = Path(td) / (name + '.pdf')
    src.write_text(PREAMBLE + fragment, encoding='utf-8')
    p = subprocess.run(['typst', 'compile', '--root', td, str(src), str(pdf)],
                       capture_output=True, text=True, timeout=180)
    data = pdf.read_bytes() if p.returncode == 0 and pdf.exists() else b''
    return data, p.returncode, p.stderr[-1500:]


def load_template():
    spec = importlib.util.spec_from_file_location('sit_bip_v04_rule_text_src', ROOT / RULE_TEXT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.TEMPLATE


def plus_one(v):
    return format(int(v.replace(',', '')) + 1, ',')


def main():
    args = sys.argv[1:]
    if args[:1] == ['--extract'] and len(args) == 2:
        pages = extract_text(Path(args[1]).read_bytes())
        print(json.dumps({'schema': 'sitoshi/stdlib-pdf-text/1', 'pages': len(pages), 'text': pages}, indent=1))
        return
    t0 = time.time()
    problems = []
    if not shutil.which('typst'):
        print('FAIL v0.4 rule text render: typst not on PATH')
        sys.exit(1)
    tv = subprocess.run(['typst', '--version'], capture_output=True, text=True).stdout.strip()
    r = subprocess.run([sys.executable, RULE_TEXT], cwd=ROOT, capture_output=True, text=True, timeout=900)
    lines = r.stdout.splitlines()
    idx = [i for i, l in enumerate(lines) if l.startswith(RULE_PASS)]
    if r.returncode != 0 or not idx:
        print(r.stdout[-2000:])
        print(r.stderr[-2000:])
        print('FAIL v0.4 rule text render: Turn 541 rule text did not pass (rc=%d)' % r.returncode)
        sys.exit(1)
    receipt = json.loads('\n'.join(lines[:idx[-1]]))
    frag, vals = receipt['fragment'], receipt['values']
    frag_sha = hashlib.sha256(frag.encode()).hexdigest()
    if frag_sha != receipt.get('fragment_sha256'):
        problems.append('fragment hash differs from Turn 541 receipt')
    template = load_template()
    fields = sorted({f for _, f, _, _ in string.Formatter().parse(template) if f})
    fmt = {k: (v if isinstance(v, str) else format(v, ',')) for k, v in vals.items()}
    unbacked = [f for f in fields if f not in fmt]
    if unbacked:
        problems.append('placeholders without values: ' + ', '.join(unbacked))
    elif template.format(**fmt) != frag:
        problems.append('fragment is not TEMPLATE filled with the receipt values')
    expected = {f: fmt[f] for f in fields if f in fmt}

    report, mut = {}, {}
    with tempfile.TemporaryDirectory() as td:
        data, rc, err = compile_typ(td, 'rule_text', frag)
        if rc != 0 or not data:
            problems.append('typst compile failed rc=%d: %s' % (rc, err))
        else:
            report, text = check_pdf(data, expected)
            report['pdf_bytes'] = len(data)
            report['pdf_sha256'] = hashlib.sha256(data).hexdigest()
            report['excerpt'] = re.sub(r'\s+', ' ', text)[:600]
            if report['missing']:
                problems.append('values missing from rendered PDF: ' + ', '.join(report['missing']))
            if report['phrases_missing']:
                problems.append('phrases missing: ' + '; '.join(report['phrases_missing']))
            hx = expected.get('outcomes_hash', '')
            textual = {
                'refused_bump_plus_one': ('bump_refused', expected['bump_refused'], plus_one(expected['bump_refused'])),
                'burn_plus_one': ('burn', expected['burn'], plus_one(expected['burn'])),
                'outcomes_hash_flip': ('outcomes_hash', hx, hx[:-1] + ('0' if hx[-1:] != '0' else '1')),
            }
            for name, (key, old, new) in textual.items():
                mf = frag.replace(old, new)
                if mf == frag or old in mf:
                    mut[name] = {'killed': False, 'why': 'mutation not applied'}
                    continue
                mdata, mrc, merr = compile_typ(td, 'mut_' + name, mf)
                if mrc != 0 or not mdata:
                    mut[name] = {'killed': False, 'why': 'compile failed: ' + merr[-300:]}
                    continue
                mrep, _ = check_pdf(mdata, expected)
                mut[name] = {'target': key, 'killed': key in mrep['missing'], 'missing': mrep['missing']}
            nrep, _ = check_pdf(data, expected, use_cmap=False)
            mut['reader_ignores_tounicode'] = {
                'killed': 'burn' in nrep['missing'] and 'outcomes_hash' in nrep['missing'],
                'missing_count': len(nrep['missing'])}
            ptt = shutil.which('pdftotext')
            if ptt:
                pt = subprocess.run([ptt, str(Path(td) / 'rule_text.pdf'), '-'],
                                    capture_output=True, text=True, timeout=120)
                _, _, pmiss = find_values(pt.stdout, expected)
                report['pdftotext'] = {'available': True, 'rc': pt.returncode, 'missing': pmiss}
                if pt.returncode != 0 or pmiss:
                    problems.append('pdftotext cross-check missing: ' + ', '.join(pmiss))
            else:
                report['pdftotext'] = {'available': False}
    killed = sum(1 for v in mut.values() if v.get('killed'))
    if report and killed != len(mut):
        problems.append('mutant survived: ' + ', '.join(k for k, v in mut.items() if not v.get('killed')))

    out = {
        'schema': 'sitoshi/sit-bip-v04-rule-text-render/1',
        'rule_change': 'none',
        'source': RULE_TEXT,
        'typst_version': tv,
        'fragment_sha256': frag_sha,
        'placeholders': len(fields),
        'phrases': PHRASES,
        'render': report,
        'mutants': mut,
        'problems': problems,
        'handoff': ('Release Editor: the Turn 541 fragment compiles and every gate value survives into the PDF text. '
                    'For the v0.4 reader checkpoint, use `python3 specs/drafts/sit_bip_v04_rule_text_render.py --extract PDF` '
                    'instead of pypdf/fitz; it needs only the standard library.'),
        'reopen_clause': 'Reopen only if Turn 541 fails unmodified, the fragment no longer compiles, or a gate value is missing from the rendered text.',
        'verify_cmd': 'python3 specs/drafts/sit_bip_v04_rule_text_render.py',
        'wall_seconds': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    if problems:
        print('FAIL v0.4 rule text render: ' + '; '.join(problems))
        sys.exit(1)
    print('PASS v0.4 rule text render: %d/%d gate-backed values and %d/%d phrases found in a %d-page typst PDF '
          'by a stdlib reader (no pypdf); fragment %s; mutants killed %d/%d; pdftotext %s'
          % (report['found'] + len(report['loose']), len(fields), len(PHRASES) - len(report['phrases_missing']),
             len(PHRASES), report['pages'], frag_sha[:16], killed, len(mut),
             'agrees' if report['pdftotext'].get('available') else 'absent'))


if __name__ == '__main__':
    main()
