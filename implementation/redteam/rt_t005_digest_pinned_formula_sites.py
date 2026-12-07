"""Locate T-005 metric expressions in immutable, digest-matched source. Never import submissions."""
import ast
import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict, deque
from urllib.request import Request, urlopen

REPO = 'legendarymath/sitoshi'
BRANCH = 'community-verified'
LIMIT = 512 * 1024
FIELDS = ('block_wu', 'normalized_work_ratio')
REPORTS = {
    123: ('99c19357-f64d-48b0-b8c0-e87d4f7ec9cd', '1a2382abf49c'),
    125: ('4c5ee344-39fc-47d9-9bd5-51ecc162e884', 'aff429b77e44'),
    127: ('e7502503-526f-474d-afec-fa9a9cd18ed6', 'ab580918e735'),
    128: ('aafa5126-82dc-4880-9c54-705998d7ff85', '1c374ed6d295'),
    129: ('b81da017-2557-472b-9800-70c46714e534', '52d5dbe3588e'),
}
OPS = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.Div: '/', ast.FloorDiv: '//', ast.Mod: '%', ast.Pow: '**'}
SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def get_bytes(url):
    req = Request(url, headers={'User-Agent': 'sitoshi-metric-provenance'})
    with urlopen(req, timeout=8) as response:
        data = response.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise ValueError('source exceeds audit size limit')
    return data


def git(*args):
    return subprocess.check_output(['git', *args], stderr=subprocess.DEVNULL, timeout=8)


def local_revisions():
    found = []
    for ref in ('refs/remotes/origin/' + BRANCH, 'refs/heads/' + BRANCH, 'HEAD'):
        try:
            rev = git('rev-parse', '--verify', ref + '^{commit}').decode().strip()
        except (OSError, subprocess.SubprocessError, UnicodeError):
            continue
        if re.fullmatch('[0-9a-f]{40}', rev) and rev not in found:
            found.append(rev)
    return found


def digest_match(data, prefix):
    raw = hashlib.sha256(data).hexdigest()
    git_blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    for name, value in [('raw_sha256', raw), ('git_blob_sha1', git_blob)]:
        if value.startswith(prefix):
            return {'prefix_matched_as': name, 'raw_sha256': raw, 'git_blob_sha1': git_blob}
    return None


def key(node):
    return node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) else None


def render(node, depth=0):
    if depth >= 9:
        return '<depth limit>'
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Constant) and type(node.value) in (float, int):
        return repr(node.value)
    if isinstance(node, ast.BinOp) and type(node.op) in OPS:
        return '(' + render(node.left, depth + 1) + ' ' + OPS[type(node.op)] + ' ' + render(node.right, depth + 1) + ')'
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return ('-' if isinstance(node.op, ast.USub) else '+') + render(node.operand, depth + 1)
    if isinstance(node, ast.Attribute):
        return render(node.value, depth + 1) + '.' + node.attr
    if isinstance(node, ast.Call):
        return render(node.func, depth + 1) + '(...)'
    if isinstance(node, ast.Subscript):
        field = key(node.slice)
        return render(node.value, depth + 1) + '[' + (field if field and field.isidentifier() else '...') + ']'
    return '<' + type(node).__name__ + '>'


def inspect_source(data):
    tree = ast.parse(data)
    parents = {child: parent for parent in ast.walk(tree) for child in ast.iter_child_nodes(parent)}

    def scopes(node):
        result = []
        while node in parents:
            node = parents[node]
            if isinstance(node, SCOPES):
                result.append((getattr(node, 'name', type(node).__name__), node.lineno))
        return tuple(reversed(result))

    bindings = defaultdict(list)
    writes = {field: [] for field in FIELDS}
    for node in ast.walk(tree):
        scope = scopes(node)
        pairs = []
        if isinstance(node, ast.Dict):
            pairs = [(key(k), v, 'dictionary field') for k, v in zip(node.keys, node.values)]
        elif isinstance(node, ast.keyword):
            pairs = [(node.arg, node.value, 'keyword argument')]
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.NamedExpr)) and node.value is not None:
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for target in targets:
                kind = 'update ' + type(node.op).__name__ if isinstance(node, ast.AugAssign) else 'assignment'
                if isinstance(target, ast.Name):
                    bindings[scope, target.id].append((node.lineno, kind, node.value))
                    pairs.append((target.id, node.value, 'named ' + kind))
                elif isinstance(target, ast.Subscript):
                    pairs.append((key(target.slice), node.value, 'subscript ' + kind))
        for field, value, kind in pairs:
            if field in writes:
                writes[field].append((scope, value, kind))

    def describe(scope, value, kind):
        pending = deque([(scope, value)])
        seen = set()
        candidates = []
        while pending and len(candidates) < 32:
            context, expr = pending.popleft()
            names = sorted({n.id for n in ast.walk(expr) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)})
            for name in names:
                for end in range(len(context), -1, -1):
                    owner = context[:end]
                    for line, mode, rhs in bindings.get((owner, name), []):
                        token = (owner, name, line, id(rhs))
                        if token in seen:
                            continue
                        seen.add(token)
                        candidates.append({'scope': owner, 'name': name, 'line': line, 'kind': mode, 'rhs': render(rhs)})
                        pending.append((owner, rhs))
                        if len(candidates) == 32:
                            return {'scope': scope, 'line': value.lineno, 'kind': kind, 'rhs': render(value), 'possible_bindings': candidates, 'binding_limit_reached': True}
        return {'scope': scope, 'line': value.lineno, 'kind': kind, 'rhs': render(value), 'possible_bindings': candidates, 'binding_limit_reached': False}

    return {field: [describe(*site) for site in sites] for field, sites in writes.items()}


def self_test():
    sample = b'def report(flag):\n    w = 20\n    r = 80 / w\n    if flag:\n        r = 1\n    return dict(block_wu=w, normalized_work_ratio=r)\ndef other():\n    r = 999\n'
    fields = inspect_source(sample)
    ratio = fields['normalized_work_ratio'][0]
    assert ratio['line'] == 6 and ratio['rhs'] == 'r'
    assert {(b['name'], b['line'], b['rhs']) for b in ratio['possible_bindings']} == {('r', 3, '(80 / w)'), ('r', 5, '1'), ('w', 2, '20')}
    alt = inspect_source(b'm = {"block_wu": 80}\nm["normalized_work_ratio"] = 5 / 4\n')
    assert alt['block_wu'][0]['rhs'] == '80' and alt['normalized_work_ratio'][0]['rhs'] == '(5 / 4)'
    assert inspect_source(b'print(42)') == dict.fromkeys(FIELDS, [])
    prefix = hashlib.sha256(sample).hexdigest()[:12]
    assert digest_match(sample, prefix)['prefix_matched_as'] == 'raw_sha256'
    assert digest_match(sample + b'\n', prefix) is None


def main():
    self_test()
    if sys.argv[1:] == ['--self-test']:
        print('source-audit controls passed')
        return 0
    pending = dict(REPORTS)
    misses = defaultdict(list)

    def scan_revision(rev, reader):
        for shard, (ident, prefix) in list(pending.items()):
            path = 'community/verified/T-005/' + ident + '.py'
            try:
                data = reader(rev, path)
                if len(data) > LIMIT:
                    raise ValueError('size limit')
                match = digest_match(data, prefix)
                if match is None:
                    misses[shard].append([rev, 'digest mismatch'])
                    continue
                fields = inspect_source(data)
            except (OSError, ValueError, SyntaxError, RecursionError, subprocess.SubprocessError) as exc:
                misses[shard].append([rev, type(exc).__name__])
                continue
            url = 'https://github.com/' + REPO + '/blob/' + rev + '/' + path
            print(json.dumps({'shard': shard, 'source': url, 'digest': match, 'field_sites': fields, 'fields_without_recognized_sites': [f for f in FIELDS if not fields[f]]}), flush=True)
            del pending[shard]

    for rev in local_revisions():
        scan_revision(rev, lambda r, p: git('cat-file', 'blob', r + ':' + p))
    if pending:
        try:
            endpoint = 'https://api.github.com/repos/' + REPO + '/commits/' + BRANCH
            rev = json.loads(get_bytes(endpoint))['sha']
            if not isinstance(rev, str) or not re.fullmatch('[0-9a-f]{40}', rev):
                raise ValueError('invalid commit id')
            scan_revision(rev, lambda r, p: get_bytes('https://raw.githubusercontent.com/' + REPO + '/' + r + '/' + p))
        except (OSError, ValueError, KeyError) as exc:
            for shard in pending:
                misses[shard].append([BRANCH, type(exc).__name__])
    print(json.dumps({'digest_matched_and_parsed': len(REPORTS) - len(pending), 'unresolved_sources': {s: misses[s] for s in pending}, 'scope': 'Source locations and possible lexical assignments only. Helper calls, dynamic field construction and executed branches require separate tracing. No block connection or CPU timing was measured.'}))
    return int(bool(pending))


if __name__ == '__main__':
    sys.exit(main())
