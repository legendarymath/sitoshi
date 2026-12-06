"""Record static accounting evidence for the two reported T-005 shard 460 fields."""

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[2]
BLOB = 'community/verified/T-005/283e6760-47ca-4950-ba52-195b79733791.py'
PREFIX = 'd0dd34ba1851'
URL = 'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/' + BLOB
DATA = ROOT / 'benchmarks' / 'shard460_reported_metric_provenance.json'
FIELDS = ('block_wu', 'normalized_work_ratio')
LIMIT = 1024 * 1024


def identify(raw):
    if not 0 < len(raw) <= LIMIT:
        raise ValueError('Source outside receipt size limit')
    digest = hashlib.sha256(raw).hexdigest()
    if not digest.startswith(PREFIX):
        raise ValueError(f'Shard source digest mismatch: expected prefix {PREFIX}, got {digest}')
    return digest


def source():
    path = ROOT / BLOB
    if path.is_file():
        with path.open('rb') as fp:
            raw = fp.read(LIMIT + 1)
        if hashlib.sha256(raw).hexdigest().startswith(PREFIX):
            return raw, 'checkout'
    for ref in ('refs/remotes/origin/community-verified', 'refs/heads/community-verified'):
        try:
            result = subprocess.run(['git', '-C', str(ROOT), 'show', ref + ':' + BLOB], capture_output=True, timeout=15, check=False)
        except (FileNotFoundError, subprocess.TimeoutExpired):
            continue
        if result.returncode == 0 and hashlib.sha256(result.stdout).hexdigest().startswith(PREFIX):
            return result.stdout, ref
    with urlopen(URL, timeout=25) as response:
        return response.read(LIMIT + 1), URL


def symbol(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return symbol(node.value) + '.' + node.attr
    return '<' + type(node).__name__ + '>'


def field_key(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, str) and node.value in FIELDS:
        return node.value
    return None


def operand(node, depth=0):
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return {'number': str(node.value)}
    if isinstance(node, (ast.Name, ast.Attribute)):
        return {'symbol': symbol(node)}
    if isinstance(node, ast.Call):
        return {'call': symbol(node.func), 'line': node.lineno}
    if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, str):
        return {'mapping': symbol(node.value), 'key': node.slice.value[:80]}
    if isinstance(node, ast.BinOp) and depth < 3:
        return {'op': type(node.op).__name__, 'left': operand(node.left, depth + 1), 'right': operand(node.right, depth + 1)}
    return {'kind': type(node).__name__, 'line': node.lineno}


def index_tree(tree):
    definitions = {}
    sites = {key: [] for key in FIELDS}
    parents = {}

    def site(key, scope, line, kind, value):
        if key in sites and value is not None:
            sites[key].append((scope, line, kind, value))

    def visit(node, scope):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            child = f'{scope}/{getattr(node, "name", "lambda")}@{node.lineno}'
            parents[child] = scope
            scope = child
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                site(field_key(key), scope, value.lineno, 'mapping entry', value)
        elif isinstance(node, ast.keyword):
            site(node.arg, scope, node.value.lineno, 'keyword argument', node.value)
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.NamedExpr)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            value = node.value
            if value is not None:
                for target in targets:
                    if isinstance(target, ast.Name):
                        definitions.setdefault((scope, target.id), []).append((target.lineno, type(node).__name__, value))
                        site(target.id, scope, target.lineno, 'named assignment', value)
                    elif isinstance(target, ast.Subscript):
                        site(field_key(target.slice), scope, target.lineno, 'mapping assignment', value)
                    elif isinstance(target, ast.Attribute):
                        site(target.attr, scope, target.lineno, 'attribute assignment', value)
        for child in ast.iter_child_nodes(node):
            visit(child, scope)

    visit(tree, 'module')
    return definitions, sites, parents


def trace(start, definitions, parents):
    scope, line, kind, value = start
    queue = [(scope, value)]
    seen = set()
    assignments = []
    divisions = []
    calls = set()
    unresolved = set()
    while queue:
        owner, expr = queue.pop()
        token = (owner, id(expr))
        if token in seen:
            continue
        seen.add(token)
        for node in ast.walk(expr):
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.FloorDiv)):
                divisions.append({'line': node.lineno, 'operator': type(node.op).__name__, 'numerator': operand(node.left), 'denominator': operand(node.right)})
            if isinstance(node, ast.Call):
                calls.add((node.lineno, symbol(node.func)))
            if not isinstance(node, ast.Name) or not isinstance(node.ctx, ast.Load):
                continue
            # Record all candidate assignments. This does not select a runtime branch.
            search = owner
            while search is not None and (search, node.id) not in definitions:
                search = parents.get(search)
            if search is None:
                unresolved.add((node.lineno, node.id))
                continue
            for at, form, rhs in definitions[search, node.id]:
                assignments.append({'scope': search, 'name': node.id, 'line': at, 'form': form, 'rhs': operand(rhs)})
                queue.append((search, rhs))

    def unique(rows):
        keyed = {json.dumps(row, sort_keys=True): row for row in rows}
        return sorted(keyed.values(), key=lambda row: (row['line'], json.dumps(row, sort_keys=True)))

    return {'scope': scope, 'line': line, 'site': kind, 'value': operand(value), 'candidate_assignments': unique(assignments), 'divisions': unique(divisions), 'calls': sorted(calls), 'unresolved_names': sorted(unresolved)}


def analyze(raw):
    definitions, sites, parents = index_tree(ast.parse(raw, filename=BLOB))
    return {key: [trace(site, definitions, parents) for site in values] for key, values in sites.items()}


def self_test():
    fixture = b'''def unrelated():
    den = 991
    return den

def sample(elapsed, count, alternate):
    den = count
    if alternate:
        den = count + 1
    ratio = elapsed / den
    row = dict(normalized_work_ratio=ratio)
    row['block_wu'] = 42
    return row
'''
    result = analyze(fixture)
    weight, = result['block_wu']
    ratio, = result['normalized_work_ratio']
    assert weight['value'] == {'number': '42'} and weight['site'] == 'mapping assignment'
    div, = ratio['divisions']
    assert div['numerator'] == {'symbol': 'elapsed'} and div['denominator'] == {'symbol': 'den'}
    assert [r['line'] for r in ratio['candidate_assignments'] if r['name'] == 'den'] == [6, 8]
    assert 'elapsed' in {name for _, name in ratio['unresolved_names']}
    assert analyze(b"print('block_wu', 'normalized_work_ratio')") == {key: [] for key in FIELDS}
    try:
        identify(fixture)
    except ValueError:
        pass
    else:
        raise AssertionError('Unrelated source accepted')


def record():
    raw, origin = source()
    digest = identify(raw)
    fields = analyze(raw)
    receipt = {
        'schema_version': 1, 'shard': 460, 'task': 'T-005', 'source_path': BLOB,
        'source_read_from': origin, 'published_sha256_prefix': PREFIX, 'observed_sha256': digest,
        'reported_by_community': {'block_wu': 810000, 'normalized_work_ratio_decimal': '103440087.68724881', 'peer_confirmations': 0},
        'field_sites': fields, 'missing_field_sites': [key for key in FIELDS if not fields[key]],
        'scope': 'Static source evidence. Assignments are candidates across branches. Calls, parameter binding, mutation, dynamic keys and runtime path selection require separate attribution. Field names alone establish no units.',
        'release_disposition': 'PENDING_ACCOUNTING_REVIEW',
    }
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, encoding='utf-8', delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_text(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + '\n', encoding='utf-8')
        replay = json.loads(tmp.read_text(encoding='utf-8'))
        if replay['field_sites'] != json.loads(json.dumps(analyze(raw))) or replay['observed_sha256'] != identify(raw):
            raise ValueError('Source-to-dataset replay failed')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    summary = {key: [{'line': row['line'], 'site': row['site'], 'value': row['value'], 'division_lines': [d['line'] for d in row['divisions']]} for row in rows] for key, rows in fields.items()}
    print(json.dumps({'status': 'RECORDED', 'source_sha256': digest, 'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'field_sites': summary, 'release_disposition': receipt['release_disposition']}, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    self_test()
    if args.record:
        record()
    else:
        print(json.dumps({'self_test': 'PASS'}))
