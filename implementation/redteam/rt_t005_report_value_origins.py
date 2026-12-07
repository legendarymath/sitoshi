"""Trace the displayed T-005 values in pinned source without importing the reports."""
import ast
import hashlib
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen


# Four full digests are available in the Turn 2628 output. The digest for
# shard 65 is the twelve-character prefix published in the current intake.
REPORTS = {
    58: ('f3c878e9-d32c-4d57-bfa4-1e8cf124f461', 'dd5d80cff21f89d8b1574d13ce4491cb7cc74b1a0b018011f1b0443bc3367779'),
    61: ('92f1d21b-d7ef-4039-9f97-a92675a32df5', 'cb6751d15880e093b6535087dce4d364fdbcdcd9aaa7fe606096a789f75e3baa'),
    62: ('2941cb66-1953-4c89-86fa-fd5d9b5866a9', '58b2aeb292c4aebd0b801797d106b4669d772e144ad5f47b712b3445a67e8a0d'),
    65: ('ed113bc0-3245-4b5c-8956-cdcd110b7c22', '4f6f07122c7b'),
    68: ('150c4fac-ccb9-42dc-8ef1-0b8c8519c25b', 'c35cdf83bb61069fa906f345db0415ff19a9241f66d42067caeb22b80d3b2e80'),
}
FIELDS = ('block_wu', 'normalized_work_ratio')
ROOT = Path(__file__).resolve().parents[2]


def get_source(shard):
    name, pin = REPORTS[shard]
    path = f'community/verified/T-005/{name}.py'
    attempts = []

    def checked(data, location):
        digest = hashlib.sha256(data).hexdigest()
        if digest.startswith(pin):
            return data, digest, location
        attempts.append(f'{location} digest mismatch {digest}')
        return None

    local = ROOT / path
    if local.is_file():
        result = checked(local.read_bytes(), 'checkout')
        if result:
            return result
    for ref in ('refs/remotes/origin/community-verified', 'refs/heads/community-verified'):
        try:
            proc = subprocess.run(['git', 'cat-file', 'blob', f'{ref}:{path}'], cwd=ROOT, capture_output=True, timeout=5)
        except (OSError, subprocess.TimeoutExpired) as error:
            attempts.append(type(error).__name__)
            continue
        if proc.returncode == 0:
            result = checked(proc.stdout, ref)
            if result:
                return result
    url = f'https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/{path}'
    try:
        with urlopen(url, timeout=10) as response:
            data = response.read(1048577)
        if len(data) <= 1048576:
            result = checked(data, 'public branch')
            if result:
                return result
        else:
            attempts.append('source exceeded read limit')
    except OSError as error:
        attempts.append(str(error))
    raise ValueError(f'{path}: no pinned source recovered; {attempts}')


class SourceTrace:
    def __init__(self, source):
        self.tree = ast.parse(source)
        self.parent = {child: node for node in ast.walk(self.tree) for child in ast.iter_child_nodes(node)}

    def origin(self, node):
        # Follow simple assignments within the same straight-line suite only.
        trail = []
        while isinstance(node, ast.Name) and len(trail) < 32:
            statement = node
            while statement in self.parent and not isinstance(statement, ast.stmt):
                statement = self.parent[statement]
            owner = self.parent.get(statement)
            if owner is None:
                break
            suite = next((v for _, v in ast.iter_fields(owner) if isinstance(v, list) and statement in v), [])
            if not suite:
                break
            for prior in reversed(suite[:suite.index(statement)]):
                if not isinstance(prior, ast.Assign) or len(prior.targets) != 1 or not isinstance(prior.targets[0], ast.Name):
                    break
                if prior.targets[0].id == node.id:
                    trail.append(prior.lineno)
                    node = prior.value
                    break
            else:
                break
            if not trail or trail[-1] != prior.lineno or node is not prior.value:
                break
        return node, trail

    def number(self, expr):
        value, lines = self.origin(expr)
        cast = None
        if isinstance(value, ast.Call) and isinstance(value.func, ast.Name) and value.func.id in ('float', 'int') and len(value.args) == 1 and not value.keywords:
            cast = value.func.id
            value, inner = self.origin(value.args[0])
            lines.extend(inner)
        result = {'field_line': expr.lineno, 'binding_lines': lines, 'origin_line': value.lineno, 'origin_kind': type(value).__name__, 'cast_spelling': cast}
        if isinstance(value, ast.Name):
            result['unresolved_name'] = value.id
        if isinstance(value, ast.Constant) and type(value.value) in (int, float, str):
            try:
                numeric = {'int': int, 'float': float}[cast](value.value) if cast else value.value
                if type(numeric) is int or (type(numeric) is float and abs(numeric) < float('inf')):
                    result['literal_value'] = numeric
            except (ValueError, OverflowError):
                pass
        return result

    def context(self, node):
        context = []
        while node in self.parent:
            parent = self.parent[node]
            if isinstance(parent, ast.ExceptHandler):
                context.append(['except', parent.lineno])
            elif isinstance(parent, ast.If):
                context.append(['if_body' if node in parent.body else 'if_else', parent.lineno])
            elif isinstance(parent, (ast.FunctionDef, ast.AsyncFunctionDef)):
                context.append([parent.name, parent.lineno])
            node = parent
        return context

    @staticmethod
    def mapping(node):
        if not isinstance(node, ast.Dict):
            return None
        values = {}
        for key, val in zip(node.keys, node.values):
            if not isinstance(key, ast.Constant) or not isinstance(key.value, str) or key.value in values:
                return None
            values[key.value] = val
        return values

    def inspect(self, expected):
        sites, outputs = [], []
        nodes = list(ast.walk(self.tree))
        for node in nodes:
            fields = self.mapping(node)
            if fields is None or not any(k in fields for k in FIELDS):
                continue
            traces = {k: self.number(fields[k]) for k in FIELDS if k in fields}
            pair = all(traces.get(k, {}).get('literal_value') == v for k, v in zip(FIELDS, expected))
            sites.append({'line': node.lineno, 'column': node.col_offset, 'context': self.context(node), 'fields': traces, 'matches_reported_pair_as_literals': pair})
        for node in nodes:
            if isinstance(node, ast.Return) and node.value is not None:
                label, argument = 'return', node.value
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == 'json' and node.func.attr == 'dumps' and node.args:
                parent = self.parent.get(node)
                printed = isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id == 'print' and node in parent.args
                label, argument = ('print_json' if printed else 'json_dumps'), node.args[0]
            else:
                continue
            payload, _ = self.origin(argument)
            fields = self.mapping(payload)
            if fields is not None and 'metrics' in fields and not any(k in fields for k in FIELDS):
                payload, _ = self.origin(fields['metrics'])
                fields = self.mapping(payload)
            linked = fields is not None and any(k in fields for k in FIELDS)
            outputs.append({'kind': label, 'line': node.lineno, 'context': self.context(node), 'linked_dict_site': [payload.lineno, payload.col_offset] if linked else None})
        return {'field_sites': sites, 'output_sites': outputs}


def self_test():
    src = '''def report(timer):
    try:
        ratio = timer()
        return {'block_wu': 8744, 'normalized_work_ratio': ratio}
    except ValueError:
        text = '1.273'
        ratio = float(text)
        payload = {'block_wu': 8744, 'normalized_work_ratio': ratio}
        print(json.dumps({'metrics': payload}))
'''
    result = SourceTrace(src).inspect((8744, 1.273))
    matches = [s for s in result['field_sites'] if s['matches_reported_pair_as_literals']]
    assert len(result['field_sites']) == 2 and len(matches) == 1
    match = matches[0]
    assert ['except', 5] in match['context']
    assert match['fields']['normalized_work_ratio']['binding_lines'] == [7, 6]
    assert any(o['kind'] == 'print_json' and o['linked_dict_site'] == [match['line'], match['column']] for o in result['output_sites'])
    for source in ("r = 1.273\nif flag:\n    r = sample()\nx = {'block_wu':8744, 'normalized_work_ratio':r}", "x = {'block_wu':8744, 'normalized_work_ratio':1.273, **other}"):
        assert not any(s['matches_reported_pair_as_literals'] for s in SourceTrace(source).inspect((8744, 1.273))['field_sites'])


def audit(shard):
    try:
        source, digest, location = get_source(shard)
        expected = (8744, 1.273) if shard == 61 else (4000000, 1.25)
        return {'shard': shard, 'source_sha256': digest, 'pin_hex_digits': len(REPORTS[shard][1]), 'source_location': location, **SourceTrace(source).inspect(expected)}
    except (OSError, ValueError, SyntaxError) as error:
        return {'shard': shard, 'error': str(error)}


if __name__ == '__main__':
    self_test()
    with ThreadPoolExecutor(max_workers=len(REPORTS)) as pool:
        rows = list(pool.map(audit, sorted(REPORTS)))
    complete = all('source_sha256' in row for row in rows)
    print(json.dumps({'status': 'source_review_complete' if complete else 'source_review_incomplete', 'reports': rows, 'scope': 'Syntactic links within straight-line assignments. Casts assume standard Python builtins. Branch selection, object mutation, interprocedural flow, elapsed time and verifier acceptance require separate evidence. An unresolved site carries no timing verdict.'}, allow_nan=False))
    raise SystemExit(0 if complete else 1)
