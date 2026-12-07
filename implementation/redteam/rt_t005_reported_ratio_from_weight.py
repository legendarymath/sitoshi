"""Reconstruct T-005 report expressions as exact functions of the reported weight.

Read community files as source text only. A match describes a report site.
It does not establish how an upstream helper obtained the weight, which branch
ran, or how much CPU Bitcoin Core used. Unknown expressions stay unresolved.
"""
import ast
import hashlib
import json
from fractions import Fraction
from urllib.request import urlopen


REV = '63d4ed1fbc60d57347d8b0d59f848c4c68a714c1'
BASE = f'https://raw.githubusercontent.com/legendarymath/sitoshi/{REV}/community/verified/T-005/'
REPORTS = {
    123: ('99c19357-f64d-48b0-b8c0-e87d4f7ec9cd', '1a2382abf49c', 4000000, '1.25'),
    125: ('4c5ee344-39fc-47d9-9bd5-51ecc162e884', 'aff429b77e44', 4000000, '1.25'),
    127: ('e7502503-526f-474d-afec-fa9a9cd18ed6', 'ab580918e735', 4000000, '1.25'),
    128: ('aafa5126-82dc-4880-9c54-705998d7ff85', '1c374ed6d295', 2560000, '2.44140625'),
    129: ('b81da017-2557-472b-9800-70c46714e534', '52d5dbe3588e', 4000000, '1.25'),
}
LIMIT = Fraction(6, 5)
SCOPES = (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda,
          ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


class Unresolved(ValueError):
    pass


def numeric(node):
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return Fraction(str(node.value))
    raise Unresolved('expected a numeric literal')


class ReportSource:
    def __init__(self, source):
        self.tree = ast.parse(source)
        self.parent = {child: node for node in ast.walk(self.tree)
                       for child in ast.iter_child_nodes(node)}

    def scope(self, node):
        while not isinstance(node, SCOPES):
            node = self.parent[node]
        return node

    def assignment(self, use):
        # Accept one earlier plain assignment in this scope. The comparison is
        # deliberately lexical. A second write, delete or loop target is ambiguous.
        writes = [n for n in ast.walk(self.scope(use)) if isinstance(n, ast.Name)
                  and n.id == use.id and isinstance(n.ctx, (ast.Store, ast.Del))
                  and self.scope(n) is self.scope(use) and n.lineno <= use.lineno]
        if len(writes) != 1:
            raise Unresolved(f'{use.id} has {len(writes)} candidate writes')
        statement = self.parent[writes[0]]
        if not isinstance(statement, ast.Assign) or statement.targets != [writes[0]]:
            raise Unresolved(f'{use.id} lacks one plain assignment')
        if statement.end_lineno >= use.lineno:
            raise Unresolved(f'{use.id} lacks a preceding assignment')
        return statement

    def affine(self, node, weight, trace):
        # Return a,b such that the report expression is a*reported_weight+b.
        if isinstance(node, ast.Constant):
            return Fraction(0), numeric(node)
        if isinstance(node, ast.Name):
            statement = self.assignment(node)
            trace[statement.lineno] = ast.unparse(statement.value)
            if isinstance(weight, ast.Name) and node.id == weight.id:
                if statement is not self.assignment(weight):
                    raise Unresolved('ratio and weight refer to different assignments')
                return Fraction(1), Fraction(0)
            return self.affine(statement.value, weight, trace)
        if not isinstance(node, ast.BinOp):
            raise Unresolved(f'unsupported expression {type(node).__name__}')
        a, b = self.affine(node.left, weight, trace)
        c, d = self.affine(node.right, weight, trace)
        if isinstance(node.op, ast.Add):
            return a + c, b + d
        if isinstance(node.op, ast.Sub):
            return a - c, b - d
        if isinstance(node.op, ast.Mult) and not (a and c):
            return a * d + b * c, b * d
        if isinstance(node.op, ast.Div) and c == 0 and d != 0:
            return a / d, b / d
        raise Unresolved('expression is outside the supported affine arithmetic')

    def inspect(self, weight_value, reported):
        result = []
        for node in ast.walk(self.tree):
            if not isinstance(node, ast.Dict):
                continue
            keys = [k.value if isinstance(k, ast.Constant) and isinstance(k.value, str)
                    else None for k in node.keys]
            if not {'block_wu', 'normalized_work_ratio'}.issubset(keys):
                continue
            row = {'dictionary_line': node.lineno}
            try:
                if None in keys or len(set(keys)) != len(keys):
                    raise Unresolved('dictionary contains a dynamic or repeated key')
                weight = node.values[keys.index('block_wu')]
                ratio = node.values[keys.index('normalized_work_ratio')]
                trace = {}
                weight_rhs = self.assignment(weight).value if isinstance(weight, ast.Name) else weight
                row['weight_source'] = ast.unparse(weight_rhs)
                if isinstance(weight_rhs, ast.Constant) and numeric(weight_rhs) != weight_value:
                    raise Unresolved('source weight literal differs from digest weight')
                a, b = self.affine(ratio, weight, trace)
                value = a * weight_value + b
                row.update(slope_per_reported_WU=str(a), intercept=str(b), reconstructed=str(value),
                           source_lines=trace, matches_digest=(value == reported))
                if a > 0:
                    # First nonnegative integer weight for which this formula emits > 1.20.
                    first = max(0, (LIMIT - b) // a + 1)
                    assert a * first + b > LIMIT
                    assert first == 0 or a * (first - 1) + b <= LIMIT
                    row['first_reported_WU_above_threshold'] = first
            except Unresolved as exc:
                row['unresolved'] = str(exc)
            result.append(row)
        return result


def self_test():
    prefix = 'block_wu = upstream()\n'
    suffix = "\nreport = {'block_wu': block_wu, 'normalized_work_ratio': ratio}\n"
    def inspect(expression):
        return ReportSource(prefix + 'ratio = ' + expression + suffix).inspect(8, Fraction(2))[0]
    scaled = inspect('block_wu / (2 * 2)')
    assert scaled['matches_digest'] and scaled['slope_per_reported_WU'] == '1/4'
    assert scaled['first_reported_WU_above_threshold'] == 5
    assert inspect('2')['slope_per_reported_WU'] == '0'
    assert not inspect('3')['matches_digest']
    assert 'unresolved' in inspect('read_cpu() / 4')
    ambiguous = prefix + 'ratio = 2\nif flag:\n    ratio = 3' + suffix
    assert 'unresolved' in ReportSource(ambiguous).inspect(8, Fraction(2))[0]


def main():
    self_test()
    known = {128: (Fraction(1, 1024 * 1024), Fraction(0)),
             129: (Fraction(0), Fraction(5, 4))}
    dispositions = {}
    for shard, (file_id, digest_prefix, weight, ratio) in REPORTS.items():
        url = BASE + file_id + '.py'
        with urlopen(url, timeout=25) as response:
            raw = response.read(262145)
        digest = hashlib.sha256(raw).hexdigest()
        if len(raw) > 262144 or not digest.startswith(digest_prefix):
            raise ValueError(f'shard {shard}: source size or digest mismatch')
        sites = ReportSource(raw.decode('utf-8-sig')).inspect(weight, Fraction(ratio))
        matched = bool(sites) and all(s.get('matches_digest') is True for s in sites)
        print(json.dumps({'shard': shard, 'source': url, 'sha256': digest,
                          'digest_weight': weight, 'digest_ratio': ratio, 'sites': sites}), flush=True)
        if shard in known:
            a, b = known[shard]
            if not matched or not all((s['slope_per_reported_WU'], s['intercept']) ==
                                      (str(a), str(b)) for s in sites):
                raise AssertionError(f'shard {shard}: archived formula did not reproduce')
        dispositions[shard] = ('report value reconstructed at inspected sites' if matched
                               else 'report formula unresolved')
    print(json.dumps({'report_dispositions': dispositions, 'core_cpu_measurements': 0,
                      'scope': 'Static report expressions evaluated at digest weights. Upstream weight units and first-connection CPU require independent receipts.'}))


if __name__ == '__main__':
    main()
