"""Audit the origin of shard 128's reported weight without executing its code."""

import ast
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen


REVISION = '63d4ed1fbc60d57347d8b0d59f848c4c68a714c1'
ARCHIVE = 'community/verified/T-005/aafa5126-82dc-4880-9c54-705998d7ff85.py'
DIGEST = '1c374ed6d2957536cd8af0b059ecb6cd85e6a60cb92442304665eb9ae1914cfb'
URL = f'https://raw.githubusercontent.com/legendarymath/sitoshi/{REVISION}/{ARCHIVE}'
REPORTED = 2_560_000


def pinned_source():
    path = Path(__file__).resolve().parents[2] / ARCHIVE
    if path.is_file():
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() == DIGEST:
            return data
    with urlopen(URL, timeout=25) as response:
        data = response.read(128 * 1024 + 1)
    if len(data) > 128 * 1024 or hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError('Archive bytes do not match the T2759 SHA-256 receipt')
    return data


def named_assignment(tree, name):
    matches = [s for s in tree.body if isinstance(s, ast.Assign) and any(
        isinstance(t, ast.Name) and t.id == name for t in s.targets)]
    if len(matches) != 1:
        raise ValueError(f'Expected one module assignment for {name}')
    return matches[0]


def function_index(tree):
    result = {}
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            if node.name in result:
                raise ValueError(f'Ambiguous helper definition: {node.name}')
            result[node.name] = node
    return result


def producer_listing(entry, functions):
    pending = [entry]
    rows = {}
    while pending:
        name = pending.pop()
        if name in rows:
            continue
        fn = functions[name]
        calls = set()
        operations = []
        for node in ast.walk(fn):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in functions:
                    calls.add(node.func.id)
            if isinstance(node, (ast.For, ast.If, ast.While)):
                expression = node.iter if isinstance(node, ast.For) else node.test
                operations.append([node.lineno, type(node).__name__, ast.unparse(expression)])
            elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Return, ast.Expr)):
                if not (isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)):
                    operations.append([node.lineno, type(node).__name__, ast.unparse(node)])
        rows[name] = {'definition_line': fn.lineno, 'direct_local_calls': sorted(calls),
                      'source_operations': sorted(operations)}
        pending.extend(sorted(calls - rows.keys()))
    return rows


def same_expr(a, b):
    return ast.dump(a) == ast.dump(b)


def fixed_increment(fn, first, last):
    # Recognize only the complete zero-init, inclusive range, literal-add, return
    # form. Extra statements or conditional increments invalidate this certificate.
    body = list(fn.body)
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
        body.pop(0)
    args = fn.args
    if (len(body) != 3 or fn.decorator_list or len(args.args) != 2 or args.posonlyargs
            or args.vararg or args.kwarg or args.kwonlyargs or args.defaults):
        return None
    start_arg, end_arg = [arg.arg for arg in args.args]
    init, loop, ret = body
    if not (isinstance(init, ast.Assign) and len(init.targets) == 1 and isinstance(init.targets[0], ast.Name)):
        return None
    acc = init.targets[0].id
    if not (isinstance(init.value, ast.Constant) and type(init.value.value) is int and init.value.value == 0):
        return None
    if not (isinstance(loop, ast.For) and isinstance(loop.target, ast.Name) and not loop.orelse and len(loop.body) == 1):
        return None
    if len({acc, loop.target.id, start_arg, end_arg, 'range'}) != 5:
        return None
    expected_iter = ast.parse(f'range({start_arg}, {end_arg} + 1)', mode='eval').body
    if not same_expr(loop.iter, expected_iter):
        return None
    add = loop.body[0]
    if not (isinstance(add, ast.AugAssign) and isinstance(add.op, ast.Add) and isinstance(add.target, ast.Name)
            and add.target.id == acc and isinstance(add.value, ast.Constant) and type(add.value.value) is int):
        return None
    if not (isinstance(ret, ast.Return) and isinstance(ret.value, ast.Name) and ret.value.id == acc):
        return None
    terms = max(0, last - first + 1)
    return {'terms': terms, 'literal_per_term': add.value.value, 'total': terms * add.value.value,
            'addition_line': add.lineno, 'assumption': 'Python built-in range and the displayed function body'}


def self_test():
    template = 'def count(a, b):\n    w = 0\n    for i in range(a, b + 1):\n        w += 7\n    return w\n'
    def check(src, lo=4, hi=6):
        return fixed_increment(ast.parse(src).body[0], lo, hi)
    assert check(template)['total'] == 21
    assert check(template, 5, 4)['total'] == 0
    assert check(template.replace('w += 7', 'if i % 2:\n            w += 7')) is None
    assert check(template.replace('for i', 'for w')) is None
    assert check(template.replace('b + 1', 'b')) is None
    assert check(template.replace('w += 7', 'w += i')) is None
    tree = ast.parse('def unit():\n    return 7\ndef count():\n    return unit()\ndef unrelated():\n    return 8')
    assert set(producer_listing('count', function_index(tree))) == {'unit', 'count'}


def main():
    self_test()
    tree = ast.parse(pinned_source(), filename=ARCHIVE)
    binding = named_assignment(tree, 'block_wu')
    expected = ast.parse('simulate_block_verification(seed_start, seed_end)', mode='eval').body
    if not same_expr(binding.value, expected):
        raise ValueError('Weight producer differs from the T2759 source receipt')
    bounds = [ast.literal_eval(named_assignment(tree, k).value) for k in ('seed_start', 'seed_end')]
    if bounds != [1_280_000, 1_289_999] or any(type(x) is not int for x in bounds):
        raise ValueError('Seed interval differs from the community digest')
    functions = function_index(tree)
    entry = expected.func.id
    listing = producer_listing(entry, functions)
    for name, details in listing.items():
        print(json.dumps({'producer': name, **details}, sort_keys=True))
    certificate = fixed_increment(functions[entry], *bounds)
    disposition = 'producer source recovered; fixed-increment form unrecognized'
    if certificate is not None:
        disposition = ('literal accumulation matches reported total' if certificate['total'] == REPORTED
                       else 'literal accumulation disagrees with reported total')
    print(json.dumps({'archive_sha256': DIGEST, 'revision': REVISION, 'weight_assignment_line': binding.lineno,
                      'reported_weight': REPORTED, 'seed_bounds_inclusive': bounds,
                      'source_disposition': disposition, 'conditional_arithmetic_certificate': certificate,
                      'scope': 'Static inspection of named local helpers. A matching count establishes arithmetic only. Bitcoin weight and first-connection CPU require independent block receipts.'}, sort_keys=True))


if __name__ == '__main__':
    main()
