"""Check the unit of T-005 shard 128's published counter without executing community code."""

import argparse
import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen


REVISION = '63d4ed1fbc60d57347d8b0d59f848c4c68a714c1'
ARCHIVE = 'community/verified/T-005/aafa5126-82dc-4880-9c54-705998d7ff85.py'
DIGEST = '1c374ed6d2957536cd8af0b059ecb6cd85e6a60cb92442304665eb9ae1914cfb'
PRODUCER = '''
np.random.seed(seed_start)
block_wu = 0
for seed in range(seed_start, seed_end + 1):
    np.random.seed(seed)
    witness_bytes = np.random.bytes(1024)
    hash_digest = hashes.Hash(hashes.SHA256())
    hash_digest.update(witness_bytes)
    hash_value = hash_digest.finalize()
    block_wu += len(hash_value) * 8
return block_wu
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_archive(path):
    if path is not None:
        raw = path.read_bytes()
    else:
        url = f'https://raw.githubusercontent.com/legendarymath/sitoshi/{REVISION}/{ARCHIVE}'
        with urlopen(url, timeout=30) as response:
            raw = response.read(65537)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, 'Archive SHA-256 mismatch')
    return ast.parse(raw)


def outer_assignments(module):
    # A module-level main guard is allowed. Function-local names are separate.
    pending = list(module.body)
    result = {}
    while pending:
        statement = pending.pop()
        if isinstance(statement, ast.If):
            pending.extend(statement.body + statement.orelse)
        elif isinstance(statement, ast.Assign):
            for target in statement.targets:
                if isinstance(target, ast.Name):
                    result.setdefault(target.id, []).append(statement.value)
    return result


def one_binding(assignments, name):
    values = assignments.get(name, [])
    require(len(values) == 1, f'Expected one outer assignment to {name}')
    return values[0]


def audit(module):
    functions = [node for node in module.body if isinstance(node, ast.FunctionDef)
                 and node.name == 'simulate_block_verification']
    require(len(functions) == 1, 'Expected one weight producer')
    function = functions[0]
    require([arg.arg for arg in function.args.args] == ['seed_start', 'seed_end'],
            'Producer argument order changed')
    expected = ast.parse(PRODUCER).body
    require([ast.dump(s) for s in function.body] == [ast.dump(s) for s in expected],
            'Digest production, loop bounds or accumulated unit changed')

    assignments = outer_assignments(module)
    for name, expression in [('block_wu', 'simulate_block_verification(seed_start, seed_end)'),
                             ('normalized_work_ratio', 'block_wu / (1024 * 1024)')]:
        require(ast.dump(one_binding(assignments, name)) == ast.dump(ast.parse(expression, mode='eval').body),
                f'Published assignment changed for {name}')
    reports = []
    for node in ast.walk(module):
        if isinstance(node, ast.Dict):
            fields = {key.value: value for key, value in zip(node.keys, node.values)
                      if isinstance(key, ast.Constant) and isinstance(key.value, str)}
            if all(isinstance(fields.get(k), ast.Name) and fields[k].id == k
                   for k in ('block_wu', 'normalized_work_ratio')):
                reports.append(node.lineno)
    require(len(reports) == 1, 'Expected one report using both checked assignments')

    start, end = [ast.literal_eval(one_binding(assignments, name)) for name in ('seed_start', 'seed_end')]
    require((start, end) == (1280000, 1289999), 'Shard interval changed')
    digest_bytes = hashlib.sha256().digest_size
    for sample in (b'', b'abc', bytes(1024)):
        require(len(hashlib.sha256(sample).digest()) == digest_bytes == 32, 'SHA-256 width mismatch')
    iterations = len(range(start, end + 1))
    bits = iterations * digest_bytes * 8
    ratio = Fraction(bits, 1024 * 1024)
    require(bits == 2560000 and ratio == Fraction(625, 256), 'Published values differ')
    return {'archive_sha256': DIGEST, 'revision': REVISION, 'report_line': reports[0],
            'iterations': iterations, 'sha256_output_bytes': digest_bytes,
            'counter_unit': 'digest bits', 'counter_total': bits,
            'reported_ratio_exact': str(ratio), 'reported_ratio_decimal': float(ratio),
            'scope': 'Source arithmetic. Block weight and first-connection CPU require separate evidence.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='Optional local copy of the pinned report')
    args = parser.parse_args()
    print(json.dumps(audit(read_archive(args.archive)), sort_keys=True))
