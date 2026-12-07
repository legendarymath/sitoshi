"""Compare the five T-005 alarm sources as data. Never import or run them."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
REPO = 'legendarymath/sitoshi'
BRANCH = 'community-verified'
LIMIT = 1024 * 1024
# Shard, submitted file ID, digest fingerprint, reported WU, reported ratio.
CLAIMS = (
    (20, 'dfe5e9d0-79fd-48ab-9b49-34792c0c59fd', '79281047ad62', 4000000, 1.25),
    (24, '572d1551-d05f-46d3-977b-fc25ba5104c7', '56fbbf585c1a', 4000000, 1.25),
    (28, '262044a5-69ee-4ce5-a304-5c1acb3d9977', '2fc5488283ae', 4000000, 1.25),
    (29, '56fc6058-c7c1-42ef-a8df-f1661160d76d', '89444cb03653', 4000000, 1.25),
    (30, 'c31b434a-2357-40a3-b787-c8b960400d79', 'ab6852c9510c', 688169, 1.306),
)


def source_path(file_id):
    return f'community/verified/T-005/{file_id}.py'


def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args], stderr=subprocess.DEVNULL, timeout=10)


def get_bytes(url):
    request = Request(url, headers={'User-Agent': 'sitoshi-redteam-receipt-audit'})
    with urlopen(request, timeout=12) as reply:
        data = reply.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise ValueError('source or metadata exceeds acquisition bound')
    return data


def sources():
    paths = [source_path(row[1]) for row in CLAIMS]
    for ref in ('refs/remotes/origin/' + BRANCH, 'refs/heads/' + BRANCH):
        try:
            commit = git('rev-parse', '--verify', ref + '^{commit}').decode('ascii').strip()
            blobs = {}
            for path in paths:
                obj = commit + ':' + path
                if int(git('cat-file', '-s', obj)) > LIMIT:
                    raise ValueError('oversized git blob')
                blobs[path] = git('cat-file', 'blob', obj)
            if all(fingerprint(blobs[source_path(file_id)], prefix)[1] for _, file_id, prefix, _, _ in CLAIMS):
                return commit, blobs
        except (OSError, subprocess.SubprocessError):
            continue
    metadata = json.loads(get_bytes(f'https://api.github.com/repos/{REPO}/git/ref/heads/{BRANCH}'))
    commit = metadata['object']['sha']
    if metadata['object']['type'] != 'commit' or not re.fullmatch('[0-9a-f]{40}', commit):
        raise ValueError('unexpected GitHub ref response')
    return commit, {p: get_bytes(f'https://raw.githubusercontent.com/{REPO}/{commit}/{p}') for p in paths}


def fingerprint(data, prefix):
    sha256 = hashlib.sha256(data).hexdigest()
    git_blob = hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()
    matches = [name for name, value in [('raw_sha256', sha256), ('git_blob_sha1', git_blob)] if value.startswith(prefix)]
    return sha256, matches


class Coordinate(ast.AST):
    _fields = ('label',)

    def __init__(self, label):
        self.label = label


class NormalizeCoordinates(ast.NodeTransformer):
    def __init__(self, shard):
        self.expected = {'shard_index': shard, 'seed_start': 10000 * shard, 'seed_end': 10000 * shard + 9999}

    def replace(self, name, node):
        key = name.lower()
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value == self.expected.get(key):
            return Coordinate(key)
        return node

    def visit_Assign(self, node):
        self.generic_visit(node)
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            node.value = self.replace(node.targets[0].id, node.value)
        return node

    def visit_Dict(self, node):
        self.generic_visit(node)
        for i, key in enumerate(node.keys):
            if isinstance(key, ast.Constant) and isinstance(key.value, str):
                node.values[i] = self.replace(key.value, node.values[i])
        return node


def tree_hash(tree):
    return hashlib.sha256(ast.dump(tree, include_attributes=False).encode('utf-8')).hexdigest()


def inspect_source(data, shard, wu, ratio):
    tree = ast.parse(data)
    sites = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Dict):
            continue
        if not all(isinstance(k, ast.Constant) and isinstance(k.value, str) for k in node.keys):
            continue
        keys = [k.value for k in node.keys]
        if len(keys) != len(set(keys)):
            continue
        fields = dict(zip(keys, node.values))
        expected = {'block_wu': wu, 'normalized_work_ratio': ratio}
        if all(isinstance(fields.get(k), ast.Constant) and type(fields[k].value) in (int, float) and fields[k].value == v for k, v in expected.items()):
            sites.append(node.lineno)
    original = tree_hash(tree)
    normalized = tree_hash(NormalizeCoordinates(shard).visit(tree))
    return {'syntax_sha256': original, 'coordinate_normalized_sha256': normalized, 'matching_literal_pair_lines': sorted(sites)}


def groups(rows, field):
    buckets = {}
    for row in rows:
        buckets.setdefault(row[field], []).append(row['shard'])
    return sorted(buckets.values())


def self_test():
    first = b"SHARD_INDEX = 20\nr = {'seed_start': 200000, 'block_wu': 4000000, 'normalized_work_ratio': 1.25}\n"
    second = first.replace(b'= 20\n', b'= 28\n').replace(b'200000,', b'280000,')
    a = inspect_source(first, 20, 4000000, 1.25)
    b = inspect_source(second, 28, 4000000, 1.25)
    changed = inspect_source(second.replace(b'1.25', b'1.20'), 28, 4000000, 1.25)
    computed = inspect_source(first.replace(b'1.25', b'5 / 4'), 20, 4000000, 1.25)
    if a['syntax_sha256'] == b['syntax_sha256'] or a['coordinate_normalized_sha256'] != b['coordinate_normalized_sha256']:
        raise AssertionError('coordinate control failed')
    if changed['coordinate_normalized_sha256'] == a['coordinate_normalized_sha256']:
        raise AssertionError('normalizer erased a change to the work claim')
    if a['matching_literal_pair_lines'] != [2] or changed['matching_literal_pair_lines'] or computed['matching_literal_pair_lines']:
        raise AssertionError('literal-pair control failed')
    if fingerprint(b'', 'e3b0c44298fc')[1] != ['raw_sha256'] or fingerprint(b'', 'e69de29bb2d1')[1] != ['git_blob_sha1'] or fingerprint(b'', '000000000000')[1]:
        raise AssertionError('fingerprint controls failed')


def main():
    self_test()
    commit, blobs = sources()
    rows = []
    mismatches = []
    for shard, file_id, prefix, wu, ratio in CLAIMS:
        path = source_path(file_id)
        data = blobs[path]
        digest, matches = fingerprint(data, prefix)
        if len(matches) != 1:
            mismatches.append({'shard': shard, 'expected_prefix': prefix, 'raw_sha256': digest, 'matched_algorithms': matches})
            continue
        rows.append({'shard': shard, 'path': path, 'raw_sha256': digest, 'prefix_matches': matches[0], **inspect_source(data, shard, wu, ratio)})
    if mismatches:
        print(json.dumps({'status': 'fingerprint_unresolved', 'commit': commit, 'records': mismatches}, sort_keys=True))
        return 1
    report = {'status': 'source_comparison_complete', 'commit': commit, 'python': sys.version.split()[0], 'records': rows, 'identical_bytes': groups(rows, 'raw_sha256'), 'identical_syntax': groups(rows, 'syntax_sha256'), 'identical_after_coordinate_normalization': groups(rows, 'coordinate_normalized_sha256'), 'scope': 'Groups compare source representations. A literal-pair site shows only that both numbers occur in one dictionary. It does not establish that the dictionary was emitted. Shared source can process independent inputs. Distinct source does not establish independent timings. Production reachability, work ratios and physical verifier prices remain unverified by this audit.'}
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
