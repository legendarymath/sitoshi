import contextlib
import io
import json
import re
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
CONTROL = ROOT / 'specs/drafts/sit_bip_0002_honest_block_first_acceptance.py'
ARCHIVED_BLOCK_SHA256 = '51cd124fe940ccf7bb7e84e6dbf2afb9ef60de09378ae78d9d8cd9f1c31af59d'
TIP = re.compile(r'\bUpdateTip:\s+new best=([0-9a-f]{64})\b', re.I)
BENCH = re.compile(r'\[bench(?:\]|:)', re.I)
SUBMIT = re.compile(r'\bmethod=submitblock\b', re.I)
VERIFY = re.compile(r'\bVerify\s+(\d+)\s+txins\s*:\s*([0-9]+(?:\.[0-9]+)?)\s*(ns|us|µs|μs|ms|s)\b', re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def activation_windows(lines, parent, child):
    previous_tip = None
    bench_lines = []
    submissions = 0
    windows = []
    child_activations = 0
    for line in lines:
        tip = TIP.search(line)
        if tip:
            current = tip.group(1).lower()
            if current == child:
                child_activations += 1
                if previous_tip == parent:
                    windows.append((submissions, bench_lines))
            previous_tip = current
            bench_lines = []
            submissions = 0
        elif previous_tip == parent:
            if SUBMIT.search(line):
                submissions += 1
            if BENCH.search(line):
                bench_lines.append(line.strip())
    return child_activations, windows


def classify(lines, parent, child):
    activations, windows = activation_windows(lines, parent, child)
    result = {'child_activations': activations, 'direct_parent_windows': len(windows)}
    if activations != 1 or len(windows) != 1:
        return dict(result, status='missing_or_repeated_activation')
    submissions, bench_lines = windows[0]
    result.update(submitblock_calls=submissions, bench_lines=bench_lines)
    if submissions != 1:
        return dict(result, status='submitblock_call_not_uniquely_identified')
    matches = [match for line in bench_lines for match in VERIFY.finditer(line)]
    if len(matches) != 1:
        return dict(result, status='unresolved_verification_label', matching_labels=len(matches))
    count, value, unit = matches[0].groups()
    return dict(result, status='logged_interval_identified', core_reported_txins=int(count), logged_value=value, logged_unit=unit)


def self_test():
    parent, child, other = (letter * 64 for letter in 'abc')
    def tip(block):
        return 'UpdateTip: new best=' + block
    call = '[rpc] ThreadRPCServer method=submitblock'
    sample = '[bench] - Verify 32 txins: 0.75ms (0.023ms/txin)'
    valid = [sample, tip(parent), call, sample, tip(child), sample]
    result = classify(valid, parent, child)
    require(result.get('logged_value') == '0.75' and result['bench_lines'] == [sample], 'window attribution failed')
    for lines in ([tip(parent), call, sample, sample, tip(child)],
                  [tip(parent), call, sample, tip(other), tip(child)],
                  [tip(parent), sample, tip(child)],
                  [tip(parent), call, tip(child), sample],
                  valid + [tip(parent), call, sample, tip(child)]):
        require(classify(lines, parent, child)['status'] != 'logged_interval_identified', 'ambiguous or unrelated label accepted')


def capture_control(directory):
    paths = []
    original = subprocess.Popen

    class LoggedProcess(original):
        def __init__(self, args, *positional, **keywords):
            if isinstance(args, (tuple, list)):
                words = [str(item) for item in args]
                daemon = any(Path(word).name == 'bitcoind' for word in words)
                info_only = any(word in ('-version', '--version', '-help', '--help') for word in words)
                if daemon and not info_only:
                    path = directory / ('core-%03d.log' % len(paths))
                    paths.append(path)
                    args = [*args, '-debug=bench', '-debug=rpc', '-loglevel=bench:trace', '-loglevel=rpc:debug', '-debuglogfile=' + str(path)]
            super().__init__(args, *positional, **keywords)

    output = io.StringIO()
    with patch.object(subprocess, 'Popen', LoggedProcess), patch.object(sys, 'argv', [str(CONTROL)]), patch.object(sys, 'path', [str(CONTROL.parent), *sys.path]), contextlib.redirect_stdout(output):
        try:
            runpy.run_path(str(CONTROL), run_name='__main__')
        except SystemExit as stop:
            if stop.code not in (None, 0):
                raise
    decoder = json.JSONDecoder()
    text = output.getvalue()
    receipts = []
    for start in re.finditer(r'(?m)^[ \t]*\{', text):
        try:
            obj, _ = decoder.raw_decode(text, start.end() - 1)
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('status') == 'control_replayed':
            receipts.append(obj)
    require(len(receipts) == 1, 'expected one completed T2655 control receipt')
    return receipts[0], paths


def block_identity(receipt):
    pending = [receipt]
    identities = set()
    while pending:
        item = pending.pop()
        if isinstance(item, dict):
            fields = ('parent', 'block_id', 'full_block_sha256')
            if all(re.fullmatch(r'[0-9a-f]{64}', str(item.get(key, ''))) for key in fields):
                identities.add(tuple(item[key] for key in fields))
            pending.extend(item.values())
        elif isinstance(item, list):
            pending.extend(item)
    require(len(identities) == 1, 'expected one identified block in the control receipt')
    return identities.pop()


def main():
    self_test()
    with tempfile.TemporaryDirectory(prefix='r65-honest-log-') as temp:
        receipt, paths = capture_control(Path(temp))
        parent, child, digest = block_identity(receipt)
        observations = receipt['observations']
        require(receipt['signed_inputs'] == 32 and len(observations) == 2, 'unexpected honest control shape')
        require(all(row['core_version'] == 280000 for row in observations), 'unexpected Core version')
        require(len({row['block_WU'] for row in observations}) == 1, 'control nodes disagree on block weight')
        nodes = []
        for path in paths:
            if path.is_file():
                with path.open(encoding='utf-8', errors='replace') as stream:
                    nodes.append(dict(log=path.name, **classify(stream, parent, child)))
        captured = [node for node in nodes if node['direct_parent_windows'] == 1 and node['child_activations'] == 1 and node.get('bench_lines')]
        identified = [node for node in captured if node['status'] == 'logged_interval_identified']
        print(json.dumps({'parent': parent, 'block_id': child, 'full_block_sha256': digest, 'matches_archived_T2655_bytes': digest == ARCHIVED_BLOCK_SHA256, 'block_WU': observations[0]['block_WU'], 'nodes': nodes, 'nodes_with_anchored_bench_lines': len(captured), 'nodes_with_identified_interval': len(identified), 'scope': 'Instrumented stock-Core honest control. Values retain the units and precision Core logged. No daemon CPU ratio or candidate timing is inferred.'}, ensure_ascii=True), flush=True)
        require(len(captured) >= 2, 'fewer than two independent Core logs captured the parent-to-child benchmark window')


if __name__ == '__main__':
    main()
