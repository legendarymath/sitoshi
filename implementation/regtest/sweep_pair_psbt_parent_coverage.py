"""Measure authenticated funding-output coverage across a pair of Core wallet PSBTs."""

import base64
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_pair_psbt_parent_coverage.json'
VERIFY = 'python3 implementation/regtest/sweep_pair_psbt_parent_coverage.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for folder in (Path('/workspace/sitoshi'), Path('/opt')):
        for path in sorted(folder.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


def run_node(work, benchmark):
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={work}', f'-rpcport={port}']

    def rpc(method, *args, wallet=None):
        selected = [f'-rpcwallet={wallet}'] if wallet else []
        values = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
        command = [cli, *common, *selected, '-rpcwait', '-rpcwaittimeout=30', method, *values]
        reply = subprocess.run(command, capture_output=True, text=True, timeout=90)
        if reply.returncode:
            raise RuntimeError(f'{method}: {reply.stderr.strip()}')
        value = reply.stdout.strip()
        try:
            return json.loads(value)
        except json.JSONDecodeError:
            return value

    args = [daemon, *common, '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0']
    with subprocess.Popen(args) as node:
        try:
            info = rpc('getnetworkinfo')
            require(280000 <= info['version'] < 290000, f'Core 28 required, got {info}')
            return benchmark(rpc, info['subversion'])
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                    node.wait(timeout=30)
                except (RuntimeError, subprocess.TimeoutExpired):
                    node.kill()
                    node.wait()


def funding(rpc, layout, miner):
    kinds = {'anchor': 'bech32m', 'left': 'bech32m', 'right': 'bech32m', 'v0': 'bech32'}
    addresses = {key: rpc('getnewaddress', '', kind, wallet='signer') for key, kind in kinds.items()}
    groups = [list(kinds)] if layout == 'one_parent' else [[key] for key in kinds]
    outpoints, bodies = {}, {}
    for group in groups:
        payments = {addresses[key]: 0.01 for key in group}
        txid = rpc('sendmany', '', payments, wallet='bank')
        raw = rpc('gettransaction', txid, wallet='bank')['hex']
        tx = rpc('decoderawtransaction', raw)
        require(tx['txid'] == txid, 'funding txid readback failed')
        bodies[txid] = raw
        for key in group:
            matches = [v['n'] for v in tx['vout'] if v['scriptPubKey'].get('address') == addresses[key]]
            require(len(matches) == 1, 'funding output is ambiguous')
            outpoints[key] = {'txid': txid, 'vout': matches[0]}
    rpc('generatetoaddress', 1, miner)
    return outpoints, bodies


def wallet_psbt(rpc, inputs, destination, amount):
    bare = rpc('createpsbt', inputs, [{destination: amount}], 0, True)
    prepared = rpc('walletprocesspsbt', bare, False, 'ALL', False, False, wallet='signer')['psbt']
    signed = rpc('walletprocesspsbt', prepared, True, 'ALL', False, True, wallet='signer')['psbt']
    final = rpc('finalizepsbt', signed)
    require(final['complete'], 'wallet did not complete the fixture')
    admission = rpc('testmempoolaccept', [final['hex']])[0]
    require(admission['allowed'], f'standalone admission failed: {admission}')
    decoded = rpc('decodepsbt', prepared)
    bare_decoded = rpc('decodepsbt', bare)
    require(decoded['tx']['txid'] == bare_decoded['tx']['txid'] == admission['txid'], 'transaction identity changed')
    return decoded, bare_decoded, len(base64.b64decode(prepared, validate=True)), admission['vsize']


def embedded_parents(docs):
    parents = {}
    for doc in docs:
        for fields in doc['inputs']:
            if 'non_witness_utxo' in fields:
                parent = fields['non_witness_utxo']
                parents[parent['txid']] = parent
    return parents


def inspect(docs, parents):
    missing, ineligible = set(), []
    authenticated = 0
    for side, doc in enumerate(docs):
        for position, (vin, fields) in enumerate(zip(doc['tx']['vin'], doc['inputs'], strict=True)):
            require(not vin['scriptSig']['hex'], 'fixture requires native inputs')
            txid = vin['txid']
            if txid not in parents:
                missing.add(txid)
                continue
            parent = parents[txid]
            require(parent['txid'] == txid and 0 <= vin['vout'] < len(parent['vout']), 'invalid outpoint')
            output = parent['vout'][vin['vout']]
            require(output['n'] == vin['vout'], 'parent output index mismatch')
            script_hex = output['scriptPubKey']['hex']
            if 'witness_utxo' in fields:
                witness = fields['witness_utxo']
                require((witness['amount'], witness['scriptPubKey']['hex']) == (output['value'], script_hex), 'prevout mismatch')
            authenticated += 1
            script = bytes.fromhex(script_hex)
            eligible = (4 <= len(script) <= 42 and 0x51 <= script[0] <= 0x60 and script[1] == len(script) - 2)
            if not eligible:
                ineligible.append([side, position])
    return authenticated, missing, ineligible


def measure_pair(rpc, shape, points, bodies, destination):
    left = 'v0' if shape == 'prior_v0' else 'left'
    right = 'v0' if shape == 'replacement_v0' else 'right'
    prior = wallet_psbt(rpc, [points[left], points['anchor']], destination, 0.0199)
    replacement = wallet_psbt(rpc, [points['anchor'], points[right]], destination, 0.0198)
    docs = [prior[0], replacement[0]]
    bare_docs = [prior[1], replacement[1]]
    parents = embedded_parents(docs)
    covered, missing, _ = inspect(docs, parents)
    separate_missing = [inspect([doc], embedded_parents([doc]))[1] for doc in docs]
    require(embedded_parents(bare_docs) == {} and inspect(bare_docs, {})[0] == 0, 'bare PSBT control')
    require(missing <= set(bodies), 'supplement unavailable')
    for txid in missing:
        parent = rpc('decoderawtransaction', bodies[txid])
        require(parent['txid'] == txid, 'supplement has a different txid')
        parents[txid] = parent
    complete, unresolved, ineligible = inspect(docs, parents)
    expected = {'all_v1': [], 'prior_v0': [[0, 0]], 'replacement_v0': [[1, 1]]}[shape]
    require(complete == 4 and not unresolved and ineligible == expected, 'pair eligibility mismatch')
    referenced = {vin['txid'] for doc in docs for vin in doc['tx']['vin']}
    require(inspect(bare_docs, parents) == (4, set(), expected), 'result depends on unauthenticated PSBT metadata')
    for txid in referenced:
        reduced = {key: value for key, value in parents.items() if key != txid}
        require(inspect(bare_docs, reduced)[1] == {txid}, 'missing funding body went undetected')

    def payload_bytes(ids):
        return sum(len(bytes.fromhex(bodies[txid])) for txid in ids)

    pooled = payload_bytes(missing)
    separate = sum(payload_bytes(ids) for ids in separate_missing)
    require(pooled <= separate, 'pooling increased the supplemental payload')
    return {'shape': shape, 'prepared_psbt_bytes': [prior[2], replacement[2]],
            'standalone_signed_vsize': [prior[3], replacement[3]], 'distinct_referenced_parents': len(referenced),
            'embedded_parent_fields': [sum('non_witness_utxo' in f for f in doc['inputs']) for doc in docs],
            'input_occurrences_authenticated_before_supplement': covered,
            'additional_distinct_parents': len(missing), 'separate_supplement_bytes': separate,
            'pooled_supplement_bytes': pooled, 'supplement_bytes_saved': separate - pooled,
            'input_occurrences_authenticated_after_supplement': complete, 'ineligible_positions': ineligible,
            'prevout_eligibility_gate_passed': not ineligible}


def benchmark(rpc, core):
    rpc('createwallet', 'bank')
    rpc('createwallet', 'signer')
    miner = rpc('getnewaddress', '', 'bech32m', wallet='bank')
    destination = rpc('getnewaddress', '', 'bech32m', wallet='signer')
    rpc('generatetoaddress', 110, miner)
    rows = []
    for layout in ('one_parent', 'separate_parents'):
        points, bodies = funding(rpc, layout, miner)
        for shape in ('all_v1', 'prior_v0', 'replacement_v0'):
            row = measure_pair(rpc, shape, points, bodies, destination)
            require(row['distinct_referenced_parents'] == (1 if layout == 'one_parent' else 3), 'funding layout mismatch')
            rows.append({'funding_layout': layout, **row})
    return {'result': 'PASS', 'core': core, 'verify_cmd': VERIFY, 'rows': rows,
            'scope': 'Unsigned Core wallet PSBTs. Counts include the shared input once per transaction. Supplemental bytes count complete raw funding transactions including witness, excluding transport framing. Admission is standalone for each signed transaction. The eligibility gate covers authenticated prevout scripts only.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-pair-') as work:
        record = run_node(work, benchmark)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        temp = Path(stream.name)
        try:
            json.dump(record, stream, indent=2, sort_keys=True)
            stream.write('\n')
        except BaseException:
            stream.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
