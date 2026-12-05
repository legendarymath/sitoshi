"""Measure P2WSH script availability across Bitcoin Core 28 PSBT finalization."""
import base64
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_finalized_psbt_script_recovery.json'
VERIFY = 'python3 implementation/regtest/sweep_finalized_psbt_script_recovery.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).digest()


def fixture_wif(index):
    # Publicly reproducible private keys for isolated regtest outputs only.
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    payload = b'\xef' + index.to_bytes(32, 'big') + b'\x01'
    value = int.from_bytes(payload + sha256(sha256(payload))[:4], 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


def start_node(work):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = ['-regtest', f'-datadir={work}', f'-rpcport={port}']
    # The fresh chain has only coinbase transactions when sendmany needs a fee estimate.
    node = subprocess.Popen(
        ['bitcoind', *args, '-fallbackfee=0.0002', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0', '-server=1'],
        stdout=subprocess.DEVNULL,
    )

    def rpc(method, *params, wallet=None, wait=False):
        flags = ['-rpcwait', '-rpcwaittimeout=30'] if wait else []
        if wallet:
            flags.append(f'-rpcwallet={wallet}')
        argv = [p if isinstance(p, str) else json.dumps(p, separators=(',', ':')) for p in params]
        reply = subprocess.run(['bitcoin-cli', *args, *flags, method, *argv], capture_output=True, text=True, timeout=60)
        if reply.returncode:
            raise RuntimeError(f'{method} failed: {reply.stderr.strip()}')
        raw = reply.stdout.strip()
        return json.loads(raw) if raw.startswith(('{', '[')) else raw

    return node, rpc


def prepare(rpc):
    for name in ['bank', 'alice', 'bob']:
        rpc('createwallet', name)
    miner = rpc('getnewaddress', '', 'bech32', wallet='bank')
    tap = rpc('getnewaddress', '', 'bech32m', wallet='bank')
    rpc('generatetoaddress', 101, miner)
    addresses = [tap]
    descriptors = []
    for index, wallet in enumerate(['alice', 'bob'], start=1):
        private = f'wsh(multi(1,{fixture_wif(index)}))'
        info = rpc('getdescriptorinfo', private)
        private_checked = private + '#' + info['checksum']
        result = rpc('importdescriptors', [{'desc': private_checked, 'timestamp': 'now'}], wallet=wallet)
        require(result[0]['success'], f'{wallet} descriptor import failed')
        descriptors.append(info['descriptor'])
        addresses.append(rpc('deriveaddresses', info['descriptor'])[0])
    funding_id = rpc('sendmany', '', {address: 0.01 for address in addresses}, wallet='bank')
    rpc('generatetoaddress', 1, miner)
    receipt = rpc('gettransaction', funding_id, wallet='bank')
    require(receipt['confirmations'] >= 1, 'funding receipt is unconfirmed')
    funding = rpc('decoderawtransaction', receipt['hex'])
    require(funding['txid'] == funding_id, 'funding body identity mismatch')
    by_address = {v['scriptPubKey'].get('address'): v for v in funding['vout']}
    selected = [by_address[address] for address in addresses]
    prevouts = [(funding_id, out['n']) for out in selected]
    scripts = [bytes.fromhex(out['scriptPubKey']['hex']) for out in selected]
    require(len(set(scripts)) == 3 and scripts[0][:2] == b'\x51\x20', 'unexpected funding layout')
    require(all(len(s) == 34 and s[:2] == b'\x00\x20' for s in scripts[1:]), 'expected two P2WSH prevouts')
    payout = rpc('getnewaddress', '', 'bech32m', wallet='bank')
    base = rpc('createpsbt', [{'txid': txid, 'vout': n} for txid, n in prevouts], [{payout: 0.02998}])
    return rpc('utxoupdatepsbt', base, descriptors), prevouts, scripts


def recover(explicit, witness, program):
    candidates = []
    if explicit is not None:
        candidates.append(('explicit', explicit))
    if witness:
        candidates.append(('final_witness', witness[-1]))
    if not candidates or any(sha256(script) != program for _, script in candidates):
        return None, None
    return '+'.join(source for source, _ in candidates), candidates[0][1]


def measure(rpc, name, psbt, prevouts, scripts, expected, unsigned_hex):
    decoded = rpc('decodepsbt', psbt)
    tx = decoded['tx']
    require([(i['txid'], i['vout']) for i in tx['vin']] == prevouts, 'funding outpoints changed')
    # The txid commits to every byte of the unsigned, witness-free transaction.
    require(tx['txid'] == unsigned_hex and len(decoded['inputs']) == len(prevouts), 'unsigned transaction changed')
    reads = []
    for index in (1, 2):
        item = decoded['inputs'][index]
        field = item.get('witness_script')
        explicit = bytes.fromhex(field['hex']) if field is not None else None
        witness = [bytes.fromhex(v) for v in item.get('final_scriptwitness', [])]
        source, script = recover(explicit, witness, scripts[index][2:])
        require(source == expected[index - 1], f'{name} input {index}: expected {expected[index - 1]}, read {source}')
        reads.append({'input': index, 'source': source, 'script_bytes': len(script), 'script_sha256': sha256(script).hex(), 'final_stack_items': len(witness), 'partial_signatures': len(item.get('partial_signatures', {}))})
    return {'stage': name, 'psbt_bytes': len(base64.b64decode(psbt, validate=True)), 'authenticated_scripts': len(reads), 'reads': reads}


def benchmark(rpc):
    network = rpc('getnetworkinfo', wait=True)
    require(280000 <= network['version'] < 290000, 'benchmark requires Bitcoin Core 28')
    start, prevouts, scripts = prepare(rpc)
    unsigned_id = rpc('decodepsbt', start)['tx']['txid']

    def sign(psbt, wallet):
        return rpc('walletprocesspsbt', psbt, True, 'ALL', True, False, wallet=wallet)['psbt']

    def finalize(psbt, complete):
        answer = rpc('finalizepsbt', psbt, False)
        require(answer['complete'] == complete, 'unexpected finalization status')
        return answer['psbt']

    alice_signed = sign(start, 'alice')
    alice_final = finalize(alice_signed, False)
    bob_signed = sign(alice_final, 'bob')
    both_final = finalize(bob_signed, False)
    all_final = finalize(sign(both_final, 'bank'), True)
    stages = [
        ('descriptor_update', start, ['explicit', 'explicit']),
        ('alice_signed', alice_signed, ['explicit', 'explicit']),
        ('alice_finalized', alice_final, ['final_witness', 'explicit']),
        ('bob_signed', bob_signed, ['final_witness', 'explicit']),
        ('both_p2wsh_finalized', both_final, ['final_witness', 'final_witness']),
        ('all_inputs_finalized', all_final, ['final_witness', 'final_witness']),
    ]
    rows = [measure(rpc, name, psbt, prevouts, scripts, sources, unsigned_id) for name, psbt, sources in stages]
    require(rows[1]['reads'][0]['partial_signatures'] == 1 and rows[3]['reads'][1]['partial_signatures'] == 1, 'independent partial signatures missing')
    extracted = rpc('finalizepsbt', all_final, True)
    raw = extracted['hex']
    signed = rpc('decoderawtransaction', raw)
    require(extracted['complete'] and signed['txid'] == unsigned_id, 'extraction changed transaction identity')
    stacks = [[bytes.fromhex(v) for v in signed['vin'][i]['txinwitness']] for i in (1, 2)]
    for stack, output in zip(stacks, scripts[1:]):
        require(len(stack) == 3 and sha256(stack[-1]) == output[2:], 'extracted witness disagrees with confirmed output')
    target = scripts[1][2:]
    controls = {
        'absent': (None, []),
        'other_funding_script': (None, stacks[1]),
        'matching_script_in_nonfinal_position': (None, [stacks[0][-1], stacks[0][1]]),
        'disagreeing_explicit_and_final': (stacks[1][-1], stacks[0]),
    }
    for name, (explicit, stack) in controls.items():
        require(recover(explicit, stack, target) == (None, None), f'recovery control failed: {name}')
    admission = rpc('testmempoolaccept', [raw])[0]
    require(admission['allowed'] and admission['wtxid'] == signed['hash'], 'completed transaction failed admission')
    return {'result': 'PASS', 'core': network['subversion'], 'verify_cmd': VERIFY, 'funding_txid': prevouts[0][0], 'spend_txid': signed['txid'], 'spend_wtxid': signed['hash'], 'admitted_vsize': admission['vsize'], 'stages': rows, 'withheld_controls': list(controls), 'scope': 'Core 28 PSBT v0, native P2WSH 1-of-1 multisig, independently known confirmed prevouts. PSBT sizes include signatures and metadata. This measures script transport only.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-final-') as work:
        node, rpc = start_node(work)
        try:
            record = benchmark(rpc)
        finally:
            node.terminate()
            try:
                node.wait(timeout=30)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
    encoded = json.dumps(record, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        temporary = Path(stream.name)
        stream.write(encoded)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'result': record['result'], 'core': record['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'stages': [{'stage': r['stage'], 'psbt_bytes': r['psbt_bytes'], 'sources': [s['source'] for s in r['reads']]} for r in record['stages']], 'admitted_vsize': record['admitted_vsize'], 'withheld_controls': record['withheld_controls']}))


if __name__ == '__main__':
    main()
