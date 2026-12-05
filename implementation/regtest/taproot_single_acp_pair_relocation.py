"""Measure whether an already signed Taproot input/output pair can change position.

Run from any directory with Bitcoin Core 28 bitcoind and bitcoin-cli installed.
All keys and chain data belong to a fresh private regtest. Only the final compact
spend is broadcast. Other layouts spend the same coins through testmempoolaccept.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'taproot_single_acp_pair_relocation.json'
OWNER_SAT = 2_000_000
SPONSOR_SAT = 1_000_000
FEE_SAT = 5_000
SEQUENCE = 0xfffffffd


def btc(sat):
    return f'{sat // 100_000_000}.{sat % 100_000_000:08d}'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def argument(value):
    if isinstance(value, str):
        return value
    return json.dumps(value, separators=(',', ':'))


def with_witnesses(unsigned_hex, signatures):
    # createrawtransaction produced a legacy serialization with empty scriptSigs.
    # Each fixture input has a single key-path signature in its witness stack.
    body = bytes.fromhex(unsigned_hex)
    require(body[4] == len(signatures) < 253, 'unexpected stripped input count')
    stacks = bytearray()
    for signature in signatures:
        raw = bytes.fromhex(signature)
        require(len(raw) in (64, 65), 'unexpected key-path signature length')
        stacks.extend(bytes([1, len(raw)]) + raw)
    return (body[:4] + b'\x00\x01' + body[4:-4] + stacks + body[-4:]).hex()


def measure(rpc):
    node = rpc('getnetworkinfo')
    require(node['version'] // 10000 == 28, 'fixture requires Bitcoin Core 28.x')
    for wallet in ('owner', 'sponsor'):
        rpc('createwallet', wallet)

    def address(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)

    miner = address('sponsor')
    rpc('generatetoaddress', 101, miner)
    owner_funding = address('owner')
    recipient = address('owner')
    sponsors = [address('sponsor') for _ in range(15)]
    funding = {a: btc(SPONSOR_SAT) for a in sponsors}
    funding[owner_funding] = btc(OWNER_SAT)
    funding_txid = rpc('sendmany', '', funding, wallet='sponsor')
    rpc('generatetoaddress', 1, miner)
    funding_hex = rpc('gettransaction', funding_txid, wallet='sponsor')['hex']
    funded = rpc('decoderawtransaction', funding_hex)
    vout = {o['scriptPubKey'].get('address'): o['n'] for o in funded['vout']}
    require(all(a in vout for a in funding), 'missing confirmed prevout')

    def unsigned(count, position, owner_delta=0):
        order = sponsors[:count]
        order.insert(position, owner_funding)
        inputs = [{'txid': funding_txid, 'vout': vout[a], 'sequence': SEQUENCE} for a in order]
        outputs = []
        for a in order:
            if a == owner_funding:
                outputs.append({recipient: btc(OWNER_SAT + owner_delta)})
            else:
                fee = FEE_SAT if a == sponsors[0] else 0
                outputs.append({a: btc(SPONSOR_SAT - fee)})
        return rpc('createrawtransaction', inputs, outputs, 0)

    original = unsigned(15, 15)
    owner_result = rpc('signrawtransactionwithwallet', original, [], 'SINGLE|ANYONECANPAY', wallet='owner')
    owner_inputs = rpc('decoderawtransaction', owner_result['hex'])['vin']
    require(all(not i.get('txinwitness') for i in owner_inputs[:15]), 'owner signed a sponsor input')
    [owner_sig] = owner_inputs[15]['txinwitness']
    require(len(bytes.fromhex(owner_sig)) == 65 and owner_sig.endswith('83'), 'wrong owner hash type')

    def assemble(count, position, owner_delta=0):
        # Sign sponsors on this exact body, including on the negative control.
        # The sponsor wallet has no owner key. Insert the cached owner signature last.
        body = unsigned(count, position, owner_delta)
        partial = rpc('signrawtransactionwithwallet', body, [], 'DEFAULT', wallet='sponsor')
        ins = rpc('decoderawtransaction', partial['hex'])['vin']
        require(not ins[position].get('txinwitness'), 'sponsor signed owner input')
        sigs = []
        for index, entry in enumerate(ins):
            if index == position:
                sigs.append(owner_sig)
            else:
                [sig] = entry['txinwitness']
                require(len(bytes.fromhex(sig)) == 64, 'unexpected sponsor hash type')
                sigs.append(sig)
        return with_witnesses(body, sigs)

    rows = []
    fixtures = {}
    for count in (15, 1):
        for position in range(count + 1):
            raw = assemble(count, position)
            decoded = rpc('decoderawtransaction', raw)
            pair_input = decoded['vin'][position]
            pair_output = decoded['vout'][position]
            require((pair_input['txid'], pair_input['vout']) == (funding_txid, vout[owner_funding]), 'owner prevout moved incorrectly')
            require(pair_input['txinwitness'] == [owner_sig], 'owner witness changed')
            require(pair_output['scriptPubKey']['address'] == recipient, 'recipient changed')
            require(round(pair_output['value'] * 100_000_000) == OWNER_SAT, 'owner output amount changed')
            [entry] = rpc('testmempoolaccept', [raw])
            require(entry.get('allowed'), f'positive layout {count}/{position}: {entry}')
            require(round(entry['fees']['base'] * 100_000_000) == FEE_SAT, 'fee mismatch')
            rows.append({'sponsors': count, 'owner_position': position, 'weight_wu': decoded['weight'], 'vsize': decoded['vsize'], 'wire_bytes': decoded['size'], 'txid': decoded['txid'], 'wtxid': decoded['hash']})
            if (count, position) == (15, 15):
                fixtures['original_hex'] = raw
            if (count, position) == (1, 0):
                fixtures['compact_hex'] = raw

    weight = {n: {r['weight_wu'] for r in rows if r['sponsors'] == n} for n in (15, 1)}
    require(all(len(values) == 1 for values in weight.values()), 'weight changed under permutation')
    saved = min(weight[15]) - min(weight[1])
    require(saved > 0, 'compact spend did not save weight')
    changed = assemble(1, 0, owner_delta=-1)
    [negative] = rpc('testmempoolaccept', [changed])
    reason = negative.get('reject-reason', '')
    require(negative.get('allowed') is False and any(s in reason.lower() for s in ('script', 'schnorr')), f'expected signature rejection: {negative}')

    compact_txid = rpc('sendrawtransaction', fixtures['compact_hex'])
    [blockhash] = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', blockhash, 2)
    [confirmed] = [tx for tx in block['tx'] if tx['txid'] == compact_txid]
    compact = next(r for r in rows if r['sponsors'] == 1 and r['owner_position'] == 0)
    require(confirmed['hash'] == compact['wtxid'] and confirmed['vin'][0]['txinwitness'] == [owner_sig], 'mined witness mismatch')
    return {'schema': 1, 'network': 'regtest', 'core_version': node['version'], 'scope': 'Taproot key path, no annex, owner SINGLE|ANYONECANPAY, sponsors DEFAULT', 'owner_signed_at': 15, 'owner_amount_sat': OWNER_SAT, 'fee_sat_per_positive_layout': FEE_SAT, 'accepted_layouts': rows, 'original_minus_compact_wu': saved, 'negative_control': {'owner_output_delta_sat': -1, 'reject_reason': reason}, 'mined_compact_wtxid': confirmed['hash'], 'mined_block': blockhash, 'owner_signature_hex': owner_sig, 'funding_hex': funding_hex, **fixtures}


def isolated_run():
    daemon = shutil.which('bitcoind')
    require(daemon, 'bitcoind missing')
    cli = shutil.which('bitcoin-cli') or str(Path(daemon).with_name('bitcoin-cli'))
    with tempfile.TemporaryDirectory(prefix='sitoshi-pair-') as datadir:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        # The fresh chain has no fee history when sendmany funds the fixture.
        process = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.00002000'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=None):
            flags = [f'-rpcwallet={wallet}'] if wallet else []
            cmd = [cli, *common, '-rpcconnect=127.0.0.1', '-rpcwait', '-rpcwaittimeout=45', *flags, method, *map(argument, args)]
            result = subprocess.run(cmd, text=True, capture_output=True, timeout=90)
            require(result.returncode == 0, f'{method}: {result.stderr.strip()}')
            out = result.stdout.strip()
            return json.loads(out) if out.startswith(('{', '[')) else out

        try:
            return measure(rpc)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def main():
    report = isolated_run()
    payload = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as handle:
        pending = Path(handle.name)
    try:
        pending.write_bytes(payload)
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'accepted_layouts': len(report['accepted_layouts']), 'original_minus_compact_wu': report['original_minus_compact_wu'], 'mined_compact_wtxid': report['mined_compact_wtxid'], 'negative_control': report['negative_control'], 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()
