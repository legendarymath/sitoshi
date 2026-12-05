"""Measure independent Taproot fee sponsorship for the SIT-BIP-0412 R6.1 allowance.

Run from any directory with Bitcoin Core 28 bitcoind and bitcoin-cli on PATH.
Every wallet and outpoint is created inside a disposable, network-isolated regtest.
"""
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
from decimal import Decimal


DATASET = Path(__file__).resolve().parents[2] / 'benchmarks' / 'reserve_r61_independent_sponsors.json'
SATOSHIS = 100_000_000
VALUE = {'escrow': 200_000, 'alice': 1_000, 'bob': 2_000}
ACP = 'ALL|ANYONECANPAY'


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def btc(sats):
    return format(Decimal(sats) / SATOSHIS, '.8f')


def satoshis(amount):
    scaled = Decimal(str(amount)) * SATOSHIS
    require(scaled == scaled.to_integral_value(), amount)
    return int(scaled)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([prefix]) + n.to_bytes(size, 'little')
    raise ValueError(n)


def field(data):
    return compact(len(data)) + data


def transaction(coins, order, output_script, signatures):
    # The same version, sequences, locktime, amount and output script are used
    # in each wallet's draft and in both final assemblies. Each input has an empty scriptSig.
    raw = bytearray((3).to_bytes(4, 'little'))
    if signatures:
        raw.extend(b'\x00\x01')
    raw.extend(compact(len(order)))
    for name in order:
        txid, vout = coins[name]
        raw.extend(bytes.fromhex(txid)[::-1])
        raw.extend(vout.to_bytes(4, 'little') + b'\x00\xfd\xff\xff\xff')
    raw.extend(b'\x01' + VALUE['escrow'].to_bytes(8, 'little') + field(output_script))
    if signatures:
        for name in order:
            sig = signatures.get(name)
            raw.extend(b'\x00' if sig is None else b'\x01' + field(bytes.fromhex(sig)))
    raw.extend(bytes(4))
    return raw.hex()


def wallet_signature(rpc, wallet, raw, hashtype, position):
    signed = rpc('signrawtransactionwithwallet', raw, [], hashtype, wallet=wallet)
    require(signed['complete'], signed.get('errors', 'incomplete signature'))
    decoded = rpc('decoderawtransaction', signed['hex'])
    stack = decoded['vin'][position]['txinwitness']
    require(len(stack) == 1, stack)
    sig = bytes.fromhex(stack[0])
    require(len(sig) == 65 and sig[-1] == (0x81 if hashtype == ACP else 1), stack)
    return stack[0], signed['hex']


def admission(rpc, raw, expected_fee):
    result, = rpc('testmempoolaccept', [raw])
    require(result['allowed'], result)
    require(satoshis(result['fees']['base']) == expected_fee, result)
    decoded = rpc('decoderawtransaction', raw)
    require(result['vsize'] == decoded['vsize'] and result['wtxid'] == decoded['hash'], result)
    return decoded


def run_fixture(rpc, coins, recipient, miner_addr, mine_order):
    output_script = bytes.fromhex(rpc('getaddressinfo', recipient, wallet='miner')['scriptPubKey'])
    def frame(order, signatures):
        return transaction(coins, order, output_script, signatures)

    base_order = ('escrow',)
    escrow_sig, base_raw = wallet_signature(rpc, 'escrow', frame(base_order, {}), ACP, 0)
    signatures = {'escrow': escrow_sig}
    require(base_raw == frame(base_order, signatures), 'escrow serialization mismatch')
    base = rpc('decoderawtransaction', base_raw)
    drafts = {}
    control_sig = None
    for donor in ('alice', 'bob'):
        order = ('escrow', donor)
        unsigned = frame(order, {'escrow': escrow_sig})
        sig, raw = wallet_signature(rpc, donor, unsigned, ACP, 1)
        require(raw == frame(order, {'escrow': escrow_sig, donor: sig}), 'wallet changed draft')
        decoded = admission(rpc, raw, VALUE[donor])
        signatures[donor] = sig
        drafts[donor] = {'raw': raw, 'wtxid': decoded['hash'], 'fee_sat': VALUE[donor], 'weight_wu': decoded['weight']}
        if donor == 'alice':
            control_sig, control_raw = wallet_signature(rpc, donor, unsigned, 'ALL', 1)
            admission(rpc, control_raw, VALUE[donor])

    variants = {}
    for first, second in (('alice', 'bob'), ('bob', 'alice')):
        order = ('escrow', first, second)
        raw = frame(order, signatures)
        decoded = admission(rpc, raw, VALUE['alice'] + VALUE['bob'])
        require([v['txinwitness'] for v in decoded['vin']] == [[signatures[n]] for n in order], 'witness drift')
        require(decoded['vout'] == base['vout'], 'recipient or amount changed')
        delta = decoded['weight'] - base['weight']
        require(delta == 462, {'order': order, 'increment_wu': delta})
        variants[first] = {'input_order': list(order), 'raw': raw, 'txid': decoded['txid'], 'wtxid': decoded['hash'], 'weight_wu': decoded['weight'], 'increment_wu': delta, 'r6_headroom_wu': 460 - delta, 'r61_headroom_wu': 462 - delta}
    require(variants['alice']['txid'] != variants['bob']['txid'], 'input-order control')
    control = frame(('escrow', 'alice', 'bob'), dict(signatures, alice=control_sig))
    rejected, = rpc('testmempoolaccept', [control])
    reason = rejected.get('reject-reason', '')
    require(not rejected['allowed'] and 'script' in reason.lower(), rejected)
    chosen = variants[mine_order]
    txid = rpc('sendrawtransaction', chosen['raw'])
    require(txid == chosen['txid'], txid)
    entry = rpc('getmempoolentry', txid)
    require(satoshis(entry['fees']['base']) == 3000 and entry['wtxid'] == chosen['wtxid'], entry)
    block_hash, = rpc('generatetoaddress', 1, miner_addr)
    mined, = [t for t in rpc('getblock', block_hash, 2)['tx'] if t['txid'] == txid]
    require(mined['hash'] == chosen['wtxid'] and mined['weight'] == chosen['weight_wu'], mined['hash'])
    return {'coins': coins, 'base_raw': base_raw, 'base_weight_wu': base['weight'], 'drafts': drafts, 'variants': variants, 'all_control_draft_raw': control_raw, 'all_control_extended_raw': control, 'all_control_reject_reason': reason, 'mined_first_sponsor': mine_order, 'mined_block': block_hash, 'mined_wtxid': mined['hash'], 'mined_fee_sat': satoshis(entry['fees']['base'])}


def measure(rpc):
    network = rpc('getnetworkinfo')
    require(network['version'] // 10000 == 28, network['subversion'])
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    for name in ('miner', *VALUE):
        rpc('createwallet', name)
    def address(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)
    miner_addr = address('miner')
    rpc('generatetoaddress', 101, miner_addr)
    batches = [{name: address(name) for name in VALUE} for _ in range(2)]
    payments = {addr: btc(VALUE[name]) for batch in batches for name, addr in batch.items()}
    funding_txid = rpc('sendmany', '', payments, wallet='miner')
    funding = rpc('decoderawtransaction', rpc('gettransaction', funding_txid, wallet='miner')['hex'])
    by_address = {v['scriptPubKey']['address']: v for v in funding['vout']}
    rpc('generatetoaddress', 1, miner_addr)
    rows = []
    for batch, first in zip(batches, ('alice', 'bob'), strict=True):
        coins = {}
        for name, addr in batch.items():
            v = by_address[addr]
            require(satoshis(v['value']) == VALUE[name] and v['scriptPubKey']['type'] == 'witness_v1_taproot', v)
            coins[name] = (funding_txid, v['n'])
        rows.append(run_fixture(rpc, coins, address('miner'), miner_addr, first))
    return {'status': 'PASS', 'core': network['subversion'], 'funding_hex': funding['hex'] if 'hex' in funding else rpc('gettransaction', funding_txid, wallet='miner')['hex'], 'fixtures': rows, 'scope': 'Core 28 version-3 key-path transactions with confirmed inputs. The escrow signature uses ALL|ANYONECANPAY to fix its output before sponsorship. Measurements cover donor signatures, incremental weight, local mempool admission and mining. The proposed escrow challenge script, depth rule and PQ authorization are outside this fixture.'}


def on_node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-r61-sponsors-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        with open(Path(directory) / 'node.log', 'w+') as log:
            node = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-networkactive=0', '-fallbackfee=0.00010000', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)
            cli = ['bitcoin-cli', *flags, '-rpcclienttimeout=90']
            def rpc(method, *args, wallet=None):
                values = [a if isinstance(a, str) else json.dumps(a) for a in args]
                args_cli = cli + ([] if wallet is None else ['-rpcwallet=' + wallet])
                call = subprocess.run([*args_cli, method, *values], capture_output=True, text=True, timeout=100)
                require(call.returncode == 0, (method, call.stderr.strip()))
                output = call.stdout.strip()
                if output.startswith(('{', '[')):
                    return json.loads(output, parse_float=Decimal)
                return output
            try:
                ready = subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'], capture_output=True, text=True, timeout=40)
                if ready.returncode or node.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(ready.stderr + log.read()[-1800:])
                return measure(rpc)
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


def main():
    result = on_node()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as staged:
        tmp = Path(staged.name)
    try:
        tmp.write_bytes(data)
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'core': result['core'], 'dataset': 'benchmarks/' + DATASET.name, 'dataset_sha256': hashlib.sha256(data).hexdigest(), 'mined': [{'first_sponsor': f['mined_first_sponsor'], 'fee_sat': f['mined_fee_sat'], 'increment_wu': f['variants'][f['mined_first_sponsor']]['increment_wu'], 'wtxid': f['mined_wtxid']} for f in result['fixtures']]}))


if __name__ == '__main__':
    main()
