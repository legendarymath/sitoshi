"""Replay the confirmation-age gate for an already enrolled witness publication.

Run with Python 3, bitcoind and bitcoin-cli. Uses a private disposable regtest.
The witness script and marker below are test fixtures. They allow Core to carry
and retrieve an ordered list without importing the proposed 0412 recovery rule.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


LOW = 144
HIGH = 2016
VERIFY = 'python3 implementation/crypto/dormant_ladder_reconfirmed_opening_window.py'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def vector_size(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture vector length out of range')


def binary(env_name, name):
    value = os.environ.get(env_name) or shutil.which(name)
    if not value:
        raise RuntimeError(f'{name} is required; set {env_name} to its executable')
    return value


def checked_readback(tx, enrolled_txid, enrolled_wtxid, rungs, script, marker):
    require(tx['txid'] == enrolled_txid, 'publication txid mismatch')
    require(tx['hash'] == enrolled_wtxid, 'publication wtxid mismatch')
    require(len(tx['vin']) == 1, 'unexpected publication input count')
    witness = tx['vin'][0]['txinwitness']
    require(witness == [r.hex() for r in rungs] + [script.hex()], 'ordered witness mismatch')
    outputs = [v['scriptPubKey']['hex'] for v in tx['vout']]
    require(outputs.count(marker.hex()) == 1, 'publication marker mismatch')


def next_block_gate(rpc, block, enrolled_txid, enrolled_wtxid, rungs, script, marker):
    # Explicit block lookup works without txindex and can also return an orphan.
    tx = rpc('getrawtransaction', enrolled_txid, True, block)
    require(tx['blockhash'] == block, 'node returned a different containing block')
    if tx['in_active_chain'] is False:
        return {'state': 'disconnected', 'eligible_rungs': 0}
    require(tx['in_active_chain'] is True, 'active-chain membership unavailable')
    checked_readback(tx, enrolled_txid, enrolled_wtxid, rungs, script, marker)
    # At tip T, a publication at H has T-H+1 confirmations. An opening in
    # the next block has age (T+1)-H, so the same integer applies directly.
    age = tx['confirmations']
    require(isinstance(age, int) and age > 0, 'missing active confirmation count')
    state = 'immature' if age < LOW else 'expired' if age > HIGH else 'in_window'
    return {'state': state, 'candidate_age': age,
            'eligible_rungs': len(rungs) if state == 'in_window' else 0}


def run(rpc):
    rpc('createwallet', 'surveyor')
    wallet = lambda method, *args: rpc(method, *args, wallet=True)
    miner = wallet('getnewaddress', '', 'bech32')
    replacement_miner = wallet('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', 101, miner)
    rungs = [digest(b'0412 reorg fixture rung ' + bytes([i])) for i in range(9)]
    # Each digest is a separate standard-size witness item. The final script
    # consumes from the top of the stack and checks every item in reverse order.
    script = b''.join(b'\xa8\x20' + digest(r) + b'\x88' for r in reversed(rungs)) + b'\x51'
    program = b'\x00\x20' + digest(script)
    address = rpc('decodescript', script.hex())['segwit']['address']
    funding = wallet('sendtoaddress', address, '0.01000000')
    funding_block = rpc('generatetoaddress', 1, miner)[0]
    funded = rpc('getrawtransaction', funding, True, funding_block)
    matches = [o['n'] for o in funded['vout'] if o['scriptPubKey']['hex'] == program.hex()]
    require(len(matches) == 1, 'expected one funded P2WSH output')
    root = digest(b'Surveyor fixture only\x00' + b''.join(rungs))
    marker = b'\x6a\x20' + root
    change = wallet('getnewaddress', '', 'bech32')
    base = bytes.fromhex(rpc('createrawtransaction', [{'txid': funding, 'vout': matches[0]}],
                             [{'data': root.hex()}, {change: '0.00999000'}]))
    items = rungs + [script]
    witness = vector_size(len(items)) + b''.join(vector_size(len(x)) + x for x in items)
    raw = (base[:4] + b'\x00\x01' + base[4:-4] + witness + base[-4:]).hex()
    decoded = rpc('decoderawtransaction', raw)
    txid, wtxid = decoded['txid'], decoded['hash']
    require(rpc('sendrawtransaction', raw) == txid, 'publication relay mismatch')
    old = rpc('generateblock', miner, [txid])['hash']
    old_height = rpc('getblockheader', old)['height']
    gate = lambda block: next_block_gate(rpc, block, txid, wtxid, rungs, script, marker)
    require(gate(old) == {'state': 'immature', 'candidate_age': 1, 'eligible_rungs': 0},
            'first inclusion did not start at next-block age one')
    require(wallet('gettransaction', txid)['blockhash'] == old, 'wallet missed original inclusion')
    rpc('invalidateblock', old)
    rpc('generateblock', replacement_miner, [])
    require(gate(old)['state'] == 'disconnected', 'orphan receipt still active at same height')
    rpc('generateblock', replacement_miner, [])
    new = rpc('generateblock', replacement_miner, [raw])['hash']
    rpc('reconsiderblock', old)
    require(rpc('getbestblockhash') == new, 'expected longer replacement chain')
    new_height = rpc('getblockheader', new)['height']
    require(new_height == old_height + 2, 'fixture inclusion-height difference')
    require(gate(old) == {'state': 'disconnected', 'eligible_rungs': 0}, 'orphan receipt revived')
    # The wallet owns the publication's change output. This is the locator
    # assumption that allows gettransaction to supply the replacement block.
    located = wallet('gettransaction', txid)['blockhash']
    require(located == new, 'wallet failed to locate reconfirmed publication')
    require(rpc('getrawtransaction', txid, False, old) == raw and
            rpc('getrawtransaction', txid, False, located) == raw, 'publication bytes changed')
    require(gate(located)['candidate_age'] == 1, 'reconfirmation did not restart age')
    rows = []
    for age, expected_state, expected_rungs in [(143, 'immature', 0), (144, 'in_window', 9),
                                                (2015, 'in_window', 9), (2016, 'in_window', 9),
                                                (2017, 'expired', 0)]:
        target_tip = new_height + age - 1
        count = target_tip - rpc('getblockcount')
        require(count > 0, 'test heights must increase')
        rpc('generatetoaddress', count, replacement_miner)
        observed = gate(located)
        require(observed == {'state': expected_state, 'candidate_age': age,
                             'eligible_rungs': expected_rungs}, f'opening boundary mismatch at {age}')
        candidate = rpc('getblockcount') + 1
        require(candidate == target_tip + 1, 'independent candidate height mismatch')
        cached_age = candidate - old_height
        rows.append(dict(observed, candidate_height=candidate, stale_age=cached_age,
                         stale_height_would_admit=LOW <= cached_age <= HIGH))
    require([r['candidate_age'] for r in rows if r['stale_height_would_admit'] !=
             (r['state'] == 'in_window')] == [143, 2015, 2016], 'stale-height control failed')
    return {'result': 'PASS', 'schema': 'sitoshi/0412-reconfirmed-opening-window/1',
            'core_version': rpc('getnetworkinfo')['version'], 'txid': txid, 'wtxid': wtxid,
            'original_block': old, 'original_height': old_height, 'replacement_block': located,
            'replacement_height': new_height, 'rungs': len(rungs), 'publication_wire_B': len(raw)//2,
            'orphan_receipt_after_reconsider': gate(old), 'rows': rows, 'verify_cmd': VERIFY,
            'source_sha256': digest(Path(__file__).read_bytes()).hex(),
            'scope': 'Full node with both blocks available, txindex disabled and wallet-owned change. The wallet already tracks the transaction. An isolated node supplies the active chain at each sample. Eligibility counts cover only the inclusive next-block age gate. The synthetic P2WSH script and marker do not implement sponsor signatures, CR-F opening validation, or DR-1 exposure lookup. Pruned restoration and discovery without a wallet locator remain open.'}


def main():
    daemon = binary('BITCOIND', 'bitcoind')
    cli = binary('BITCOIN_CLI', 'bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='surveyor-0412-') as data:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={data}', f'-rpcport={port}']
        process = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0',
                                    '-discover=0', '-dnsseed=0', '-txindex=0', '-printtoconsole=0',
                                    '-fallbackfee=0.0002'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=False):
            command = [cli, *common, '-rpcclienttimeout=180']
            if wallet:
                command.append('-rpcwallet=surveyor')
            command.extend([method, *[x if isinstance(x, str) else json.dumps(x) for x in args]])
            call = subprocess.run(command, text=True, capture_output=True, timeout=190)
            if call.returncode:
                raise RuntimeError(f'{method}: {call.stderr.strip()}')
            value = call.stdout.strip()
            # CLI emits unquoted hashes, addresses and raw wire hex. Decode
            # structured results and integer RPCs only where their type is known.
            if value.startswith(('{', '[')) or method == 'getblockcount':
                return json.loads(value)
            return value

        try:
            subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=45', 'getblockcount'],
                           check=True, capture_output=True, timeout=50)
            report = run(rpc)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
