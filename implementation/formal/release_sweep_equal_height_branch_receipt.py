"""Check a saved sweep fee and receiver admission across sibling regtest blocks."""
import argparse
import base64
import hashlib
import json
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.5.pdf'
PUBLIC_HASH = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HEADING = '== Sweep fee evidence across sibling blocks'
SAT = Decimal(100_000_000)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sats(amount):
    value = Decimal(str(amount)) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for directory in (Path('/opt'), Path('/workspace/sitoshi'), Path('/usr/local')):
        for pattern in ('bitcoin*/bin/', 'bin/', 'tools/bitcoin*/bin/'):
            for candidate in sorted(directory.glob(pattern + name)):
                if candidate.is_file():
                    return str(candidate)
    raise FileNotFoundError(name)


def migration_replay():
    import sys
    script = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True,
                         capture_output=True, text=True, timeout=90)
    decoder = json.JSONDecoder()
    for pos, character in enumerate(run.stdout):
        if character != '[':
            continue
        try:
            rows, _ = decoder.raw_decode(run.stdout[pos:])
        except ValueError:
            continue
        if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
            continue
        observed = {(r.get('wait_blocks'), r.get('bind_every_spend'), r.get('query'), r.get('result'))
                    for r in rows if r.get('key_recovery_delay_blocks') == 0}
        required = {(n, bound, 'different_destination', 'unsat' if bound else 'sat')
                    for n in (2, 6, 12) for bound in (False, True)}
        required.update((n, True, 'committed_destination', 'sat') for n in (2, 6, 12))
        if required <= observed:
            return {'script': script.name, 'expected_results_matched': len(required)}
    raise RuntimeError('external migration replay omitted an expected result')


def fee_proof():
    # The receiver may lose either live UTXO. A cached amount is usable only
    # when its outpoint and output are authenticated against the funding body.
    inputs = z3.Ints('funding_0 funding_1')
    cached = z3.Ints('saved_0 saved_1')
    live = z3.Bools('live_0 live_1')
    output, cap = z3.Ints('output cap')
    solver = z3.Solver()
    solver.add(*(a >= 0 for a in inputs), output >= 0, cap >= 0,
               output <= sum(inputs), *(a == b for a, b in zip(inputs, cached)))
    fee = sum(inputs) - output
    saved_fee = sum(cached) - output
    solver.push()
    solver.add(z3.Or(saved_fee != fee, (saved_fee <= cap) != (fee <= cap)))
    require(solver.check() == z3.unsat, 'cached fee or cap decision changed')
    solver.pop()
    solver.add(saved_fee == cap, cap == 6000, live[0] == False, live[1] == True)
    require(solver.check() == z3.sat, 'spent-input control unexpectedly impossible')
    return {'fee_or_cap_disagreement': 'unsat', 'exact_cap_with_spent_input': 'sat',
            'scope': 'Authenticated amounts and fixed outputs. Core measures branch admission.'}


def run_core(datadir):
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with socket.socket() as reservation:
        reservation.bind(('127.0.0.1', 0))
        port = reservation.getsockname()[1]
    options = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    def rpc(method, *arguments, wait=False):
        args = [a if isinstance(a, str) else json.dumps(a) for a in arguments]
        command = [cli, *options, '-rpcclienttimeout=45']
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=40'])
        reply = subprocess.run([*command, method, *args], check=True, text=True,
                               stdout=subprocess.PIPE, timeout=60).stdout.strip()
        try:
            return json.loads(reply, parse_float=Decimal)
        except ValueError:
            return reply

    with (datadir / 'daemon.log').open('w') as log:
        node = subprocess.Popen([daemon, *options, '-listen=0', '-connect=0', '-dnsseed=0',
                                 '-fallbackfee=0.0002', '-printtoconsole=1'], stdout=log, stderr=log)
        try:
            network = rpc('getnetworkinfo', wait=True)
            require(network['version'] // 10000 == 28, 'Bitcoin Core 28 required')
            rpc('createwallet', 'branch-receipt')
            def address():
                return rpc('getnewaddress', '', 'bech32m')
            miner = address()
            rpc('generatetoaddress', 101, miner)
            destinations = [address(), address()]
            funding_id = rpc('sendmany', '', {a: '0.01000000' for a in destinations})
            common_tip = rpc('generatetoaddress', 1, miner)[0]
            body = rpc('getrawtransaction', funding_id, True, common_tip)
            require(body['txid'] == funding_id, 'funding transaction identity')
            outputs = [next(o for o in body['vout'] if o['scriptPubKey'].get('address') == a)
                       for a in destinations]
            coins = [{'txid': funding_id, 'vout': o['n'], 'sequence': 4294967293} for o in outputs]
            payment = address()
            original = rpc('createrawtransaction', coins[:1], [{payment: '0.00999000'}])
            signed_original = rpc('signrawtransactionwithwallet', original)
            require(signed_original['complete'], 'incomplete original')
            unsigned = rpc('createpsbt', coins, [{payment: '0.01994000'}])
            saved = rpc('walletprocesspsbt', unsigned, False)['psbt']
            processed = rpc('walletprocesspsbt', saved)
            final = rpc('finalizepsbt', processed['psbt'])
            require(final['complete'], 'incomplete replacement')
            raw = final['hex']
            signed = rpc('decoderawtransaction', raw)

            def saved_fee():
                record = rpc('decodepsbt', saved)
                require(record['tx']['txid'] == signed['txid'], 'saved transaction differs from signed spend')
                require(len(record['inputs']) == len(signed['vin']) == len(outputs), 'input count')
                total = 0
                for vin, entry, funded in zip(signed['vin'], record['inputs'], outputs):
                    witness = entry['witness_utxo']
                    require((vin['txid'], vin['vout']) == (body['txid'], funded['n']), 'outpoint mismatch')
                    require(witness['scriptPubKey']['hex'] == funded['scriptPubKey']['hex'] and
                            sats(witness['amount']) == sats(funded['value']), 'saved prevout mismatch')
                    total += sats(witness['amount'])
                return total - sum(sats(o['value']) for o in signed['vout'])

            original_id = rpc('sendrawtransaction', signed_original['hex'])
            first = rpc('generatetoaddress', 1, miner)[0]
            def observe(tip, original_mined):
                require(rpc('getbestblockhash') == tip, 'wrong active tip')
                block = rpc('getblock', tip, 1)
                require(block['previousblockhash'] == common_tip and
                        (original_id in block['tx']) == original_mined, 'unexpected branch contents')
                available = [bool(rpc('gettxout', c['txid'], c['vout'], False)) for c in coins]
                probe = rpc('testmempoolaccept', [raw])[0]
                reason = probe.get('reject-reason')
                fee = saved_fee()
                require(fee == 6000 and available == [not original_mined, True], 'fee or chain UTXO mismatch')
                require(probe['txid'] == signed['txid'] and probe['allowed'] == (not original_mined),
                        'unexpected receiver admission')
                if original_mined:
                    require(reason == 'missing-inputs', 'unexpected rejection reason: ' + str(reason))
                else:
                    require(sats(probe['fees']['base']) == fee, 'Core and saved fee differ')
                return {'tip': tip, 'height': block['height'], 'chain_unspent': available,
                        'saved_fee_sat': fee, 'allowed': probe['allowed'], 'reject_reason': reason}

            rows = [observe(first, True)]
            rpc('invalidateblock', first)
            require(rpc('getbestblockhash') == common_tip, 'first disconnection failed')
            sibling = rpc('generateblock', miner, [])['hash']
            require(first != sibling, 'sibling block identity')
            rows.append(observe(sibling, False))
            rpc('invalidateblock', sibling)
            rpc('reconsiderblock', first)
            rows.append(observe(first, True))
            require(len({r['height'] for r in rows}) == 1 and rows[0] == rows[2], 'branch replay mismatch')
            return {'core': network['subversion'], 'signed_txid': signed['txid'],
                    'signed_bytes_sha256': digest(bytes.fromhex(raw)),
                    'saved_psbt_sha256': digest(base64.b64decode(saved, validate=True)), 'branches': rows}
        finally:
            if node.poll() is None:
                try:
                    rpc('stop')
                finally:
                    try:
                        node.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


def archive(tempdir, rows, update):
    fee = rows[0]['saved_fee_sat']
    note = (HEADING + '\n\nA saved PSBT and the confirmed funding transaction established a fee of '
            + f'{fee:,} sat for one signed two-input replacement. Bitcoin Core 28 reported '
            + '“missing-inputs” on the branch that confirmed the original sweep. At the same height, '
            + 'a sibling block left both inputs unspent and Core admitted the same bytes in its mempool test. '
            + 'Restoring the first block restored the refusal. A wallet can retain the verified fee across '
            + 'this branch change. It must check spendability against the receiving node’s current chain.\n')
    before = DRAFT.read_bytes()
    source = before.decode('utf-8').replace('\r\n', '\n')
    if HEADING in source:
        require(source.count(HEADING) == 1 and note in source, 'existing archive section differs')
        return 'already present'
    if not update:
        return 'verification only'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='branch-receipt-', suffix='.typ', delete=False) as f:
        staged = Path(f.name)
        newline = b'\r\n' if b'\r\n' in before else b'\n'
        f.write(before + newline * 2 + note.encode('utf-8').replace(b'\n', newline))
    try:
        pdf = tempdir / 'draft-check.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True, timeout=120)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'private draft compilation failed')
        require(DRAFT.read_bytes() == before, 'working draft changed during compile')
        require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'published v0.5 checksum changed')
        staged.chmod(DRAFT.stat().st_mode & 0o777)
        staged.replace(DRAFT)
        return 'updated'
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'published v0.5 checksum mismatch')
    migration = migration_replay()
    proof = fee_proof()
    with tempfile.TemporaryDirectory(prefix='sitoshi-branch-receipt-') as path:
        scratch = Path(path)
        core = run_core(scratch)
        draft = archive(scratch, core['branches'], args.update_draft)
    print(json.dumps({'result': 'PASS', 'migration': migration, 'sit_bip_0102': proof,
                      **core, 'draft': draft, 'public_v05_sha256': PUBLIC_HASH,
                      'scope': 'One Core 28 receiver on regtest. Admission sampled at each active tip.'}))


if __name__ == '__main__':
    main()
