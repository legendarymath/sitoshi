"""Measure one-hop relay of sponsored v3 packages between two stock Core 28 nodes."""

import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import ExitStack
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_sponsor_peer_relay.json'
VERIFY = 'python3 implementation/regtest/sweep_sponsor_peer_relay.py'
WINDOW = 60
SAT = Decimal(100_000_000)
PAYMENT = 50_000
SPONSOR_INPUT = 10_000
PACKAGE_FEE = 4_000
LOCAL = build_opener(ProxyHandler({}))


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(satoshis):
    return format(Decimal(satoshis) / SAT, '.8f')


def sats(value):
    exact = Decimal(str(value)) * SAT
    check(exact == exact.to_integral_value(), 'fractional satoshi in RPC result')
    return int(exact)


def binary():
    configured = os.environ.get('BITCOIND')
    if configured:
        return configured
    found = shutil.which('bitcoind')
    if found:
        return found
    for base in (Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt')):
        for pattern in ('bin/bitcoind', 'bitcoin*/bin/bitcoind'):
            for path in sorted(base.glob(pattern)):
                if os.access(path, os.X_OK):
                    return str(path)
    raise RuntimeError('Set BITCOIND to the Bitcoin Core 28 daemon')


def ports(count):
    with ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(count)]
        for sock in sockets:
            sock.bind(('127.0.0.1', 0))
        return [sock.getsockname()[1] for sock in sockets]


def until(predicate, message, timeout=45):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        if predicate():
            return
        time.sleep(0.1)
    raise RuntimeError(message)


class Node:
    def __init__(self, executable, datadir, rpc_port, peer_port, cleanup):
        datadir.mkdir()
        self.url = f'http://127.0.0.1:{rpc_port}'
        self.cookie = datadir / 'regtest/.cookie'
        self.peer_port = peer_port
        log_path = datadir / 'startup.log'
        log = cleanup.enter_context(log_path.open('wb'))
        args = [executable, '-regtest', f'-datadir={datadir}', f'-rpcport={rpc_port}',
                f'-port={peer_port}', f'-bind=127.0.0.1:{peer_port}', '-listen=1',
                '-listenonion=0', '-discover=0', '-dnsseed=0', '-fixedseeds=0',
                '-acceptnonstdtxn=0', '-fallbackfee=0.00002000', '-printtoconsole=1']
        self.process = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        cleanup.callback(self.close)

        def ready():
            if self.process.poll() is not None:
                raise RuntimeError(log_path.read_text(errors='replace')[-1600:])
            try:
                self.rpc('getblockcount')
                return True
            except (OSError, RuntimeError):
                return False

        until(ready, 'Core failed to become RPC-ready')

    def rpc(self, method, *params, wallet=None):
        url = self.url if wallet is None else self.url + '/wallet/' + wallet
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'id': 1, 'method': method, 'params': list(params)}).encode()
        req = Request(url, data=body, headers={'Authorization': 'Basic ' + auth,
                                              'Content-Type': 'application/json'})
        try:
            with LOCAL.open(req, timeout=30) as response:
                reply = json.load(response)
        except HTTPError as err:
            raise RuntimeError(f'{method}: {err.read().decode(errors="replace")}') from err
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def peer_ready(node):
    peers = node.rpc('getpeerinfo')
    return len(peers) == 1 and peers[0].get('version', 0) > 0 and peers[0].get('relaytxes')


def address(node, wallet):
    return node.rpc('getnewaddress', '', 'bech32m', wallet=wallet)


def find_output(tx, destination):
    matches = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == destination]
    check(len(matches) == 1, 'expected one distinct destination output')
    return matches[0]


def unsigned_v3(node, inputs, outputs):
    wire = node.rpc('createrawtransaction', inputs, outputs, 0, True)
    return (3).to_bytes(4, 'little').hex() + wire[8:]


def prepare(node, funding, addresses, parent_fee):
    sweep, sponsor, recipient, anchor, refund = addresses
    inputs = []
    for addr, value in ((sweep, PAYMENT), (sponsor, SPONSOR_INPUT)):
        out = find_output(funding, addr)
        check(sats(out['value']) == value, 'wrong confirmed funding amount')
        inputs.append({'txid': funding['txid'], 'vout': out['n']})
    parent = unsigned_v3(node, inputs, [{recipient: btc(PAYMENT)},
                                         {anchor: btc(SPONSOR_INPUT - parent_fee)}])
    first = node.rpc('signrawtransactionwithwallet', parent, wallet='sweep')
    check(not first['complete'], 'sponsor input must require its own wallet')
    signed = node.rpc('signrawtransactionwithwallet', first['hex'], wallet='sponsor')
    check(signed['complete'], 'parent missing signature')
    parent_tx = node.rpc('decoderawtransaction', signed['hex'])
    anchor_out = find_output(parent_tx, anchor)
    prev = {'txid': parent_tx['txid'], 'vout': anchor_out['n']}
    child = unsigned_v3(node, [prev], [{refund: btc(SPONSOR_INPUT - PACKAGE_FEE)}])
    witness_utxo = dict(prev, scriptPubKey=anchor_out['scriptPubKey']['hex'],
                        amount=btc(SPONSOR_INPUT - parent_fee))
    second = node.rpc('signrawtransactionwithwallet', child, [witness_utxo], wallet='sponsor')
    check(second['complete'], 'child missing signature')
    child_tx = node.rpc('decoderawtransaction', second['hex'])
    check(parent_tx['version'] == child_tx['version'] == 3, 'wrong version')
    payment = find_output(parent_tx, recipient)
    check(sats(payment['value']) == PAYMENT, 'recipient amount changed')
    check(sats(anchor_out['value']) - sats(find_output(child_tx, refund)['value']) == PACKAGE_FEE - parent_fee,
          'child fee mismatch')
    receipt = {'parent_fee_sat': parent_fee, 'child_fee_sat': PACKAGE_FEE - parent_fee,
               'recipient_sat': PAYMENT, 'recipient_vout': payment['n'], 'funding_inputs': inputs}
    for role, tx in (('parent', parent_tx), ('child', child_tx)):
        receipt[role] = {k: tx[k] for k in ('txid', 'hash', 'weight', 'vsize', 'version')}
        receipt[role]['wtxid'] = receipt[role].pop('hash')
    return [signed['hex'], second['hex']], receipt


def observe(miner, rows, starts, deadline):
    seen = {name: {} for name in rows}
    polls = 0
    while True:
        pool = set(miner.rpc('getrawmempool'))
        now = time.monotonic()
        polls += 1
        for name, row in rows.items():
            for role in ('parent', 'child'):
                if role not in seen[name] and row[role]['txid'] in pool:
                    seen[name][role] = round(1000 * (now - starts[name]), 3)
        if all(len(parts) == 2 for parts in seen.values()) or now >= deadline:
            break
        time.sleep(0.2)
    for name, row in rows.items():
        row['peer_first_observed_ms_from_submit_call'] = seen[name]
        row['peer_observation_elapsed_ms'] = round(1000 * (now - starts[name]), 3)
        row['peer_final_poll'] = [r for r in ('parent', 'child') if row[r]['txid'] in pool]
    return polls


def selected(row, ordered_txids):
    roles = {row[r]['txid']: r for r in ('parent', 'child')}
    return [roles[txid] for txid in ordered_txids if txid in roles]


def trial(origin, miner):
    versions = [n.rpc('getnetworkinfo')['version'] for n in (origin, miner)]
    check(all(280000 <= v < 290000 for v in versions), 'requires Bitcoin Core 28.x')
    origin.rpc('addnode', f'127.0.0.1:{miner.peer_port}', 'onetry')
    until(lambda: peer_ready(origin) and peer_ready(miner), 'one tx-relaying peer required')
    peer_ids = [n.rpc('getpeerinfo')[0]['id'] for n in (origin, miner)]
    for wallet in ('funder', 'sweep', 'sponsor'):
        origin.rpc('createwallet', wallet)
    payout = address(origin, 'funder')
    origin.rpc('generatetoaddress', 101, payout)
    fees = {'paid_control': 2000, 'zero_parent': 0}
    addresses = {name: [address(origin, w) for w in ('sweep', 'sponsor', 'funder', 'sponsor', 'sponsor')]
                 for name in fees}
    outputs = {}
    for sweep, sponsor, *_ in addresses.values():
        outputs[sweep] = btc(PAYMENT)
        outputs[sponsor] = btc(SPONSOR_INPUT)
    funding_id = origin.rpc('sendmany', '', outputs, wallet='funder')
    tip = origin.rpc('generatetoaddress', 1, payout)[0]
    until(lambda: miner.rpc('getbestblockhash') == tip and
          not miner.rpc('getblockchaininfo')['initialblockdownload'], 'isolated miner did not sync')
    funding = miner.rpc('getrawtransaction', funding_id, True, tip)
    wires, rows = {}, {}
    policies = []
    for node in (origin, miner):
        info = node.rpc('getmempoolinfo')
        policies.append({k: info[k] for k in ('minrelaytxfee', 'mempoolminfee', 'maxmempool')})
        check(not node.rpc('getrawmempool'), 'expected clean confirmed funding baseline')
    for name, fee in fees.items():
        wires[name], row = prepare(origin, funding, addresses[name], fee)
        decision = origin.rpc('testmempoolaccept', [wires[name][0]])[0]
        row['origin_standalone'] = {k: decision[k] for k in ('allowed', 'reject-reason') if k in decision}
        check(decision['allowed'] == bool(fee), f'{name}: unexpected standalone policy')
        rows[name] = row
    starts = {}
    for name, wire in wires.items():
        starts[name] = time.monotonic()
        submit = origin.rpc('submitpackage', wire)
        check(submit['package_msg'] == 'success', f'{name}: {submit}')
        for role in ('parent', 'child'):
            entry = origin.rpc('getmempoolentry', rows[name][role]['txid'])
            check(sats(entry['fees']['base']) == rows[name][role + '_fee_sat'], 'origin fee mismatch')
            rows[name][role]['origin_fee_sat'] = sats(entry['fees']['base'])
    polls = observe(miner, rows, starts, max(starts.values()) + WINDOW)
    template = miner.rpc('getblocktemplate', {'rules': ['segwit']})
    check(template['previousblockhash'] == tip, 'unexpected tip at template construction')
    template_ids = [t['txid'] for t in template['transactions']]
    blockhash = miner.rpc('generatetoaddress', 1, payout)[0]
    block = miner.rpc('getblock', blockhash, 2)
    check(block['previousblockhash'] == tip, 'unexpected mining parent')
    confirmed = {tx['txid']: tx for tx in block['tx']}
    for name, row in rows.items():
        row['peer_template'] = selected(row, template_ids)
        row['peer_block'] = selected(row, confirmed)
        check('child' not in row['peer_block'] or row['peer_block'] == ['parent', 'child'],
              'missing or unordered mined parent')
        for role in row['peer_block']:
            tx = confirmed[row[role]['txid']]
            row[role]['mined_fee_sat'] = sats(tx['fee'])
            check(row[role]['mined_fee_sat'] == row[role + '_fee_sat'], 'mined fee mismatch')
        if 'parent' in row['peer_block']:
            coin = miner.rpc('gettxout', row['parent']['txid'], row['recipient_vout'], False)
            check(coin is not None and sats(coin['value']) == PAYMENT, 'recipient UTXO mismatch')
    control = rows['paid_control']
    for stage in ('peer_final_poll', 'peer_template', 'peer_block'):
        check(control[stage] == ['parent', 'child'], f'paid relay control failed at {stage}: {control}')
    until(lambda: origin.rpc('getbestblockhash') == blockhash, 'origin did not receive peer block')
    for node, peer_id in zip((origin, miner), peer_ids):
        check(peer_ready(node) and node.rpc('getpeerinfo')[0]['id'] == peer_id, 'peer connection changed')
    return {'schema': 'sitoshi/sweep-sponsor-peer-relay/1', 'verify_cmd': VERIFY,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'run_utc': datetime.now(timezone.utc).isoformat(), 'core_versions_origin_miner': versions,
            'mempool_policy_origin_miner': policies, 'funding_block': tip, 'miner_block': blockhash,
            'peer_poll_count': polls, 'peer_window_seconds': WINDOW, 'trials': rows,
            'scope': 'One loopback peer connection with standardness enforced and two independent v3 packages. Each parent spends a sweep deposit and a confirmed sponsor input. Each child spends sponsor change. Observation times include RPC and polling. A missing observation is bounded by the recorded window. This fixture exercises Taproot signatures and Core relay. Frozen R7 ML-DSA settlement and signer rollback clearance are separate gates.'}


def main():
    executable = binary()
    with tempfile.TemporaryDirectory(prefix='sitoshi-sponsor-peer-') as work, ExitStack() as cleanup:
        a, b, c, d = ports(4)
        origin = Node(executable, Path(work) / 'origin', a, b, cleanup)
        miner = Node(executable, Path(work) / 'miner', c, d, cleanup)
        result = trial(origin, miner)
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        staged = Path(out.name)
    try:
        staged.write_bytes(payload)
        check(json.loads(staged.read_bytes()) == result, 'dataset round trip failed')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'trials': {k: {s: v[s] for s in ('origin_standalone', 'peer_final_poll',
                                                       'peer_template', 'peer_block')}
                                 for k, v in result['trials'].items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
