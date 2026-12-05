"""Replay the frozen Device8 on confirmed regtest inputs and its mined ML-DSA witness."""
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

from sweep_signature_release_branch_receipts import Core

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'specs' / 'drafts'))
import sit_bip_0103_v04_r8_freeze as freeze

R8 = freeze.R8
S = R8.S
DATA = ROOT / 'benchmarks' / 'sweep_r8_device_mined_receipt.json'
VERIFY = 'python3 implementation/regtest/sweep_r8_device_mined_receipt.py'
SAT = 100_000_000
DEPOSIT = 1_000_000


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def point(txid, vout):
    return bytes.fromhex(txid)[::-1] + vout.to_bytes(4, 'little')


def coins(decoded):
    return tuple((int(o['value'] * SAT), bytes.fromhex(o['scriptPubKey']['hex'])) for o in decoded['vout'])


def confirmed(core, block, txid):
    """Reconstruct the signer's stripped input from a block-qualified Core lookup."""
    d = core.rpc('getrawtransaction', txid, True, block)
    assert d['in_active_chain'] and d['blockhash'] == block and d['txid'] == txid
    assert all(i['scriptSig']['hex'] == '' for i in d['vin']), 'R8 requires empty scriptSig'
    t = S.Tx(tuple(point(i['txid'], i['vout']) for i in d['vin']), tuple(i['sequence'] for i in d['vin']), coins(d), d['version'], d['locktime'])
    assert R8.txid(t)[::-1].hex() == txid, 'stripped bytes disagree with Core txid'
    raw = bytes.fromhex(d['hex'])
    assert R8.R3.sha256d(raw)[::-1].hex() == d['hash'], 'wire bytes disagree with Core wtxid'
    return t, d


def mine_exact(core, miner, raw):
    block = core.rpc('generateblock', miner, [raw.hex()])['hash']
    ids = core.rpc('getblock', block, 1)['tx']
    assert len(ids) == 2, 'fee attribution requires exactly one non-coinbase transaction'
    t, d = confirmed(core, block, ids[1])
    assert bytes.fromhex(d['hex']) == raw, 'different witness mined'
    return t, d


def wallet_mine(core, miner, t):
    signed = core.rpc('signrawtransactionwithwallet', t.stripped().hex(), wallet=True)
    assert signed['complete'], signed.get('errors')
    mined, d = mine_exact(core, miner, bytes.fromhex(signed['hex']))
    assert mined == t, 'wallet changed the unsigned transaction'
    return mined, d


def record(t, d):
    return {'blockhash': d['blockhash'], 'txid': d['txid'], 'wtxid': d['hash'], 'stripped_hex': t.stripped().hex(), 'wire_hex': d['hex']}


def refusal(device, reason, action):
    before = (device.signatures, device.sealed())
    try:
        action()
    except R8.Refused as exc:
        assert str(exc) == reason, (str(exc), reason)
        assert (device.signatures, device.sealed()) == before, 'refusal changed signer state'
        return {'reason': str(exc), 'new_signatures': device.signatures - before[0]}
    raise AssertionError('expected refusal: ' + reason)


def make_funding(core, miner, miner_script, device_scripts):
    blocks = core.rpc('generatetoaddress', 102, miner)
    parents, rows = [], []
    for block in blocks[:2]:
        cb = core.rpc('getblock', block, 2)['tx'][0]
        vout, = [i for i, (_, spk) in enumerate(coins(cb)) if spk == miner_script]
        value, _ = coins(cb)[vout]
        # Two separate confirmed transactions give S22 two actual parent bodies.
        t = R8.stx([point(cb['txid'], vout)], [(600_000, miner_script), (value - 601_000, miner_script)])
        p, d = wallet_mine(core, miner, t)
        parents.append(p)
        rows.append(record(p, d))
    root_script, other_script = device_scripts
    funding = R8.stx([R8.pt(p, 0) for p in parents], [(DEPOSIT, root_script), (199_000, other_script)])
    funding, d = wallet_mine(core, miner, funding)
    bodies = {R8.txid(p): p.stripped() for p in parents}
    assert len(bodies) == len(funding.points) == 2
    return funding, bodies, rows, record(funding, d)


def trial(core, signer, pk, source_hash):
    core.rpc('createwallet', 'receipt')
    miner = core.rpc('getnewaddress', '', 'bech32', wallet=True)
    miner_script = bytes.fromhex(core.rpc('getaddressinfo', miner, wallet=True)['scriptPubKey'])
    device = R8.Device8(signer=signer, pk=pk)
    tree = R8.ACCOUNTS[0]

    def script(i):
        return S.script(device.kh, R8.salt(tree, i))

    f, parents, parent_rows, funding_row = make_funding(core, miner, miner_script, (script(0), script(1)))
    tid = R8.txid(f)
    bodies = {tid: f.stripped()}
    device.enroll([(tid, 1)], bodies, parents, {script(101)})
    earlier = device.sealed()
    assert earlier != R8.BLANK
    incomplete = dict(parents)
    del incomplete[f.points[1][:32]]
    missing = refusal(device, 'missing funding parent', lambda: device.enroll([(tid, 0)], bodies, incomplete, {script(100)}))
    pin = device.enroll([(tid, 0)], bodies, parents, {script(100)})
    assert device.sealed() != earlier
    prev = R8.pt(f, 0)
    records = (R8.salt(tree, 0),)

    def spend(fee):
        return R8.stx([prev], [(DEPOSIT - fee, script(100))])

    assert R8.CAP == 10_280
    over = refusal(device, 'lineage fee cap', lambda: device.sign_with_receipt(pin, spend(R8.CAP + 1), {}, records))
    t = spend(R8.CAP)
    w, review, receipt = device.sign_with_receipt(pin, t, {}, records)
    assert review == {'fee': R8.CAP, 'remaining': 0}
    assert receipt[:8] == bytes(8) and len(receipt) == 8 + S.SIG_BYTES
    assert R8.R3.VERIFIER.verify(R8.R3.message(pin, R8.txid(t), 0), receipt[8:], pk)
    utxos = {prev: f.outputs[0]}
    assert R8.consensus(t, utxos, w) == 'accept'
    base = t.stripped()
    full = base[:4] + bytes([0, 1]) + base[4:-4] + b''.join(S.stack(items) for items in w) + base[-4:]
    mined, d = mine_exact(core, miner, full)
    mined_witness = tuple(tuple(bytes.fromhex(x) for x in i['txinwitness']) for i in d['vin'])
    assert mined == t and mined_witness == w
    assert R8.consensus(mined, utxos, mined_witness) == 'accept'
    assert mined_witness[0][0] == pk and mined_witness[0][2] == records[0]
    fee = core.rpc('getblockstats', d['blockhash'], ['totalfee'])['totalfee']
    assert fee == review['fee'] == f.outputs[0][0] - mined.outputs[0][0]
    assert d['weight'] == S.wire_cost(mined, mined_witness)[1]
    assert core.rpc('gettxout', funding_row['txid'], 0, False) is None
    change = core.rpc('gettxout', d['txid'], 0, False)
    assert int(change['value'] * SAT) == DEPOSIT - fee and change['scriptPubKey']['hex'] == script(100).hex()

    def check_change(dev):
        mt = R8.txid(mined)
        return refusal(dev, 'self-funded deposit', lambda: dev.enroll([(mt, 0)], {mt: mined.stripped()}, bodies, {script(102)}))

    states = {'current': check_change(device)}
    secret = signer.export_secret_key()
    for name, sealed in [('earlier_enrollment', earlier), ('empty_store', R8.BLANK)]:
        restored = R8.Device8.restore(secret, pk, sealed)
        try:
            assert restored.sealed() == sealed
            states[name] = check_change(restored)
        finally:
            restored.signer.free()
    return {'schema': 'sitoshi/r8-device-mined-receipt/1', 'verify_cmd': VERIFY, 'r8_source_sha256': source_hash, 'core_version': core.rpc('getnetworkinfo')['version'], 'algorithm': S.ALG, 'parents': parent_rows, 'funding': funding_row, 'deposit_vout': 0, 'sweep': record(mined, d), 'pin_digest_hex': pin.digest().hex(), 'allowance_receipt_hex': receipt.hex(), 'signer_review': review, 'mined_fee_sat': fee, 'mined_weight_wu': d['weight'], 'mined_witness_validator': 'accept', 'missing_second_parent': missing, 'one_sat_over_cap': over, 'change_enrollment': states, 'scope': 'One host ML-DSA Device8 using frozen account fixtures. Core mined the draft witness-v16 transaction by explicit block construction. The proposal validator verified the recovered witness. Restore uses the exported software key and the specified sealed state.'}


def main():
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    source_hash = sha(freeze.R8_PATH.read_bytes())
    assert source_hash == freeze.R8_TURN485_SHA, 'frozen signer source mismatch'
    with tempfile.TemporaryDirectory(prefix='sitoshi-r8-device-') as tmp:
        core = Core(Path(tmp))
        try:
            core.ready()
            signer, pk = R8.R6.keypair()
            with signer:
                report = trial(core, signer, pk, source_hash)
        finally:
            core.close()
    payload = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            out.write(payload)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(payload), 'core_version': report['core_version'], 'mined_fee_sat': report['mined_fee_sat'], 'mined_weight_wu': report['mined_weight_wu'], 'txid': report['sweep']['txid'], 'wtxid': report['sweep']['wtxid'], 'change_enrollment': report['change_enrollment']}, sort_keys=True))


if __name__ == '__main__':
    main()
