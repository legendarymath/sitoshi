"""Replay Z2D and certify change capacity for the two T2413 block endpoints."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
from contextlib import contextmanager

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
Z2D = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z2d_deep_leaf_cap_freeze.py'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
LIMIT = 4_000_000
# Published T2413 RunPod output, in order: 10 OV + 32 QR, then 10 OV + 33 QR.
ENDPOINTS = {'payload_credit': (3995972, 4020225), 'item_credit': (3995784, 4020033)}
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
P2TR = b'\x51\x20' + GX
P2WPKH = b'\x00\x14' + bytes(range(20))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def item(data):
    return compact(len(data)) + data


def txout(amount, script):
    return struct.pack('<Q', amount) + item(script)


@contextmanager
def core_decoder():
    with tempfile.TemporaryDirectory() as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        cli = ['bitcoin-cli', *args]
        node = subprocess.Popen(['bitcoind', *args, '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            info = json.loads(subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getnetworkinfo'], timeout=40))
            def decode(raw):
                result = subprocess.check_output([*cli, '-stdin', 'decoderawtransaction'], input=raw.hex() + '\n', text=True, timeout=20)
                return json.loads(result)['weight']
            yield info['subversion'], decode
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def measure_change(decode):
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    vin = b'\x01' + bytes(range(32)) + bytes(4) + b'\x00' + b'\xfd\xff\xff\xff'
    evidence = {}
    for name, expected_lengths in [('ML-DSA-44', (1312, 2420)), ('Falcon-padded-512', (897, 666))]:
        weights = []
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            for change in (None, P2WPKH, P2TR):
                outputs = [txout(20000, P2TR)]
                if change is not None:
                    outputs.append(txout(10000, change))
                body = vin + compact(len(outputs)) + b''.join(outputs)
                stripped = version + body + locktime
                message = hashlib.sha256(b'Sitoshi release serialization fixture\x00' + stripped).digest()
                sig = signer.sign(message)
                require((len(pk), len(sig)) == expected_lengths, name + ' width changed')
                require(signer.verify(message, sig, pk), name + ' signature failed')
                require(not signer.verify(bytes([message[0] ^ 1]) + message[1:], sig, pk), name + ' message control failed')
                witness = b'\x02' + item(sig) + item(pk)
                raw = version + b'\x00\x01' + body + witness + locktime
                weight = decode(raw)
                require(weight == 3 * len(stripped) + len(raw), 'Core and independent serializer disagree')
                weights.append(weight)
        evidence[name] = weights
    deltas = {(w[1] - w[0], w[2] - w[0]) for w in evidence.values()}
    require(deltas == {(124, 172)}, 'change deltas disagree with T2421')
    return evidence, deltas.pop()


def exclude(label, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, label + ' returned ' + str(result))


def certify(deltas):
    wpkh, tr = deltas
    x, y = z3.Ints('p2wpkh_change p2tr_change')
    stripped, other = z3.Ints('stripped_bytes witness_and_marker_bytes')
    extra = len(txout(10000, P2WPKH)) * x + len(txout(10000, P2TR)) * y
    # Each participating transaction moves from one output to two, so its
    # output count stays one byte. Weight is stripped size * 3 + total size.
    before = 3 * stripped + stripped + other
    after = 3 * (stripped + extra) + stripped + extra + other
    exclude('fixed-width witness change delta', x >= 0, y >= 0, stripped > 0, other >= 0, after - before != wpkh * x + tr * y)
    layouts = [(i, j) for i in range(43) for j in range(43 - i)]
    require(len(layouts) == 946, 'layout count')
    report = {}
    for convention, (base, next_block) in ENDPOINTS.items():
        cost = base + wpkh * x + tr * y
        feasible = [(i, j) for i, j in layouts if base + wpkh * i + tr * j <= LIMIT]
        caps = [max(i for i, j in feasible if j == 0), max(j for i, j in feasible if i == 0)]
        domain = [x >= 0, y >= 0, x + y <= 42]
        # For each possible count of P2TR returns, compare enumeration to the
        # independent symbolic block-weight expression over every P2WPKH count.
        for j in range(43):
            edge = max((i for i, k in feasible if k == j), default=-1)
            exclude(convention + ' frontier ' + str(j), *domain, y == j, (cost <= LIMIT) != (x <= edge))
        exclude(convention + ' every owner gets change', *domain, x + y == 42, cost <= LIMIT)
        report[convention] = {'base_wu': base, 'marginal_qruov_wu_at_T2413_boundary': next_block - base, 'slack_wu': LIMIT - base, 'feasible_layouts': len(feasible), 'max_p2wpkh_only': caps[0], 'max_p2tr_only': caps[1], 'weight_with_34_p2wpkh_returns': base + 34 * wpkh}
    require([report[k]['max_p2wpkh_only'] for k in ENDPOINTS] == [32, 34], 'P2WPKH sharp endpoints')
    require([report[k]['max_p2tr_only'] for k in ENDPOINTS] == [23, 24], 'P2TR sharp endpoints')
    require(report['item_credit']['weight_with_34_p2wpkh_returns'] == LIMIT, 'exact-fit control')
    return report


def verify_public_archive():
    manifest = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.strip().lstrip('*')).name
        require(name not in manifest, 'duplicate manifest entry')
        manifest[name] = digest.lower()
    actual = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in RELEASES.glob('*.pdf')}
    require(actual == manifest and len(actual) == 13, 'public PDF manifest mismatch or release advanced')
    require(actual['Sitoshi-PQ-BTC-v1.3.pdf'] == PUBLIC_HASH, 'v1.3 digest mismatch')
    return len(actual)


def update_draft(report):
    heading = '== Change capacity in the mined OV-Ip and QRUOV panel'
    payload = report['payload_credit']
    items = report['item_credit']
    section = f'''{heading}

Turn 2413 mined ten OV-Ip and 32 QRUOV first spends. With the same inputs, fixed-width witnesses and coinbase length, adding one P2WPKH change output costs 124 WU. A P2TR change output costs 172 WU. Bitcoin Core independently decoded both increments on freshly signed ML-DSA-44 and Falcon-padded-512 serialization fixtures.

The mined panel leaves {payload['slack_wu']:,} WU under payload credit. Up to {payload['max_p2wpkh_only']} payments can return P2WPKH change, or {payload['max_p2tr_only']} can return P2TR change. Witness-item credit leaves {items['slack_wu']:,} WU and admits {items['max_p2wpkh_only']} or {items['max_p2tr_only']} respectively. With 34 P2WPKH returns, the item-credit block reaches exactly 4,000,000 WU and the payload-credit block reaches {payload['weight_with_34_p2wpkh_returns']:,} WU. Z3 checked the boundary for all 946 pairs of change counts. The modified blocks are weight projections from the T2413 receipt. The six signed fixtures establish serialization costs only.

The separate Z2D replay reproduced its 36 checks and freeze identifier `a67cc685cb88260f`. Its 395,453 WU ceiling covers the single-P2TR-output shape across all funded depths. Turn 2421 measured all-depth ceilings of 395,329 WU with P2WPKH change and 395,281 WU with P2TR change. Seven enabled verifier rows still await qualifying cross-CPU evidence.

Turn 2423 recorded a maximum observed pilot span plus signing I/O of 46,552 bytes for restricted Falcon on one Linux CPU. The pilot arena held 98,304 bytes. The measurement covers the application signing call and leaves physical-device peak RAM and leakage open.
'''
    old = DRAFT.read_bytes()
    source = old.decode('utf-8')
    if heading in source:
        require(section in source.replace('\r\n', '\n'), 'existing archival entry differs')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(old + b'\n\n' + section.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(scratch) / 'draft.pdf')], check=True, timeout=240)
        require(DRAFT.read_bytes() == old, 'archival draft changed during compilation')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    archive_count = verify_public_archive()
    replay = subprocess.run([sys.executable, '-B', str(Z2D)], cwd=ROOT, capture_output=True, text=True, timeout=240)
    require(replay.returncode == 0, 'Z2D replay failed: ' + (replay.stderr or replay.stdout)[-1000:])
    line = next((s for s in reversed(replay.stdout.splitlines()) if s.startswith('PASS:') and 'Z2D_DEEP_LEAF_CAP_R65_FROZEN' in s), '')
    require(all(s in line for s in ('36/36 checks', 'a67cc685cb88260f', 'cap=395453')), 'Z2D freeze receipt changed')
    with core_decoder() as (core, decode):
        weights, deltas = measure_change(decode)
    report = certify(deltas)
    draft = update_draft(report)
    print(json.dumps({'status': 'PASS', 'bitcoin_core': core, 'z3': z3.get_version_string(), 'z2d_replay': line, 'signed_fixture_weights_wu': weights, 'change_deltas_wu': deltas, 'layouts_per_rule': 946, 'block_capacity': report, 'verified_public_pdfs': archive_count, 'public_v13_sha256': PUBLIC_HASH, 'draft': draft, 'scope': 'The original mixed-block weights are inputs from T2413. This run independently checks serialization deltas and capacity. It does not re-mine the mixed block, test PQ script admission, or measure cross-CPU work.'}, indent=2))


if __name__ == '__main__':
    main()
