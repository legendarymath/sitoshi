"""Check how Bitcoin block framing changes the SIT-BIP-0002 R6.5 input ceilings."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIMIT = 4_000_000
MARK = '// release-editor: block-envelope-v1'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
# name, key bytes, signature bytes, Turn 41 floor, Turn 49 inline and reference lower bounds
PROFILES = (
    ('ML-DSA-44', 1312, 2420, 3256, 3903, 2589),
    ('Falcon-padded-512', 897, 666, 1446, 1734, 835),
    ('SLH-DSA-SHA2-128s', 32, 7856, 6721, 8057, 8025),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('profile exceeds the fixture encoder range')


def framed(n):
    return compact(n) + bytes(n)


def core_envelope(directory):
    # A private datadir keeps the benchmark independent of other council regtests.
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    node = subprocess.Popen(['bitcoind', *args, '-listen=0', '-networkactive=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
    try:
        def rpc(*command):
            return subprocess.check_output(['bitcoin-cli', *args, '-rpcwait', '-rpcwaittimeout=25', *command], text=True, timeout=30).strip()

        block_id = rpc('getblockhash', '0')
        header = bytes.fromhex(rpc('getblockheader', block_id, 'false'))
        raw = bytes.fromhex(rpc('getblock', block_id, '0'))
        block = json.loads(rpc('getblock', block_id, '2'))
        require(len(header) == 80 and raw.startswith(header + compact(1)), 'genesis header or transaction-count encoding changed')
        require(len(block['tx']) == 1 and 'coinbase' in block['tx'][0]['vin'][0], 'expected one coinbase')
        header_and_count = len(header) + len(compact(1))
        tx = raw[header_and_count:]
        require(tx[4:5] == compact(1), 'expected one genesis coinbase input')
        null_outpoint = tx[5:41]
        require(null_outpoint == bytes(32) + bytes.fromhex('ffffffff'), 'unexpected coinbase outpoint')
        envelope = block['weight'] - block['tx'][0]['weight']
        require(envelope == 4 * header_and_count, 'Core block weight disagrees with wire framing')
        return {'core_version': json.loads(rpc('getnetworkinfo'))['subversion'], 'fixture_block': block_id, 'header_and_minimum_tx_count_WU': envelope, 'coinbase_null_outpoint_WU': 4 * len(null_outpoint)}
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=12)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def expect(result, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    observed = solver.check()
    require(observed == result, f'expected {result}, received {observed} for {conditions}')
    return str(observed)


def profile_bound(profile, envelope, coinbase):
    name, pk, sig, floor, previous_inline, previous_ref = profile
    # Count one stripped input once. Its scriptSig is empty. Only the key and
    # signature stack fields are mandatory in this lower-bound calculation.
    stripped = bytes(36) + compact(0) + bytes(4)
    def wire(key_size):
        return 4 * len(stripped) + len(compact(2) + framed(key_size) + framed(sig))

    inline, reference = wire(pk), wire(0)
    require((inline, reference) == (previous_inline, previous_ref), f'{name} framing replay disagrees with Turn 49')
    unit = max(reference, floor)
    disclosure_delta = max(inline, floor) - unit
    old_cap = LIMIT // unit
    # Any nonempty set of checks for this profile has at least one full key.
    # Transaction or key boundaries can require further disclosures.
    cap = (LIMIT - envelope - coinbase - disclosure_delta) // unit
    checks, full = z3.Ints('checks full')
    limits = [checks >= 1, full >= 1, full <= checks, envelope + coinbase + checks * unit + full * disclosure_delta <= LIMIT]
    result = {'inline_wire_WU': inline, 'reference_wire_WU': reference, 'charged_reference_lower_bound_WU': unit, 'first_disclosure_extra_WU': disclosure_delta, 'input_only_ceiling': old_cap, 'block_upper_bound': cap, 'above_bound': expect(z3.unsat, *limits, checks > cap), 'at_bound_in_relaxation': expect(z3.sat, *limits, checks == cap)}
    if name == 'Falcon-padded-512':
        candidate = old_cap * unit
        result['input_only_slack_WU'] = LIMIT - candidate
        # Two independent proofs. Each omits a mandatory cost included by the other.
        result['header_and_count_only_at_old_cap'] = expect(z3.sat, checks == old_cap, checks * unit + envelope <= LIMIT)
        result['with_coinbase_outpoint_even_if_all_keys_free'] = expect(z3.unsat, checks >= old_cap, checks * unit + envelope + coinbase <= LIMIT)
        result['with_one_disclosure_even_if_coinbase_free'] = expect(z3.unsat, checks >= old_cap, checks * unit + envelope + disclosure_delta <= LIMIT)
        require(cap == old_cap - 1, 'Falcon ceiling regression')
    return result


def update_archive(addition, directory):
    before = DRAFT.read_bytes()
    body = addition.encode('utf-8')
    if MARK.encode() in before:
        require(body in before, 'existing archival passage differs from the verified result')
        return digest(before)
    candidate = before.rstrip(b'\r\n') + b'\n\n' + body + b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        pdf = directory / 'draft-check.pdf'
        if shutil.which('typst'):
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True, timeout=45)
        else:
            import typst
            typst.compile(str(staged), output=str(pdf), root=str(ROOT))
        require(pdf.read_bytes().startswith(b'%PDF-'), 'draft render failed')
        require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
        return digest(candidate)
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        core = core_envelope(directory)
        envelope = core['header_and_minimum_tx_count_WU']
        coinbase = core['coinbase_null_outpoint_WU']
        rows = {p[0]: profile_bound(p, envelope, coinbase) for p in PROFILES}
        migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
        replay = subprocess.run([sys.executable, str(migration)], cwd=ROOT, check=True, stdout=subprocess.PIPE, timeout=25)
        public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
        public_sha = digest(public.read_bytes())
        require(public_sha == PUBLIC_SHA, 'published v0.1 digest mismatch')
        falcon = rows['Falcon-padded-512']
        count = falcon['input_only_ceiling']
        limit = falcon['block_upper_bound']
        text = (f'{MARK}\n== How block framing limits Falcon checks\n'
                f'Under SIT-BIP-0002 R6.5, {count:,} Falcon-padded-512 reference charges leave {falcon["input_only_slack_WU"]} WU in a 4,000,000 WU block. '
                f'The block header and shortest transaction-count field take {envelope} WU. The mandatory coinbase outpoint takes another {coinbase} WU. These fields alone reduce the upper bound to {limit:,} Falcon checks. '
                f'Transaction-scoped key disclosure gives an independent check on that result. The first Falcon key costs at least {falcon["first_disclosure_extra_WU"]} WU beyond the reference charge, which also rules out {count:,} once the header and transaction count are included.\n\n'
                f'The same calculation gives upper bounds of {rows["ML-DSA-44"]["block_upper_bound"]:,} ML-DSA-44 checks and {rows["SLH-DSA-SHA2-128s"]["block_upper_bound"]:,} SLH-DSA-SHA2-128s checks. Each bound assumes one registered PQ check per spending input and counts one algorithm at a time. A funded block would also have to pay for the omitted transaction and witness fields. Turn 45 timed synthetic verification batches. Its wall-time measurements retain that scope.')
        report = {'core': core, 'profiles': rows, 'external_commit_reveal_replay': {'script_sha256': digest(migration.read_bytes()), 'stdout_sha256': digest(replay.stdout), 'exit': replay.returncode}, 'public_v01_sha256': public_sha, 'z3_version': z3.get_version_string(), 'scope': 'Necessary weight bounds under R6.5. SAT at a ceiling establishes feasibility only in the lower-bound model.'}
        if args.update_draft:
            report['archival_typst_sha256'] = update_archive(text, directory)
        print(json.dumps(report, indent=2))
        print('PASS Core block framing, three witness-weight replays, R6.5 bounds and migration replay')


if __name__ == '__main__':
    main()
