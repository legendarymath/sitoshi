"""Check the Turn 812 receipt against Bitcoin witness framing and the block weight limit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import If, Ints, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'implementation/consensus/hd_recovery_master_hmac_mith.py'
RECEIPT = ROOT / 'benchmarks/hd_recovery_master_hmac_mith.json'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SOURCE_HASH = 'a576ba1bd7a16b5f13c72604eb38e43f48cfef49eb36405721743445467cfd05'
LIMIT = 4_000_000
MEASURED = 32_601_222
HEADING = '= HD recovery evidence through Turn 812'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def receipt(directory):
    require(hashlib.sha256(BENCH.read_bytes()).hexdigest() == SOURCE_HASH, 'Turn 812 source digest differs')
    path = RECEIPT
    origin = 'retained RunPod receipt'
    if not path.is_file():
        path = directory / 'master-hmac.json'
        subprocess.run([sys.executable, str(BENCH), '--output', str(path)], cwd=ROOT, stdout=sys.stderr, check=True)
        origin = 'fresh RunPod replay'
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data['schema'] == 'sitoshi/hd-recovery-master-hmac-mith/1' and data['result'] == 'PASS', 'unexpected receipt')
    require(data['source_sha256'] == SOURCE_HASH and data['serialized_proof_bytes'] == MEASURED, 'proof measurement differs')
    require(data['stdlib_full_digest_checks'] == 4, 'SHA-512 reference check count differs')
    controls = {'changed_chain_code', 'changed_neighbor_gate_word', 'changed_session_context', 'trailing_byte', 'truncated_opening'}
    require(controls == set(data['rejection_controls']), 'rejection controls differ')
    return data['serialized_proof_bytes'], origin


def compact_size(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds uint64')


def wire_weight(n):
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    txin = bytes([17]) * 32 + bytes(4) + compact_size(0) + bytes([255]) * 4
    script = bytes.fromhex('5120') + bytes([34]) * 32
    txout = (1000).to_bytes(8, 'little') + compact_size(len(script)) + script
    body = compact_size(1) + txin + compact_size(1) + txout
    stripped = version + body + locktime
    # Only the item length comes from the proof. The zero payload measures wire framing.
    wire = b''.join((version, bytes([0, 1]), body, compact_size(1), compact_size(n), bytes(n), locktime))
    return {'item_bytes': n, 'stripped_bytes': len(stripped), 'total_bytes': len(wire), 'weight_wu': 3 * len(stripped) + len(wire)}


def formal_checks(size):
    payload, stripped, overhead = Ints('payload stripped overhead')
    width = If(payload < 253, 1, If(payload < 65536, 3, If(payload < 2**32, 5, 9)))
    # One 94-byte stripped transaction, marker and flag, one witness-item count.
    framed = 4 * 94 + 3 + width + payload
    checks = {}

    def check(name, constraints, expected):
        solver = Solver()
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name} returned {result}')
        checks[name] = str(result)

    check('full_proof_fits_somewhere_in_one_block', [stripped >= 0, overhead >= 0, 4 * stripped + size + overhead <= LIMIT], unsat)
    # This threshold allocates the entire budget to the transaction and omits the block envelope.
    ceiling = LIMIT - 4 * 94 - 3 - 5
    check('fixture_at_transaction_only_ceiling', [payload == ceiling, framed == LIMIT], sat)
    check('larger_fixture_fits', [payload > ceiling, payload < 2**64, framed <= LIMIT], unsat)
    for length in (0, 252, 253, 65535, 65536, ceiling, ceiling + 1, size):
        row = wire_weight(length)
        require(row['stripped_bytes'] == 94, 'stripped fixture differs')
        check(f'wire_and_model_disagree_at_{length}', [payload == length, framed != row['weight_wu']], unsat)
    return checks, wire_weight(size)


def wallet_replay():
    script = ROOT / 'implementation/formal/release_v07_wallet_evidence_replay.py'
    proc = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True, capture_output=True, text=True)
    data = json.loads(proc.stdout.strip().splitlines()[-1])
    require(data['result'] == 'PASS', 'wallet replay failed')
    checks = data['retention_checks']
    for family in ('hybrid_detached_approval', 'sit_bip_0102_unmined_signed_child'):
        require(checks[family + '_exact_copy_retained_histories_indistinguishable'] == 'unsat', family)
        require(checks[family + '_last_copy_deleted_histories_indistinguishable'] == 'sat', family)
    return checks


def stage(directory, row):
    section = f'''{HEADING}

Turn 807 reconstructed 12 funded Taproot outputs from a public test mnemonic and the fixture's script-tree information. Sharing derivation prefixes reduced the master HMAC count from 12 to 1 and the child HMAC count from 60 to 20. A wallet with the seed and the required tree information could reproduce the output scripts in this test.

Turn 812 measured a proof for one of those operations. Its public statement names the 32-byte chain code produced by the BIP32 master HMAC on a private 64-byte seed. The serialized proof occupied {row['item_bytes']:,} bytes. The verifier rejected changes to the chain code, session context and an opened gate word, plus a truncated proof and a trailing byte. Linking that statement through child derivation and the Taproot tweak to a funded outpoint remains open. The experiment establishes neither end-to-end ownership nor post-quantum soundness.

Bitcoin charges at least one weight unit for every serialized witness byte. The complete Turn 812 proof therefore exceeds the 4,000,000 WU block budget even before framing. An independent serializer placed a dummy item of exactly that length into a one-input, one-output transaction with a 94-byte stripped body and measured {row['weight_wu']:,} WU. The fixture measures encoding cost only. This bound applies to carrying this complete proof on chain. Other proof constructions require their own measurements.

== Wallet evidence and council decisions

Turn 808's AS-4 detached approval bound the ordered outputs. Across 24 mixed-input payments it preserved all 24 tested ANYONECANPAY input additions and accepted zero of 24 redirected payments signed with SIGHASH_NONE. Turn 809's AS-2r candidate limits the allowed sighash types to DEFAULT, ALL and ANYONECANPAY with ALL. The council has an open Red-Team veto on the approval rule.

Turn 804's external 927-byte journal recovered all six signed sweep children. In Turn 810 the SLH-DSA-SHA2-128s signer returned zero exact matches across 12 fresh-process retries, although all 16 original and retry signatures verified. Turn 811's handoff model requires exact records in durable storage, a generation check covering concurrent appends, and a durable selector that finds the replacement after restart. Those assumptions define the scope of the modeled journal-retirement result for SIT-BIP-0102. Physical signer durability remains open.
'''
    before = DRAFT.read_bytes()
    section_bytes = section.encode('utf-8')
    if HEADING.encode() in before:
        require(before.count(HEADING.encode()) == 1 and section_bytes in before, 'existing Turn 812 section differs')
        return 'already staged'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(before + b'\n\n' + section_bytes)
        shutil.copymode(DRAFT, candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(directory / 'draft-preview.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'staged in working Typst draft'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        size, origin = receipt(directory)
        checks, wire = formal_checks(size)
        wallet = wallet_replay()
        draft = stage(directory, wire) if args.stage_draft else 'read-only replay'
    print(json.dumps({'result': 'PASS', 'receipt_origin': origin, 'source_sha256': SOURCE_HASH, 'block_limit_wu': LIMIT, 'wire_fixture': wire, 'weight_checks': checks, 'wallet_retention_checks': wallet, 'draft': draft, 'verify_cmd': 'python3 implementation/formal/release_hd_master_proof_block_weight_z3.py'}, sort_keys=True))


if __name__ == '__main__':
    main()
