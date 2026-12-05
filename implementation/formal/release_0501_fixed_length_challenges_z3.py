"""Check a candidate fixed-length challenge schedule for SIT-BIP-0501.

The input to SHAKE must bind the full statement and every first message in a
canonical transcript. This file tests the map after that transcript is fixed.
The historical native verifier uses its own schedule.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
PROOF_HASH = 'a033bca4ea57e1c3937c6c0bdabb1b2fdd73bb0eceb563a1de1cca3a7e00d77b'
DOMAIN = b'Sitoshi/SIT-BIP-0501/fixed-trits/research-v1\x00'
PROFILES = ((219, 128), (383, 224))

# Independent native decoder. The quotient is written back one byte at a time.
# Digits leave least significant first. Both loop lengths are public constants.
RUST = r'''
use std::io::{self, BufRead};

fn decode(rounds: usize, mut bytes: Vec<u8>) -> Vec<u8> {
    let bits = match rounds { 219 => 347, 383 => 607, _ => panic!("profile") };
    assert_eq!(bytes.len(), (bits + 7) / 8);
    *bytes.last_mut().unwrap() &= ((1u16 << (bits % 8)) - 1) as u8;
    let mut digits = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let mut carry = 0u16;
        for byte in bytes.iter_mut().rev() {
            let value = 256 * carry + u16::from(*byte);
            *byte = (value / 3) as u8;
            carry = value % 3;
        }
        digits.push(b'0' + carry as u8);
    }
    assert!(bytes.iter().all(|&b| b == 0));
    digits
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (r, hex) = line.split_once(' ').unwrap();
        assert_eq!(hex.len() % 2, 0);
        let bytes = (0..hex.len()).step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i+2], 16).unwrap()).collect();
        println!("{}", String::from_utf8(decode(r.parse().unwrap(), bytes)).unwrap());
    }
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay_baseline():
    # The T1083 checker also replays the external PQ framing and original
    # Sitoshi OTS key-reference checks, and authenticates the T1074 proof.
    script = FORMAL / 'release_0501_challenge_budget_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True,
                         stdout=subprocess.PIPE, text=True)
    receipt = json.loads(run.stdout.strip().splitlines()[-1])
    require(receipt['status'] == 'PASS', 'baseline status')
    proof = receipt['proof']
    require((proof['bytes'], proof['sha256']) == (3272776, PROOF_HASH), 'T1074 proof')
    replays = receipt['formal_replays']
    for name, digest in (
        ('release_pq_frame_overhead_z3.py', '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609'),
        ('release_ots_key_reference_scope_z3.py', '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247'),
    ):
        require(replays[name] == sha((FORMAL / name).read_bytes()) == digest, name)
    for model, expected in [('uniform_trit', (219, 383)), ('uniform_byte_modulo_three', (220, 385))]:
        budgets = receipt['models'][model]['budgets']
        require(tuple(budgets[str(t)]['minimum_rounds_for_product_bound'] for _, t in PROFILES) == expected, model)
    return {'proof_bytes': proof['bytes'], 'proof_sha256': proof['sha256'], 'formal_replays': replays}


def solver_checks():
    carry, byte, q, d, q2, d2 = z3.Ints('carry byte q d q2 d2')
    value = 256 * carry + byte
    step = [carry >= 0, carry < 3, byte >= 0, byte < 256]
    result = {}

    def check(name, constraints, expected):
        solver = z3.Solver()
        solver.add(*constraints)
        outcome = solver.check()
        require(outcome == expected, f'{name} returned {outcome}')
        result[name] = str(outcome)

    check('native_division_out_of_range', step + [z3.Or(value > 65535, value / 3 > 255, value / 3 < 0,
          value % 3 < 0, value % 3 > 2, 3 * (value / 3) + value % 3 != value)], z3.unsat)
    check('two_distinct_ternary_decompositions', [3*q+d == 3*q2+d2, d >= 0, d < 3, d2 >= 0,
          d2 < 3, z3.Or(q != q2, d != d2)], z3.unsat)
    check('extra_digit_alias_control', [3*q+d == 3*q2+d2, d == 3, d2 == 0, q != q2], z3.sat)
    return result


def count_certificate(rounds, target):
    bits = rounds + target
    support = 1 << bits
    vectors = 3 ** rounds
    accepting_cap = 1 << rounds
    require(3 ** (rounds-1) < support <= vectors, 'challenge capacity')
    require((accepting_cap << target) == support, 'conditional probability')
    # The set of words with every digit in {0,1} attains the counting bound.
    largest_binary_digit_word = (vectors - 1) // 2
    require(largest_binary_digit_word < support, 'tight abstract control')
    return {'rounds': rounds, 'used_bits': bits, 'xof_bytes': (bits+7)//8,
            'conditional_one_attempt_bits': target, 'tight_in_cardinality_model': True}


def xof(rounds, transcript, length):
    frame = DOMAIN + rounds.to_bytes(2, 'little') + len(transcript).to_bytes(8, 'little') + transcript
    return hashlib.shake_256(frame).digest(length)


def test_native(directory):
    source = directory / 'decode.rs'
    binary = directory / 'decode'
    source.write_text(RUST, encoding='utf-8')
    subprocess.run(['rustc', '--edition=2021', '-O', str(source), '-o', str(binary)], check=True)
    profiles = []
    for rounds, target in PROFILES:
        certificate = count_certificate(rounds, target)
        bits, length = certificate['used_bits'], certificate['xof_bytes']
        ceiling = 1 << bits
        mask = ceiling - 1
        # Exercise every ternary carry boundary plus the top supported rank.
        ranks = {0, 1, 2, 3, 255, 256, mask, (3**rounds-1)//2}
        for i in range(rounds):
            ranks.update(n for n in (3**i-1, 3**i, 3**i+1) if n < ceiling)
        fixtures = [n.to_bytes(length, 'little') for n in sorted(ranks)]
        fixtures.extend(xof(rounds, i.to_bytes(4, 'little'), length) for i in range(256))
        # Exhaust all choices for the high bits discarded from the last byte.
        fixtures.extend((mask | (hi << bits)).to_bytes(length, 'little') for hi in range(1 << (8*length-bits)))
        request = ''.join(f'{rounds} {raw.hex()}\n' for raw in fixtures)
        native = subprocess.run([str(binary)], input=request, text=True, stdout=subprocess.PIPE, check=True)
        rows = native.stdout.splitlines()
        require(len(rows) == len(fixtures), 'native result count')
        for raw, digits in zip(fixtures, rows):
            require(len(digits) == rounds and set(digits) <= set('012'), 'native digit range')
            # Python parses the whole ternary word as a single integer. It does
            # not share the byte-division algorithm with the Rust worker.
            require(int(digits[::-1], 3) == (int.from_bytes(raw, 'little') & mask), 'rank mismatch')
        certificate.update(native_vectors=len(rows), native_output_sha256=sha(native.stdout.encode('ascii')))
        profiles.append(certificate)
    return profiles


def update_draft(profiles):
    start = '// BEGIN SIT-BIP-0501 fixed-length challenge candidate v1'
    end = '// END SIT-BIP-0501 fixed-length challenge candidate v1'
    counts = ' and '.join(str(p['native_vectors']) for p in profiles)
    section = f'''{start}
== A fixed-length challenge schedule for seed recovery

Turn 1074 recorded a 3,272,776-byte BIP-86 spend proof and a median verification time of 68.414322 ms across five fresh processes. The release check reproduced the proof digest. The timing is the original RunPod measurement.

Turn 1083 found that a uniform byte reduced modulo three gives the two most frequent challenges a combined probability of 171/256. Under the two-accepted-challenges model, that schedule needs 220 rounds for a one-attempt bound of $2^(-128)$.

The candidate uses 44 bytes of SHAKE256 output for 219 rounds. It interprets the low 347 bits as a little-endian unsigned integer and writes its base-three digits least significant first, padding to 219 digits. Each possible integer maps to a distinct vector. If at most $2^219$ vectors accept a fixed false-statement commitment, their combined probability under uniform hash output is at most $2^219 / 2^347 = 2^(-128)$. This argument counts vectors directly and permits correlations between their digits. The 383-round profile uses the low 607 bits of 76 bytes for the corresponding $2^(-224)$ bound.

The native decoder passed {counts} vectors for the two profiles, respectively. The executable formal check specifies the research domain tag and transcript frame. These byte counts describe verifier hash output. The native proof size is still the Turn 1074 measurement. Adoption requires a canonical complete transcript, a proof of the accepting-vector bound for the implemented relation, analysis of Fiat–Shamir security under repeated and quantum queries, and independent clearance of the R3 block charges.
{end}
'''.encode('utf-8')
    before = DRAFT.read_bytes()
    if start.encode() in before or end.encode() in before:
        require(before.count(start.encode()) == before.count(end.encode()) == 1 and section in before, 'draft marker conflict')
        after = before
    else:
        after = before + b'\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        work = Path(work)
        # Keep the compile source beside the draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(after)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(work/'check.pdf')], cwd=ROOT, check=True)
            require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.7 digest')
            require(DRAFT.read_bytes() == before, 'draft changed during compilation')
            if after != before:
                shutil.copymode(DRAFT, candidate)
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return sha(after)


def main():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.7 digest before replay')
    baseline = replay_baseline()
    checks = solver_checks()
    with tempfile.TemporaryDirectory() as directory:
        profiles = test_native(Path(directory))
    digest = update_draft(profiles)
    print(json.dumps({'status': 'PASS', 'profiles': profiles, 'z3': checks, 'baseline': baseline,
                      'rust_decoder_sha256': sha(RUST.encode()), 'compile_checked_draft_sha256': digest,
                      'public_v07_sha256': PUBLIC_HASH, 'scope': 'Candidate sampler with a conditional single-attempt counting bound. Production integration, the native accepting-vector bound and QROM security remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
