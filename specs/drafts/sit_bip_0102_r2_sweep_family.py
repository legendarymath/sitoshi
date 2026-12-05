#!/usr/bin/env python3
"""SIT-BIP-0102 R2: fold SIT-BIP-0101 (salted ML-DSA sweep) into SIT-BIP-0102.

Claim tested here, using the two existing fixtures unmodified:
  implementation/crypto/salted_mldsa_sweep.py    (SIT-BIP-0101, Turn 12 profile)
  implementation/crypto/tree_opened_mldsa_sweep.py (SIT-BIP-0102, Turn 56 wire)

A 0101 sweep is exactly a 0102 sweep in which every opening is a 32-byte
singleton salt. Consensus in 0102 never learns how a wallet derived a salt, so
0101's HMAC(scan_key, index) derivation is a wallet choice inside 0102.

Checks:
  C1 same outpoints and outputs give byte-identical stripped transactions;
  C2 witness bytes and weight are identical (0101 vs 0102 all-singleton);
  C3 the 0102 validator accepts 0101-derived salts as singleton openings;
  C4 0102 tree openings never weigh more than singletons (fixed + fuzzed sets)
     and are strictly lighter for aligned runs of >= 2 inputs;
  C5 0102 rejects 0101's [salt, pk, sig] item order, so the merged rule fixes
     [pk, sig, opening] on input 0 and the 0102 tag domains.

Consensus for v0.2 is unchanged. This is a v0.3 consolidation step only.
"""
import hashlib
import importlib.util
import json
import random
import struct
import sys
import time
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S0101 = load('sit_s0101_fixture', 'implementation/crypto/salted_mldsa_sweep.py')
S0102 = load('sit_s0102_fixture', 'implementation/crypto/tree_opened_mldsa_sweep.py')
import oqs  # noqa: E402

ALG = 'ML-DSA-44'


def sha(b):
    return hashlib.sha256(b).digest()


def points_for(n, label=b''):
    return tuple(S0102.tagged('fixture-txid', label + struct.pack('<I', j)) + bytes(4) for j in range(n))


def outputs_for(n):
    return ((50000, b'\x00\x20' + sha(b'recipient')), (n * 100000 - 51000, b'\x00\x20' + sha(b'change')))


def build_0102(salts, kh, points):
    n = len(salts)
    coins = {p: (100000, S0102.script(kh, s)) for p, s in zip(points, salts)}
    return S0102.Tx(points, (0xfffffffd,) * n, outputs_for(n)), coins


def build_0101(salts, kh, points):
    n = len(salts)
    inputs = tuple(S0101.Input(p, 0xfffffffd, S0101.Output(100000, S0101.receive_script(kh, s)))
                   for p, s in zip(points, salts))
    outputs = tuple(S0101.Output(v, spk) for v, spk in outputs_for(n))
    return S0101.Tx(inputs, outputs)


def sign_0102(signer, pk, tx, coins, records):
    sig = signer.sign(S0102.message(tx, coins, records))
    return S0102.make_witness(pk, sig, records)


def witness_0102(w):
    return b''.join(S0102.stack(x) for x in w)


def timed(fn, runs=7):
    out = []
    for _ in range(runs):
        t = time.perf_counter_ns()
        fn()
        out.append(time.perf_counter_ns() - t)
    return round(median(out) / 1000, 1)


def equivalence(n, signer, verifier, pk, scan_key, root):
    kh101 = S0101.tagged('key', pk)
    kh102 = S0102.tagged('key', pk)
    points = points_for(n)
    salts101 = [S0101.invoice_salt(scan_key, i) for i in range(n)]
    assert all(len(s) == 32 for s in salts101)

    # SIT-BIP-0101 as specified.
    tx101 = build_0101(salts101, kh101, points)
    sig101 = signer.sign(tx101.digest('sweep-all', S0101.CHAIN))
    stacks101 = [[salts101[0], pk, sig101]] + [[s] for s in salts101[1:]]
    assert S0101.verify_sweep(tx101, stacks101, verifier)
    wit101 = S0101.witness_wire(stacks101)
    wu101 = S0101.weight(tx101, stacks101)

    # Same 0101 salts as 0102 singleton openings (C3).
    tx102, coins102 = build_0102(salts101, kh102, points)
    single = tuple(salts101)
    w102 = sign_0102(signer, pk, tx102, coins102, single)
    nodes, hmac_calls = S0102.validate(tx102, coins102, w102, verifier)
    assert nodes == n and hmac_calls == 0
    wb102, wu102 = S0102.wire_cost(tx102, w102)

    # C1, C2.
    assert tx101.stripped() == tx102.stripped(), 'stripped bytes differ'
    assert len(wit101) == wb102 == len(witness_0102(w102)), (len(wit101), wb102)
    assert wu101 == wu102, (wu101, wu102)
    # Tag domains differ: the merged rule uses 0102's tags; nothing is deployed.
    assert S0101.receive_script(kh101, salts101[0]) != S0102.script(kh102, salts101[0])

    # C5: 0101 item order is rejected by 0102.
    swapped = ((salts101[0], pk, w102[0][1]),) + w102[1:]
    try:
        S0102.validate(tx102, coins102, swapped, verifier)
        raise AssertionError('0102 accepted 0101 item order')
    except S0102.Invalid as exc:
        order_reason = str(exc)

    # C4 on aligned wallet-tree indices.
    idx = list(range(n))
    tree_salts = [S0102.wallet_node(root, i, 0) for i in idx]
    txt, coinst = build_0102(tree_salts, kh102, points)
    rec_s = S0102.wallet_records(root, idx, False)
    rec_t = S0102.wallet_records(root, idx, True)
    ws = sign_0102(signer, pk, txt, coinst, rec_s)
    wt = sign_0102(signer, pk, txt, coinst, rec_t)
    S0102.validate(txt, coinst, ws, verifier)
    t_nodes, t_calls = S0102.validate(txt, coinst, wt, verifier)
    _, wu_s = S0102.wire_cost(txt, ws)
    wb_t, wu_t = S0102.wire_cost(txt, wt)
    assert wu_s == wu101, 'tree-derived singletons must weigh the same as 0101 salts'
    assert wu_t <= wu_s and ((wu_t < wu_s) == (n >= 2))

    return {
        'inputs': n,
        'stripped_bytes_identical': True,
        'witness_B': len(wit101),
        'weight_WU_0101': wu101,
        'weight_WU_0102_singleton': wu102,
        'weight_WU_0102_tree': wu_t,
        'tree_saving_WU': wu_s - wu_t,
        'tree_opening_records': t_nodes,
        'tree_child_hmac_calls': t_calls,
        'rejects_0101_item_order': order_reason,
        'host_verify_median_us_0101': timed(lambda: S0101.verify_sweep(tx101, stacks101, verifier)),
        'host_verify_median_us_0102_singleton': timed(lambda: S0102.validate(tx102, coins102, w102, verifier)),
        'host_verify_median_us_0102_tree': timed(lambda: S0102.validate(txt, coinst, wt, verifier)),
    }


def fuzz(signer, verifier, pk, root, trials, rng):
    kh = S0102.tagged('key', pk)
    strictly, equal, worst = 0, 0, 0
    for t in range(trials):
        n = rng.randrange(1, 65)
        if rng.random() < 0.5:
            start = rng.randrange(0, 4096 - n)
            idx = list(range(start, start + n))
        else:
            idx = rng.sample(range(4096), n)
            idx.sort()
        if rng.random() < 0.25:
            rng.shuffle(idx)
        salts = [S0102.wallet_node(root, i, 0) for i in idx]
        tx, coins = build_0102(salts, kh, points_for(n, b'fz' + struct.pack('<I', t)))
        ws = sign_0102(signer, pk, tx, coins, S0102.wallet_records(root, idx, False))
        wt = sign_0102(signer, pk, tx, coins, S0102.wallet_records(root, idx, True))
        S0102.validate(tx, coins, ws, verifier)
        S0102.validate(tx, coins, wt, verifier)
        _, a = S0102.wire_cost(tx, ws)
        _, b = S0102.wire_cost(tx, wt)
        assert b <= a, (idx, a, b)
        worst = max(worst, b - a)
        strictly += int(b < a)
        equal += int(b == a)
    return {'trials': trials, 'tree_lighter': strictly, 'tree_equal': equal,
            'max_tree_minus_singleton_WU': worst}


def main():
    t0 = time.time()
    rng = random.Random(1022)
    scan_key = sha(b'public fixture scan key only')
    root = sha(b'sit-bip-0102 r2 fixture tree root')
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        pk = signer.generate_keypair()
        assert len(pk) == S0101.PK_BYTES == S0102.PK_BYTES
        assert S0101.SIG_BYTES == S0102.SIG_BYTES
        assert S0101.SWEEP == S0102.PROGRAM
        runs = [equivalence(n, signer, verifier, pk, scan_key, root) for n in (1, 2, 8, 32)]
        fz = fuzz(signer, verifier, pk, root, 120, rng)
    report = {
        'rule': 'SIT-BIP-0102 R2 (sweep family; SIT-BIP-0101 folded in as the all-singleton case)',
        'merged_rule_text': [
            'Input 0 witness: [pk(1312), sig(2420), opening]; later inputs: [opening] at group starts, [] at continuations.',
            'Opening: 32 B = one salt; 33 B = height(1..8) || seed, expanded left first over consecutive inputs.',
            'Salt derivation is wallet-local: HMAC(scan_key, index) (ex-0101) and receive-tree leaves (0102) are both valid.',
            'Signature domain and deposit commitment use the SIT-BIP-0102 tags; the 0101 tags are retired (never deployed).',
        ],
        'equivalence_runs': runs,
        'fuzz': fz,
        'consensus_change_v02': False,
        'scope': 'Synthetic fixtures, liboqs ML-DSA-44, Python host timing. No device, activation, or SIT-BIP-0002 integration measurement.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    blob = json.dumps(report, indent=1, sort_keys=True)
    out = ROOT / 'specs/drafts/sit_bip_0102_r2_sweep_family.json'
    out.write_text(blob + '\n')
    report_sha = hashlib.sha256(blob.encode()).hexdigest()
    print(blob)
    summary = ', '.join('n=%d %d/%d/%d WU' % (r['inputs'], r['weight_WU_0101'], r['weight_WU_0102_singleton'],
                                               r['weight_WU_0102_tree']) for r in runs)
    print('PASS SIT-BIP-0102 R2: 0101 == 0102 all-singleton (identical stripped bytes, witness and weight); '
          '0101/0102-singleton/0102-tree: %s; fuzz %d sets, tree lighter %d, equal %d, never heavier; '
          '0101 item order rejected; report_sha256=%s' % (summary, fz['trials'], fz['tree_lighter'],
                                                          fz['tree_equal'], report_sha))


if __name__ == '__main__':
    main()
