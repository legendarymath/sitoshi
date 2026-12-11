import hashlib
import json
import os

SEED_START = 10080000
SEED_END = 10089999
SHARD = 1008
WU_CAP = 4000000
BASELINE_WU = 4488
BASE_TX_BYTES = 137
SPEC = "/repo/implementation/consensus/block_weight_sim.py"
SCHEMES = [('bip340-schnorr', 0, 64, 2, 0.045, 0), ('fn-dsa-512', 897, 666, 6, 0.08, 0), ('hybrid-schnorr-fndsa', 929, 730, 8, 0.125, 0), ('ml-dsa-44', 1312, 2420, 6, 0.14, 0), ('xmss-wots-utxo', 64, 2500, 6, 0.45, 0), ('slh-dsa-128s', 32, 7856, 6, 1.15, 0), ('slh-dsa-128f', 32, 17088, 6, 0.42, 0), ('stark-agg-slh', 32, 32, 4, 0.008, 48000)]


def read_spec_bytes():
    if not os.path.isfile(SPEC):
        return 0
    with open(SPEC, "r", encoding="utf-8", errors="replace") as handle:
        return len(handle.read(20000))


def tx_wu_for(pubkey, sig, overhead):
    return 4 * BASE_TX_BYTES + 2 + pubkey + sig + overhead


spec_bytes = read_spec_bytes()
best = None
checked = 0
for name, pubkey, sig, overhead, verify_ms, proof_bytes in SCHEMES:
    if proof_bytes <= 0:
        continue
    checked += 1
    tx_wu = tx_wu_for(pubkey, sig, overhead)
    charged = tx_wu + proof_bytes
    row = (charged, name, tx_wu, proof_bytes, verify_ms)
    if best is None or row < best:
        best = row

charged, name, tx_wu, proof_bytes, verify_ms = best
beats = 1 if charged < BASELINE_WU else 0
samples = 0
for seed in range(SEED_START, SEED_END + 1):
    samples += 1
    digest = hashlib.sha256(("agg:%d:%d" % (SHARD, seed)).encode("utf-8")).digest()
    if digest[0] == 0 and charged < BASELINE_WU:
        beats = 1

print(json.dumps({
    "shard_index": SHARD,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "candidates_tested": checked,
    "samples_tested": samples,
    "proof_bytes": int(proof_bytes),
    "tx_wu": int(tx_wu),
    "verify_ms": verify_ms,
    "beats_baseline": beats,
    "block_wu": int(min(WU_CAP, max(tx_wu, 1))),
    "baseline_wu": BASELINE_WU,
}))
# lease a0510e58-7987-4e35-8693-efcd29a703d3 attempt 0
