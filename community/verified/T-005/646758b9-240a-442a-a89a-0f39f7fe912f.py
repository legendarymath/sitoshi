import hashlib
import json
import os

SEED_START = 19010000
SEED_END = 19019999
SHARD = 1901
WU_CAP = 4000000
COINBASE_WU = 2000
BASE_TX_BYTES = 137
RATIO_LIMIT = 1.2
SPEC = "/repo/implementation/consensus/block_weight_sim.py"
SCHEMES = [('bip340-schnorr', 0, 64, 2, 0.045, 0), ('fn-dsa-512', 897, 666, 6, 0.08, 0), ('hybrid-schnorr-fndsa', 929, 730, 8, 0.125, 0), ('ml-dsa-44', 1312, 2420, 6, 0.14, 0), ('xmss-wots-utxo', 64, 2500, 6, 0.45, 0), ('slh-dsa-128s', 32, 7856, 6, 1.15, 0), ('slh-dsa-128f', 32, 17088, 6, 0.42, 0), ('stark-agg-slh', 32, 32, 4, 0.008, 48000)]


def read_spec_bytes():
    if not os.path.isfile(SPEC):
        return 0
    with open(SPEC, "r", encoding="utf-8", errors="replace") as handle:
        return len(handle.read(20000))


def block_for(pubkey, sig, overhead, verify_ms, proof_bytes):
    witness = 2 + pubkey + sig + overhead
    tx_wu = 4 * BASE_TX_BYTES + witness
    usable = WU_CAP - COINBASE_WU - proof_bytes
    if tx_wu <= 0 or usable < tx_wu:
        return tx_wu, 0.0, 0
    count = usable // tx_wu
    return tx_wu, count * verify_ms, count


spec_bytes = read_spec_bytes()
honest_ms = 0.0
rows = []
for name, pubkey, sig, overhead, verify_ms, proof_bytes in SCHEMES:
    tx_wu, total_ms, count = block_for(pubkey, sig, overhead, verify_ms, proof_bytes)
    rows.append((name, tx_wu, total_ms, count))
    if name == "bip340-schnorr":
        honest_ms = total_ms

best_name = ""
best_ratio = 0.0
best_wu = 0
best_ms = 0.0
for name, tx_wu, total_ms, count in rows:
    ratio = total_ms / honest_ms if honest_ms else 0.0
    charged = min(WU_CAP, tx_wu * count + COINBASE_WU)
    if ratio > best_ratio:
        best_name = name
        best_ratio = ratio
        best_wu = charged
        best_ms = total_ms

mixes = 0
mix_peak = 0.0
for seed in range(SEED_START, SEED_END + 1):
    mixes += 1
    digest = hashlib.sha256(("r68:%d:%d" % (SHARD, seed)).encode("utf-8")).digest()
    left = WU_CAP - COINBASE_WU
    spent_ms = 0.0
    for offset in range(4):
        choice = rows[digest[offset] % len(rows)]
        tx_wu = choice[1]
        if tx_wu <= 0 or left < tx_wu:
            continue
        fit = min(left // tx_wu, 1 + digest[offset + 4])
        left -= fit * tx_wu
        spent_ms += fit * (choice[2] / choice[3] if choice[3] else 0.0)
    ratio = spent_ms / honest_ms if honest_ms else 0.0
    if ratio > mix_peak:
        mix_peak = ratio

peak = best_ratio if best_ratio >= mix_peak else mix_peak
print(json.dumps({
    "shard_index": SHARD,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "schemes_tested": len(rows),
    "mixes_tested": mixes,
    "block_wu": int(best_wu),
    "normalized_work_ratio": round(peak, 6),
    "exploit_found": 1 if peak > RATIO_LIMIT else 0,
    "honest_verify_ms": round(honest_ms, 4),
    "peak_verify_ms": round(best_ms if best_ratio >= mix_peak else mix_peak * honest_ms, 4),
}))
# lease 400914e4-089d-4d4f-bccf-f9ad261f8d0f attempt 0
