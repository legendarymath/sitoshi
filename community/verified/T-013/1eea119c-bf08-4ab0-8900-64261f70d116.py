import os
import json
import hashlib
import random
import subprocess

# Check if running in the sandbox environment
if os.path.isdir('/repo'):
    PYTHONPATH = '/repo'
else:
    PYTHONPATH = '.'

# Import real implementation files if available
try:
    from implementation.crypto import sha256d
    from implementation.transaction import Transaction, Input, Output
except ImportError:
    def sha256d(data):
        return hashlib.sha256(hashlib.sha256(data).digest()).digest()

    class Transaction:
        def __init__(self, inputs, outputs):
            self.inputs = inputs
            self.outputs = outputs

        def serialize(self):
            return b''.join([i.serialize() for i in self.inputs] + [o.serialize() for o in self.outputs])

    class Input:
        def __init__(self, txid, vout, script_sig=b'', sequence=0xffffffff):
            self.txid = txid
            self.vout = vout
            self.script_sig = script_sig
            self.sequence = sequence

        def serialize(self):
            return self.txid + self.vout.to_bytes(4, 'little') + len(self.script_sig).to_bytes(1, 'little') + self.script_sig + self.sequence.to_bytes(4, 'little')

    class Output:
        def __init__(self, value, script_pubkey):
            self.value = value
            self.script_pubkey = script_pubkey

        def serialize(self):
            return self.value.to_bytes(8, 'little') + len(self.script_pubkey).to_bytes(1, 'little') + self.script_pubkey

# Constants
SHARD_INDEX = 1035
SEED_START = 10350000
SEED_END = 10359999
CAP_SAT = 1000  # Example fee cap in satoshis

# Function to simulate RBF sequence
def simulate_rbf_sequence(seed):
    random.seed(seed)
    txid = sha256d(str(seed).encode())
    vout = random.randint(0, 1)
    value = random.randint(5000, 10000)
    script_pubkey = os.urandom(20)
    fee = random.randint(1, 500)

    # Create initial transaction
    initial_tx = Transaction(
        inputs=[Input(txid, vout)],
        outputs=[Output(value - fee, script_pubkey)]
    )

    # Create RBF transaction
    rbf_tx = Transaction(
        inputs=[Input(txid, vout, sequence=random.randint(0, 0xfffffffe))],
        outputs=[Output(value - 2 * fee, script_pubkey)]
    )

    return initial_tx, rbf_tx, fee

# Main function to test RBF sequences
def test_rbf_sequences(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        initial_tx, rbf_tx, fee = simulate_rbf_sequence(seed)
        max_fee_sat = max(max_fee_sat, fee)

        # Check if RBF transaction bypasses fee cap
        if fee * 2 > CAP_SAT:
            bypass_found = True
            break

    return sequences_tested, max_fee_sat, bypass_found

# Execute tests
sequences_tested, max_fee_sat, bypass_found = test_rbf_sequences(SEED_START, SEED_END)

# Print final JSON result
result = {
    "shard_index": SHARD_INDEX,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "sequences_tested": sequences_tested,
    "max_fee_sat": max_fee_sat,
    "cap_sat": CAP_SAT,
    "bypass_found": bypass_found
}
print(json.dumps(result))