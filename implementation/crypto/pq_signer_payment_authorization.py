"""Wallet payment authorization for a single retained R6.10 signature.

This guard runs after prevout authentication and before signature release. The
caller must derive the inputs, outputs, signing index and decoded hash type
from the same immutable transaction context it passes to the signer. Approval
objects come from the trusted wallet UI. This module checks payment and fee
promises. Script ownership, spend-path review and signature verification are
separate caller responsibilities.

The ordinary screen promises the exact transaction fee and all reviewed
outputs. The paired-payment screen promises one output and shows how much
of this input remains unallocated. Other displayed outputs, including change,
receive no guarantee from that signature. Never add paired-payment receipts
across inputs to infer a fee. Turn 298 treats joint retention separately.
"""
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path


MAX_MONEY = 21_000_000 * 100_000_000
DEFAULT, ALL, ACP_NONE, ACP_SINGLE = 0x00, 0x01, 0x82, 0x83
MODES = (DEFAULT, ALL, 0x02, 0x03, 0x81, ACP_NONE, ACP_SINGLE)


class Refusal(ValueError):
    pass


@dataclass(frozen=True)
class Coin:
    outpoint: bytes  # Wire-order txid and uint32 output index.
    amount: int


@dataclass(frozen=True)
class Payment:
    amount: int
    script_pubkey: bytes


@dataclass(frozen=True)
class ExactApproval:
    signing_coin: Coin
    inputs: tuple
    outputs: tuple  # Ordered, including change and repeated payments.
    fee: int


@dataclass(frozen=True)
class PairedApproval:
    signing_coin: Coin
    payment: Payment  # The only output promised on this approval screen.
    max_unallocated: int


def money(value):
    return type(value) is int and 0 <= value <= MAX_MONEY


def reviewed_fee(inputs, outputs):
    if type(inputs) is not tuple or type(outputs) is not tuple or not inputs or not outputs:
        raise Refusal('incomplete transaction view')
    for coin in inputs:
        if type(coin) is not Coin or type(coin.outpoint) is not bytes or len(coin.outpoint) != 36 or not money(coin.amount):
            raise Refusal('invalid spent coin')
    if len({coin.outpoint for coin in inputs}) != len(inputs):
        raise Refusal('duplicate outpoint')
    for output in outputs:
        if type(output) is not Payment or type(output.script_pubkey) is not bytes or not money(output.amount):
            raise Refusal('invalid output')
    spent = sum(coin.amount for coin in inputs)
    paid = sum(output.amount for output in outputs)
    if spent > MAX_MONEY or paid > spent:
        raise Refusal('invalid transaction totals')
    return spent - paid


def authorize(inputs, outputs, index, mode, approval):
    fee = reviewed_fee(inputs, outputs)
    if type(index) is not int or not 0 <= index < len(inputs):
        raise Refusal('invalid signing index')
    if type(mode) is not int or mode not in MODES:
        raise Refusal('unknown hash mode')
    if mode == ACP_NONE:
        raise Refusal('signature binds no payment and permits other inputs to change')
    if type(approval) not in (ExactApproval, PairedApproval) or inputs[index] != approval.signing_coin:
        raise Refusal('signing coin differs from approval')
    if type(approval) is ExactApproval:
        if mode not in (DEFAULT, ALL):
            raise Refusal('signature cannot promise the exact transaction fee')
        if not money(approval.fee) or (inputs, outputs, fee) != (approval.inputs, approval.outputs, approval.fee):
            raise Refusal('transaction differs from exact approval')
        return {'promise': 'all reviewed outputs and exact fee', 'exact_fee_sat': fee}
    if mode != ACP_SINGLE:
        raise Refusal('paired approval requires ANYONECANPAY|SINGLE')
    if index >= len(outputs) or outputs[index] != approval.payment or outputs[index].amount == 0:
        raise Refusal('matched payment missing or changed')
    residual = inputs[index].amount - outputs[index].amount
    # This screen supports a payment funded entirely by this coin. A larger
    # matched output would require a different explanation of joint funding.
    if not money(approval.max_unallocated) or not 0 <= residual <= approval.max_unallocated:
        raise Refusal('input value outside the paired approval')
    return {'promise': 'matched payment only', 'matched_amount_sat': outputs[index].amount,
            'matched_script_hex': outputs[index].script_pubkey.hex(),
            'unallocated_from_this_input_sat': residual, 'reviewed_transaction_fee_sat': fee,
            'exact_fee_sat': None, 'other_outputs_guaranteed': False}


def self_test():
    # Synthetic wallet units. The fee and residual are deliberately different.
    a = Coin(bytes(36), 100)
    b = Coin(bytes([1]) * 36, 20)
    pay = Payment(70, b'\x51')
    change = Payment(45, b'\x52')
    ins, outs = (a, b), (pay, change)
    exact = ExactApproval(a, ins, outs, 5)
    pair = PairedApproval(a, pay, 30)
    refusals = {}

    def refuses(name, reason, *args):
        try:
            authorize(*args)
        except Refusal as exc:
            assert str(exc) == reason, (name, str(exc))
            refusals[name] = reason
            return
        raise AssertionError(name + ' was authorized')

    for mode in MODES:
        if mode in (DEFAULT, ALL):
            assert authorize(ins, outs, 0, mode, exact)['exact_fee_sat'] == 5
        else:
            reason = ('signature binds no payment and permits other inputs to change' if mode == ACP_NONE
                      else 'signature cannot promise the exact transaction fee')
            refuses('ordinary_' + hex(mode), reason, ins, outs, 0, mode, exact)
    for mode in MODES:
        if mode != ACP_SINGLE:
            reason = ('signature binds no payment and permits other inputs to change' if mode == ACP_NONE
                      else 'paired approval requires ANYONECANPAY|SINGLE')
            refuses('pair_' + hex(mode), reason, ins, outs, 0, mode, pair)

    receipt = authorize(ins, outs, 0, ACP_SINGLE, pair)
    assert receipt == {'promise': 'matched payment only', 'matched_amount_sat': 70,
                       'matched_script_hex': '51', 'unallocated_from_this_input_sat': 30,
                       'reviewed_transaction_fee_sat': 5, 'exact_fee_sat': None,
                       'other_outputs_guaranteed': False}
    # The paired screen must match the output at the actual signing index.
    assert authorize((b, a), (change, pay), 1, ACP_SINGLE, pair) == receipt
    refuses('payment_at_wrong_index', 'matched payment missing or changed',
            (b, a), outs, 1, ACP_SINGLE, pair)
    refuses('amount_matches_script_differs', 'matched payment missing or changed',
            ins, (Payment(70, b'\x53'), change), 0, ACP_SINGLE, pair)
    refuses('script_matches_amount_differs', 'matched payment missing or changed',
            ins, (Payment(69, pay.script_pubkey), change), 0, ACP_SINGLE, pair)
    refuses('missing_matched_output', 'matched payment missing or changed',
            (b, a), (pay,), 1, ACP_SINGLE, pair)
    refuses('cap_one_sat_short', 'input value outside the paired approval',
            ins, outs, 0, ACP_SINGLE, replace(pair, max_unallocated=29))
    refuses('same_value_different_coin', 'signing coin differs from approval',
            (Coin(bytes([2]) * 36, 100), b), outs, 0, ACP_SINGLE, pair)
    refuses('changed_change_script_same_fee', 'transaction differs from exact approval',
            ins, (pay, Payment(45, b'\x53')), 0, DEFAULT, exact)
    refuses('wrong_displayed_fee', 'transaction differs from exact approval',
            ins, outs, 0, ALL, replace(exact, fee=6))
    refuses('duplicate_funding_coin', 'duplicate outpoint', (a, a), outs, 0, DEFAULT, exact)
    refuses('unknown_mode', 'unknown hash mode', ins, outs, 0, 0x80, exact)
    return {'paired_receipt_synthetic': receipt, 'refusals': refusals}


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    evidence = root / 'implementation/redteam/r610_hash_type_value_at_risk.py'
    pin = sha256(evidence.read_bytes()).hexdigest()
    if pin != 'b147e34abe7d8bfe583ba2347eb2baa82b3aa24deae4e76734b68346e81216af':
        raise RuntimeError('Turn 297 source identity changed; review before using this receipt')
    if not __debug__:
        raise RuntimeError('self-test requires Python assertions')
    print(json.dumps(dict(self_test(), turn297_source_sha256=pin), sort_keys=True))
