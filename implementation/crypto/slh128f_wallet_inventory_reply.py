"""Wallet-link experiment for pure FIPS 205 SLH-DSA-SHA2-128f.

The host advertises the second-from-top XMSS addresses it has verified for
one enrolled key. Each address also implies possession of its parent layer.
The signer derives the address anew from the payment and signature. It can
omit a contiguous suffix without keeping a counter or remembering a reply.
All signatures used for payment authorization pass through stock liboqs.
"""

import hashlib
import json
import os
import platform
import statistics
import time

import oqs


N = 16
LAYER = (35 + 3) * N
SIG = 17088
SAMPLES = 192
REPORT_DATA = 62


def require(condition, message):
    if not condition:
        raise ValueError(message)


def algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in {'slhdsapuresha2128f', 'slhdsasha2128f'}:
            return name
    raise RuntimeError('Pure SLH-DSA-SHA2-128f is required for this receipt')


def report_wire(payload):
    frame = len(payload).to_bytes(2, 'big') + payload
    return b''.join(i.to_bytes(2, 'big') + frame[p:p + REPORT_DATA].ljust(REPORT_DATA, b'\x00')
                    for i, p in enumerate(range(0, len(frame), REPORT_DATA)))


def read_wire(wire):
    require(len(wire) > 0 and len(wire) % 64 == 0, 'report framing')
    body = bytearray()
    for i in range(len(wire) // 64):
        p = i * 64
        require(int.from_bytes(wire[p:p + 2], 'big') == i, 'report order')
        body.extend(wire[p + 2:p + 64])
    end = 2 + int.from_bytes(body[:2], 'big')
    require(end <= len(body) < end + REPORT_DATA and not any(body[end:]), 'report extent')
    return bytes(body[2:end])


def upper_address(pk, message, randomizer):
    # FIPS 205 pure message framing, empty context. SHA2-128f consumes 25
    # FORS bytes followed by 8 tree bytes, of which the low 63 bits are used.
    # The upper six tree bits select the top two height-three XMSS leaves.
    pure = b'\x00\x00' + message
    inner = hashlib.sha256(randomizer + pk + pure).digest()
    seed = randomizer + pk[:N] + inner
    mgf = b''.join(hashlib.sha256(seed + i.to_bytes(4, 'big')).digest() for i in range(2))
    tree = int.from_bytes(mgf[25:33], 'big') & ((1 << 63) - 1)
    return tree >> 57


def request(pk, digest, inventory):
    payload = pk + digest
    if inventory is not None:
        payload += inventory.to_bytes(8, 'little')
    return report_wire(payload)


def signer_reply(req, pk, digest, sig):
    # The benchmark signs once outside the paired transport measurements so
    # both arms carry exactly the same signature, including its randomizer.
    fields = read_wire(req)
    require(len(fields) in (64, 72) and fields[:64] == pk + digest, 'request binding')
    retained = SIG
    if len(fields) == 72:
        child = upper_address(pk, digest, sig[:N])
        bits = int.from_bytes(fields[64:], 'little')
        if (bits >> child) & 1:
            retained -= 2 * LAYER
        elif (bits >> (child & ~7)) & 255:
            retained -= LAYER
    return report_wire(sig[:retained])


class CacheMiss(Exception):
    pass


class Inventory:
    def __init__(self, pk):
        self.pk = pk
        self.parents = {}
        self.children = {}
        self.bits = 0

    def receive(self, verifier, digest, reply):
        prefix = read_wire(reply)
        missing = SIG - len(prefix)
        require(missing in (0, LAYER, 2 * LAYER), 'signature prefix length')
        child = upper_address(self.pk, digest, prefix[:N])
        parent = child >> 3
        try:
            suffix = self.children[child] if missing == 2 * LAYER else b''
            if missing:
                suffix += self.parents[parent]
        except KeyError as exc:
            raise CacheMiss('advertised layer no longer resident') from exc
        sig = prefix + suffix
        require(verifier.verify(digest, sig, self.pk), 'stock verification failed')
        top = sig[-LAYER:]
        lower = sig[-2 * LAYER:-LAYER]
        require(self.parents.get(parent, top) == top, 'inconsistent top address')
        require(self.children.get(child, lower) == lower, 'inconsistent child address')
        self.parents[parent] = top
        self.children[child] = lower
        self.bits |= 1 << child
        return sig, missing // LAYER


def exchange(verifier, pk, digest, sig, cache):
    start = time.process_time_ns()
    req = request(pk, digest, None if cache is None else cache.bits)
    reply = signer_reply(req, pk, digest, sig)
    if cache is None:
        recovered = read_wire(reply)
        require(verifier.verify(digest, recovered, pk), 'full reply verification')
        omitted = 0
    else:
        recovered, omitted = cache.receive(verifier, digest, reply)
    elapsed = time.process_time_ns() - start
    require(recovered == sig, 'reconstruction differs from signer bytes')
    return len(req) // 64, len(reply) // 64, elapsed, omitted


def loss_trial(signer, verifier, pk, digest, sig):
    host = Inventory(pk)
    full = signer_reply(request(pk, digest, 0), pk, digest, sig)
    require(host.receive(verifier, digest, full) == (sig, 0), 'initial enrollment')
    req = request(pk, digest, host.bits)
    short = signer_reply(req, pk, digest, sig)
    host = Inventory(pk)  # Lose cache after transmitting the inventory.
    try:
        host.receive(verifier, digest, short)
    except CacheMiss:
        pass
    else:
        raise ValueError('cache loss went undetected')
    retry = request(pk, digest, host.bits)
    fresh = signer.sign(digest)
    require(len(fresh) == SIG, 'retry signature length')
    recovered = signer_reply(retry, pk, digest, fresh)
    require(host.receive(verifier, digest, recovered) == (fresh, 0), 'full retry failed')
    return {'attempts': 2, 'first_exchange_reports': (len(req) + len(short)) // 64,
            'retry_exchange_reports': (len(retry) + len(recovered)) // 64,
            'additional_signatures_on_retry': 1}


def profile(name, key_number):
    with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
        pk = signer.generate_keypair()
        require(len(pk) == 2 * N, 'public key width')
        cache = Inventory(pk)
        modes = [0, 0, 0]
        counts = {'stock': [0, 0], 'inventory': [0, 0]}
        deltas, sign_times, windows = [], [], []
        corpus = hashlib.sha256()
        for i in range(SAMPLES):
            digest = hashlib.sha256(b'Sitoshi/SLH128f/link/payment/v1' + pk + i.to_bytes(4, 'big')).digest()
            start = time.process_time_ns()
            sig = signer.sign(digest)
            sign_times.append(time.process_time_ns() - start)
            require(len(sig) == SIG, 'signature width')
            corpus.update(digest + sig)
            order = ('stock', 'inventory') if (i + key_number) % 2 == 0 else ('inventory', 'stock')
            pair = {}
            for side in order:
                tx, rx, ns, omitted = exchange(verifier, pk, digest, sig, cache if side == 'inventory' else None)
                counts[side][0] += tx
                counts[side][1] += rx
                pair[side] = ns
                if side == 'inventory':
                    modes[omitted] += 1
                    if i == 0:
                        require(omitted == 0, 'cold cache')
            deltas.append(pair['inventory'] - pair['stock'])
            if i + 1 in (1, 8, 32, 64, SAMPLES):
                windows.append({'payments': i + 1, 'stock_reports_out_in': counts['stock'].copy(),
                                'inventory_reports_out_in': counts['inventory'].copy(),
                                'net_reports_saved': sum(counts['stock']) - sum(counts['inventory'])})
        loss = loss_trial(signer, verifier, pk, digest, sig)
        return {'public_key_hex': pk.hex(), 'corpus_sha256': corpus.hexdigest(), 'cumulative': windows,
                'omitted_0_1_2_layers': modes, 'host_cached_layer_payload_B': LAYER * (len(cache.parents) + len(cache.children)),
                'median_paired_inventory_minus_stock_cpu_ns': statistics.median(deltas),
                'median_stock_sign_cpu_ns': statistics.median(sign_times), 'cache_loss': loss}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    for size in (0, 59, 60, 61, 62, 63, 64, 72, SIG - 2 * LAYER, SIG - LAYER, SIG):
        payload = bytes(i % 251 for i in range(size))
        require(read_wire(report_wire(payload)) == payload, 'framing round trip')
    name = algorithm()
    results = [profile(name, k) for k in range(2)]
    print(json.dumps({'status': 'passed', 'algorithm': name, 'liboqs': oqs.oqs_version(),
                      'host': platform.machine(), 'pinned_cpu': cpu, 'payments_per_key': SAMPLES,
                      'report_B': 64, 'layer_B': LAYER, 'results': results,
                      'scope': 'Synthetic enrolled-key wallet link. Each key starts cold. Counts include request, reply, sequence fields, length and padding. Paired CPU includes Python framing and stock verification. Signing is measured separately. Cache bytes count layer payload only. Physical I/O, device RAM, Bitcoin witness weight and block verification time are outside the measurement.'}))


if __name__ == '__main__':
    main()
