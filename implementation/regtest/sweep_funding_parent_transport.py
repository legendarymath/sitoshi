"""Measure authenticated funding evidence for restored sweep inputs on private regtest."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_funding_parent_transport.json'
MAGIC = b'psbt' + bytes([255])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


class Reader(io.BytesIO):
    def take(self, size):
        result = self.read(size)
        require(len(result) == size, 'truncated field')
        return result

    def count(self):
        marker = self.take(1)[0]
        if marker < 253:
            return marker
        encoded = bytes([marker]) + self.take({253: 2, 254: 4, 255: 8}[marker])
        value = int.from_bytes(encoded[1:], 'little')
        require(compact(value) == encoded, 'noncanonical CompactSize')
        return value

    def blob(self):
        return self.take(self.count())

    def end(self):
        require(self.read(1) == b'', 'trailing data')


def transaction(raw):
    stream = Reader(raw)
    version = stream.take(4)
    has_witness = raw[4:5] == bytes([0])
    if has_witness:
        require(stream.take(2) == bytes([0, 1]), 'unsupported witness flag')
    body_start = stream.tell()
    inputs = []
    for _ in range(stream.count()):
        txid = stream.take(32)[::-1].hex()
        index = int.from_bytes(stream.take(4), 'little')
        stream.blob()
        stream.take(4)
        inputs.append((txid, index))
    outputs = []
    for _ in range(stream.count()):
        value = int.from_bytes(stream.take(8), 'little')
        outputs.append((value, stream.blob().hex()))
    body_end = stream.tell()
    if has_witness:
        for _ in inputs:
            for _ in range(stream.count()):
                stream.blob()
    stripped = version + raw[body_start:body_end] + stream.take(4)
    stream.end()
    return sha256(sha256(stripped))[::-1].hex(), inputs, outputs, stripped


def blank_psbt_parts(raw):
    stream = Reader(raw)
    require(stream.take(5) == MAGIC, 'PSBT magic')
    require(stream.blob() == bytes([0]), 'expected unsigned transaction')
    _, inputs, outputs, _ = transaction(stream.blob())
    require(stream.blob() == b'', 'unexpected global PSBT field')
    global_map = raw[:stream.tell()]
    require(stream.read() == bytes(len(inputs) + len(outputs)), 'expected empty input and output maps')
    return global_map, inputs, len(outputs)


def inline_psbt(blank, parents):
    global_map, inputs, output_count = blank_psbt_parts(blank)
    maps = [field(bytes([0])) + field(parents[txid]) + bytes(1) for txid, _ in inputs]
    return global_map + b''.join(maps) + bytes(output_count)


def companion(payloads):
    return compact(len(payloads)) + b''.join(field(raw) for raw in payloads)


def review(blank, evidence, enrollment):
    # An independently supplied enrollment binds each outpoint to its expected script.
    # No amounts come from enrollment. The host supplies the PSBT and funding bytes.
    _, inputs, _ = blank_psbt_parts(blank)
    require(len(set(inputs)) == len(inputs), 'duplicate input')
    require(set(inputs) == set(enrollment), 'enrolled outpoints')
    stream = Reader(evidence)
    expected = list(dict.fromkeys(txid for txid, _ in inputs))
    require(stream.count() == len(expected), 'parent count')
    parents = {}
    for expected_txid in expected:
        txid, _, outputs, _ = transaction(stream.blob())
        require(txid == expected_txid, 'parent txid')
        parents[txid] = outputs
    stream.end()
    result = []
    for txid, index in inputs:
        require(index < len(parents[txid]), 'output index')
        value, script = parents[txid][index]
        require(script == enrollment[txid, index], 'enrolled script')
        result.append((value, script))
    return result


def refusal(reason, action):
    try:
        action()
    except ValueError as error:
        require(str(error) == reason, f'expected {reason}, got {error}')
        return reason
    raise AssertionError(f'expected refusal for {reason}')


def money(sat):
    return f'{sat // 100000000}.{sat % 100000000:08d}'


def binary(name, env_name):
    configured = os.environ.get(env_name) or shutil.which(name)
    if configured:
        return configured
    for root in (Path('/opt'), Path('/workspace/sitoshi')):
        for pattern in (f'bitcoin*/bin/{name}', f'bitcoin*/build/bin/{name}', f'bin/{name}'):
            for path in sorted(root.glob(pattern)):
                if os.access(path, os.X_OK):
                    return str(path)
    raise FileNotFoundError(f'set {env_name} to the installed {name} executable')


def fund(call, layout):
    addresses = [call('getnewaddress', '', 'bech32m', wallet='receiver') for _ in range(8)]
    scripts = [call('getaddressinfo', addr, wallet='receiver')['scriptPubKey'] for addr in addresses]
    amounts = [100000 + i * 173 for i in range(8)]
    payments = {addr: money(value) for addr, value in zip(addresses, amounts)}
    if layout == 'shared_parent':
        txid = call('sendmany', '', payments, wallet='payer')
        ids = [txid] * len(addresses)
    else:
        ids = [call('sendtoaddress', addr, amount, wallet='payer') for addr, amount in payments.items()]
    cache = {}
    deposits = []
    for txid, amount, script in zip(ids, amounts, scripts):
        if txid not in cache:
            raw = bytes.fromhex(call('gettransaction', txid, wallet='payer')['hex'])
            decoded_id, _, outputs, stripped = transaction(raw)
            require(decoded_id == txid, 'funding txid differs from Core')
            require(len(stripped) < len(raw), 'fixture requires witnessed funding')
            cache[txid] = (raw, stripped, outputs)
        matches = [i for i, output in enumerate(cache[txid][2]) if output == (amount, script)]
        require(len(matches) == 1, 'funding output match')
        deposits.append(((txid, matches[0]), amount, script))
    require(len(cache) == (1 if layout == 'shared_parent' else 8), 'funding layout')
    return deposits, cache


def measure(call, layout, deposits, cache, destination):
    rows = []
    for count in (1, 2, 4, 8):
        selected = deposits[:count]
        inputs = [{'txid': txid, 'vout': index} for (txid, index), _, _ in selected]
        total = sum(amount for _, amount, _ in selected)
        # Use a zero-fee unsigned transaction to isolate prevout authentication.
        encoded = call('createpsbt', inputs, [{destination: money(total)}])
        blank = base64.b64decode(encoded, validate=True)
        _, actual_inputs, _ = blank_psbt_parts(blank)
        require(actual_inputs == [point for point, _, _ in selected], 'Core input order')
        pins = {point: script for point, _, script in selected}
        expected = [(amount, script) for _, amount, script in selected]
        ids = list(dict.fromkeys(point[0] for point, _, _ in selected))
        full = {txid: cache[txid][0] for txid in ids}
        stripped = [cache[txid][1] for txid in ids]
        baseline = inline_psbt(blank, full)
        decoded = call('decodepsbt', base64.b64encode(baseline).decode('ascii'))
        native = []
        for entry, ((txid, index), _, _) in zip(decoded['inputs'], selected):
            previous = entry['non_witness_utxo']
            require(previous['txid'] == txid, 'Core PSBT parent identity')
            out = previous['vout'][index]
            native.append((int(out['value'] * 100000000), out['scriptPubKey']['hex']))
        require(native == expected, 'Core PSBT prevouts')
        full_bundle = companion(list(full.values()))
        stripped_bundle = companion(stripped)
        for evidence in (full_bundle, stripped_bundle):
            require(review(blank, evidence, pins) == native, 'restored prevouts differ from Core')
        controls = {
            'missing_parent': refusal('parent count', lambda: review(blank, companion(stripped[:-1]), pins)),
            'truncated': refusal('truncated field', lambda: review(blank, stripped_bundle[:-1], pins)),
            'different_script': refusal('enrolled script', lambda: review(blank, stripped_bundle, {**pins, selected[0][0]: '00'})),
        }
        # An intact funding transaction with a changed locktime has a different txid.
        other = stripped[0][:-1] + bytes([stripped[0][-1] ^ 1])
        controls['different_parent'] = refusal('parent txid', lambda: review(blank, companion([other] + stripped[1:]), pins))
        full_bytes = len(blank) + len(full_bundle)
        stripped_bytes = len(blank) + len(stripped_bundle)
        if len(ids) < count:
            require(full_bytes < len(baseline), 'repeated-parent savings')
        require(stripped_bytes < full_bytes, 'witness removal savings')
        rows.append({'layout': layout, 'inputs': count, 'distinct_parents': len(ids),
                     'unsigned_psbt_bytes': len(blank), 'inline_full_psbt_bytes': len(baseline),
                     'psbt_plus_full_companion_bytes': full_bytes, 'psbt_plus_stripped_companion_bytes': stripped_bytes,
                     'bytes_saved_by_full_companion': len(baseline) - full_bytes,
                     'additional_bytes_saved_by_stripping': full_bytes - stripped_bytes,
                     'authenticated_prevout_sum_sat': total, 'refusals': controls})
    return rows


def main():
    from decimal import Decimal
    daemon = binary('bitcoind', 'BITCOIND')
    cli = binary('bitcoin-cli', 'BITCOIN_CLI')
    with tempfile.TemporaryDirectory(prefix='sitoshi-parent-transport-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        with open(Path(datadir) / 'daemon.log', 'wb') as log:
            node = subprocess.Popen([daemon, *options, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002'], stdout=log, stderr=log)
            try:
                def call(method, *args, wallet=None):
                    cmd = [cli, *options, '-rpcwait', '-rpcwaittimeout=30']
                    if wallet:
                        cmd.append(f'-rpcwallet={wallet}')
                    cmd.append(method)
                    cmd.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
                    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
                    if proc.returncode:
                        raise RuntimeError(f'{method}: {proc.stderr.strip()}')
                    text = proc.stdout.strip()
                    try:
                        return json.loads(text, parse_float=Decimal)
                    except json.JSONDecodeError:
                        return text

                version = call('getnetworkinfo')['version']
                require(call('getblockchaininfo')['chain'] == 'regtest', 'chain')
                for wallet in ('payer', 'receiver'):
                    call('createwallet', wallet)
                mining = call('getnewaddress', '', 'bech32m', wallet='payer')
                destination = call('getnewaddress', '', 'bech32m', wallet='receiver')
                call('generatetoaddress', 110, mining)
                rows = []
                for layout in ('shared_parent', 'distinct_parents'):
                    deposits, cache = fund(call, layout)
                    block = call('generatetoaddress', 1, mining)[0]
                    require(set(cache) <= set(call('getblock', block, 1)['tx']), 'funding confirmations')
                    rows.extend(measure(call, layout, deposits, cache, destination))
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()
    require(len(rows) == 8, 'incomplete fixture matrix')
    report = {'schema': 'sitoshi/sweep-funding-parent-transport/1', 'bitcoin_core_version': version,
              'source_sha256': sha256(Path(__file__).read_bytes()).hex(),
              'scope': 'Bitcoin Core PSBT v0 and a benchmark-only companion encoded as CompactSize count followed by length-prefixed transactions in first-input-use order. Each comparison includes the unsigned PSBT once. Independent enrollment supplies outpoints and expected scripts. The offline check authenticates values and scripts against txids. Confirmation, unspentness, pin provisioning, fee-credit assignment and PQ signing require separate evidence.',
              'rows': rows}
    payload = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as temp:
        temp.write(payload)
        temporary = Path(temp.name)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'dataset': DATASET.relative_to(ROOT).as_posix(), 'sha256': sha256(payload).hex(),
                      'core_version': version, 'rows_passed': len(rows),
                      'eight_input_results': [row for row in rows if row['inputs'] == 8]}, sort_keys=True))


if __name__ == '__main__':
    main()
