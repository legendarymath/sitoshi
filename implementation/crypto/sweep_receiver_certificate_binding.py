"""Check an enrolled receiver certificate before disclosing sweep identifiers.

Both TLS gateways deliberately serve the same Bitcoin Core regtest node. Gateway
identity is the only variable in the pin test. A subsequent mempool insertion
changes the answer at the selected gateway without changing its identity or tip.
"""

import base64
from contextlib import ExitStack, contextmanager
from decimal import Decimal
import hashlib
import hmac
import http.client
import json
from pathlib import Path
import shutil
import socket
import socketserver
import ssl
import subprocess
import tempfile
import threading
import time


HOST = '127.0.0.1'
VERIFY = 'python3 implementation/crypto/sweep_receiver_certificate_binding.py'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def certificates(directory):
    config = directory / 'cert.cnf'
    config.write_text('''[req]
prompt = no
distinguished_name = dn
[dn]
CN = Sitoshi regtest CA
[root]
basicConstraints = critical,CA:TRUE,pathlen:0
keyUsage = critical,keyCertSign,cRLSign
subjectKeyIdentifier = hash
[leaf]
basicConstraints = critical,CA:FALSE
keyUsage = critical,digitalSignature,keyEncipherment
extendedKeyUsage = serverAuth
subjectAltName = IP:127.0.0.1
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always
''', encoding='ascii')

    def openssl(*args):
        run = subprocess.run(['openssl', *args], cwd=directory, capture_output=True, text=True, timeout=30)
        require(run.returncode == 0, f'openssl {args[0]} failed: {run.stderr[-1200:]}')

    openssl('req', '-new', '-x509', '-newkey', 'rsa:2048', '-nodes', '-sha256', '-days', '2', '-config', 'cert.cnf', '-extensions', 'root', '-keyout', 'root.key', '-out', 'root.pem')
    pins = {}
    for serial, name in enumerate(('receiver', 'other'), start=2):
        openssl('req', '-new', '-newkey', 'rsa:2048', '-nodes', '-config', 'cert.cnf', '-subj', '/CN=loopback-gateway', '-keyout', name + '.key', '-out', name + '.csr')
        openssl('x509', '-req', '-in', name + '.csr', '-CA', 'root.pem', '-CAkey', 'root.key', '-set_serial', str(serial), '-days', '2', '-sha256', '-extfile', 'cert.cnf', '-extensions', 'leaf', '-out', name + '.pem')
        openssl('verify', '-CAfile', 'root.pem', '-purpose', 'sslserver', '-verify_ip', HOST, name + '.pem')
        # Enrollment reads the provisioned certificate, independently of the connection.
        der = ssl.PEM_cert_to_DER_cert((directory / (name + '.pem')).read_text('ascii'))
        pins[name] = hashlib.sha256(der).digest()
    require(pins['receiver'] != pins['other'], 'gateway certificates must differ')
    return pins


@contextmanager
def core_node(directory):
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind is required on PATH')
    directory.mkdir()
    with socket.socket() as probe:
        probe.bind((HOST, 0))
        port = probe.getsockname()[1]
    cookie = directory / 'regtest' / '.cookie'

    def rpc(method, *params, wallet=False):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection(HOST, port, timeout=20)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': params})
            conn.request('POST', '/wallet/survey' if wallet else '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            answer = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if answer['error'] is not None:
            raise RuntimeError(f'{method}: {answer["error"]}')
        return answer['result']

    args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-listen=0', '-discover=0', '-dnsseed=0', '-connect=0', '-server=1', '-fallbackfee=0.0002', '-printtoconsole=0']
    proc = subprocess.Popen(args)
    try:
        deadline = time.monotonic() + 40
        while True:
            require(proc.poll() is None, 'private regtest node exited during startup')
            try:
                network = rpc('getnetworkinfo')
                break
            except (OSError, RuntimeError, http.client.HTTPException) as exc:
                if time.monotonic() >= deadline:
                    raise RuntimeError('private regtest RPC failed to start') from exc
                time.sleep(0.1)
        require(280000 <= network['version'] < 290000, f'expected Bitcoin Core 28, got {network["subversion"]}')
        yield rpc, network['subversion']
    finally:
        if proc.poll() is None:
            proc.terminate()
        try:
            proc.wait(timeout=20)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)


def signed_child(rpc):
    rpc('createwallet', 'survey')
    def address():
        return rpc('getnewaddress', '', 'bech32', wallet=True)
    rpc('generatetoaddress', 101, address())
    deposit = address()
    parent = rpc('sendtoaddress', deposit, 1, wallet=True)
    outputs = rpc('getrawtransaction', parent, True)['vout']
    matches = [out for out in outputs if out['scriptPubKey'].get('address') == deposit]
    require(len(matches) == 1 and matches[0]['value'] == 1, 'unexpected funding output')
    raw = rpc('createrawtransaction', [{'txid': parent, 'vout': matches[0]['n']}], {address(): '0.99998000'})
    signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
    require(signed['complete'], 'wallet could not sign child')
    tx = rpc('decoderawtransaction', signed['hex'])
    fee = Decimal(str(matches[0]['value'])) - sum(Decimal(str(out['value'])) for out in tx['vout'])
    record = {'txid': tx['txid'], 'wtxid': tx['hash'], 'vsize': tx['vsize'], 'fee_sat': int(fee * 100000000)}
    return parent, signed['hex'], record


def snapshot(rpc, parent, child):
    def marker():
        return rpc('getbestblockhash'), rpc('getrawmempool', False, True)['mempool_sequence']
    tip, sequence = marker()
    descendants = rpc('getmempooldescendants', parent, True)
    require(marker() == (tip, sequence), 'receiver changed during fixture read')
    entry = descendants.get(child)
    record = None
    if entry is not None:
        record = {'txid': child, 'wtxid': entry['wtxid'], 'vsize': entry['vsize'], 'fee_sat': int(Decimal(str(entry['fees']['base'])) * 100000000)}
    return {'tip': tip, 'sequence': sequence, 'child': record}


@contextmanager
def gateway(directory, name, rpc):
    tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    tls.load_cert_chain(directory / (name + '.pem'), directory / (name + '.key'))
    requests = []
    errors = []

    class Handler(socketserver.BaseRequestHandler):
        def handle(self):
            try:
                self.request.settimeout(10)
                with tls.wrap_socket(self.request, server_side=True) as channel, channel.makefile('rb') as stream:
                    line = stream.readline(4097)
                    if not line:
                        return
                    require(len(line) <= 4096 and line.endswith(b'\n'), 'incomplete request')
                    request = json.loads(line)
                    requests.append(request)
                    if request == {'op': 'ping'}:
                        result = {'ok': True}
                    else:
                        require(request['op'] == 'child', 'unexpected operation')
                        result = snapshot(rpc, request['parent'], request['child'])
                    channel.sendall(json.dumps(result).encode() + b'\n')
            except Exception as exc:
                errors.append(repr(exc))

    with socketserver.TCPServer((HOST, 0), Handler) as server:
        worker = threading.Thread(target=server.serve_forever, kwargs={'poll_interval': 0.05}, daemon=True)
        worker.start()
        try:
            yield server.server_address, requests
        finally:
            server.shutdown()
            worker.join()
            require(not errors, f'{name} gateway errors: {errors}')


class PinMismatch(Exception):
    pass


def read_pinned(endpoint, tls, enrolled, request):
    with socket.create_connection(endpoint, timeout=10) as raw:
        with tls.wrap_socket(raw, server_hostname=HOST) as channel:
            observed = hashlib.sha256(channel.getpeercert(binary_form=True)).digest()
            if not hmac.compare_digest(observed, enrolled):
                raise PinMismatch('receiver certificate differs from enrollment')
            # The application write uses the very socket whose certificate was checked.
            channel.sendall(json.dumps(request).encode() + b'\n')
            with channel.makefile('rb') as stream:
                return json.loads(stream.readline(4096))


def main():
    with tempfile.TemporaryDirectory(prefix='survey-rb7r-') as tmp:
        directory = Path(tmp)
        pins = certificates(directory)
        tls = ssl.create_default_context(cafile=str(directory / 'root.pem'))
        require(tls.check_hostname and tls.verify_mode == ssl.CERT_REQUIRED, 'server authentication disabled')
        with core_node(directory / 'node') as (rpc, version):
            parent, raw, journal = signed_child(rpc)
            query = {'op': 'child', 'parent': parent, 'child': journal['txid']}
            with ExitStack() as stack:
                receiver, receiver_requests = stack.enter_context(gateway(directory, 'receiver', rpc))
                other, other_requests = stack.enter_context(gateway(directory, 'other', rpc))
                try:
                    read_pinned(other, tls, pins['receiver'], query)
                except PinMismatch:
                    pass
                else:
                    raise RuntimeError('wrong gateway passed the receiver pin')
                ping = {'op': 'ping'}
                require(read_pinned(other, tls, pins['other'], ping) == {'ok': True}, 'other gateway failed its positive control')
                before = read_pinned(receiver, tls, pins['receiver'], query)
                require(before['child'] is None, 'child already present before broadcast')
                require(rpc('sendrawtransaction', raw) == journal['txid'], 'broadcast child differs from journal')
                after = read_pinned(receiver, tls, pins['receiver'], query)
            require(other_requests == [ping], f'unexpected requests at other gateway: {other_requests}')
            require(receiver_requests == [query, query], 'selected gateway did not receive both reads')
            require(before['tip'] == after['tip'], 'tip changed between reads')
            require(after['sequence'] > before['sequence'], 'mempool insertion did not advance sequence')
            require(after['child'] == journal, 'receiver entry differs from signed child')
            print(json.dumps({'result': 'PASS', 'core': version, 'other_gateway_operations': [req['op'] for req in other_requests], 'selected_gateway_operations': [req['op'] for req in receiver_requests], 'before': before, 'after': after, 'journal': journal, 'scope': 'Two local TLS gateways with independently provisioned leaf pins and one honest Core backend. The mempool marker was checked across one child insertion. A later broadcast requires a new admission decision.', 'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
