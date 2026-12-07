#!/usr/bin/env python3
"""Exercise the real v3 CLIs with gate-core's short test-hooks boot configuration."""
import argparse
import contextlib
import http.client
import http.server
import os
from pathlib import Path
import signal
import socket
import sys
import struct
import subprocess as sp
import tempfile
import threading
import time

WEIGHTS = b'Z' * 256 + bytes(range(256)) * 2
PREFIX = b'\xa1kAttestation\xa3iuser_data\xf6enonce\x58\x20'
MIDDLE = b'jpublic_key\x58\x41'


def exact(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part:
            raise EOFError('incomplete NSM request')
        data.extend(part)
    return bytes(data)


def stop(proc):
    if proc.poll() is None:
        proc.kill()
    proc.wait()


def post(address, path, body, headers=None):
    with contextlib.closing(http.client.HTTPConnection(address, timeout=8)) as conn:
        conn.request('POST', path, body, headers or {})
        response = conn.getresponse()
        return response.status, response.read()


def run_case(a, root, case):
    run = root / case
    run.mkdir()
    sockpath = run / 'gate'
    with contextlib.ExitStack() as stack:
        relay = sp.Popen([a.relay, 'gate', '127.0.0.1:0', root/'store', '--unix', sockpath,
                          sys.executable, '-I', __file__, '--terminate', run], stdout=sp.PIPE, text=True)
        stack.callback(stop, relay)
        address = relay.stdout.readline().strip().split()[-1]
        relay_stream = stack.enter_context(socket.socket(socket.AF_UNIX))
        for _ in range(200):
            try:
                relay_stream.connect(str(sockpath))
                break
            except (FileNotFoundError, ConnectionRefusedError):
                # The relay has not bound the path yet, or has bound it and not yet listened.
                if relay.poll() is not None:
                    raise RuntimeError(f'relay exited before accepting the gate: {relay.returncode}')
                time.sleep(.01)
        else:
            raise TimeoutError(f'relay did not start its Unix listener at {sockpath}')
        pairs = [socket.socketpair() for _ in range(2)]
        (beat, hb), (nsm, device) = pairs
        for pair in pairs:
            for s in pair:
                stack.enter_context(s)
        beat.settimeout(8)
        nsm.settimeout(8)
        if case in ('magic', 'length', 'type', 'eof'):
            proxy, stream = socket.socketpair()
            stack.enter_context(proxy)
            stack.enter_context(stream)
        else:
            stream = relay_stream
        inherited = [hb.fileno(), stream.fileno(), device.fileno()]
        engine = root/('no-engine' if case == 'never-started' else 'engine')
        gate = sp.Popen([a.gate, 'ZDR_GATE_NATIVE_HOOK', *map(str, inherited),
                         engine, run/'model', str(os.getuid()), str(os.getgid())],
                        pass_fds=inherited)
        stack.callback(stop, gate)
        (run/'gate.pid').write_text(str(gate.pid))
        hb.close()
        device.close()
        stream.close()
        assert exact(beat, 1) == b'\xb7'
        beat.sendall(b'\xb7')
        assert post(address, '/v3/session', b'short')[0] == 400
        assert post(address, '/v3/req', bytes(1048))[0] == 409
        if stream is not relay_stream:
            with contextlib.closing(http.client.HTTPConnection(address, timeout=8)) as conn:
                conn.request('POST', '/v3/session', bytes(32))
                assert exact(relay_stream, 40) == b'ZG1\x01' + struct.pack('>I', 32) + bytes(32)
                if case == 'eof':
                    proxy.shutdown(socket.SHUT_WR)
                else:
                    header = {'magic': b'BAD\x01', 'type': b'ZG1\x55', 'length': b'ZG1\x01'}[case]
                    proxy.sendall(header + struct.pack('>I', 31 if case == 'length' else 32))
                for _ in range(200):
                    if Path(f'/proc/{gate.pid}/wchan').read_text() in ('do_sys_pause', '__do_sys_pause'):
                        break
                    time.sleep(.01)
                else:
                    raise AssertionError('gate did not pause on malformed frame')
                relay_stream.close()
                assert conn.getresponse().status == 502
                assert relay.wait(timeout=20) != 0 and gate.wait(timeout=3) == -signal.SIGKILL
            print(case, 'PASS', flush=True)
            return
        phases = []
        prior = []
        stored = []

        class Proxy(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                data = self.rfile.read(int(self.headers['Content-Length']))
                op = self.path.split('/')[-1]
                phases.append(op)
                headers = {'X-Weights-Id': self.headers['X-Weights-Id']} if op == 'load' else {}
                if op == 'load' and case == 'forged-load':
                    data = data[:-1] + bytes([data[-1] ^ 1])
                if op == 'req':
                    stored.append((run/'model').read_bytes())
                    if not prior:
                        assert post(address, self.path, (1).to_bytes(8, 'big') + data[8:])[0] == 502
                    else:
                        assert post(address, self.path, prior[-1])[0] == 502
                    prior.append(data)
                if op == 'end':
                    assert (run/'model').read_bytes() == (root/'weights').read_bytes()
                status, result = post(address, self.path, data, headers)
                if op == 'load' and case == 'ready-tag':
                    result = result[:-1] + bytes([result[-1] ^ 1])
                if op == 'req' and case == 'rep-counter':
                    result = (1).to_bytes(8, 'big') + result[8:]
                self.send_response(status)
                self.send_header('Content-Length', str(len(result)))
                self.end_headers()
                self.wfile.write(result)

            def log_message(self, *args):
                pass

        server = stack.enter_context(http.server.HTTPServer(('127.0.0.1', 0), Proxy))
        thread = threading.Thread(target=server.serve_forever, kwargs={'poll_interval': .02})
        thread.start()
        stack.callback(thread.join)
        stack.callback(server.shutdown)
        cred = bytearray((root/'credential').read_bytes())
        if case == 'wrong-key':
            cred[-1] ^= 1
        (run/'cred').write_bytes(cred)
        record = bytearray((root/'record').read_bytes())
        if case == 'bad-record':
            record[-1] ^= 1
        (run/'record').write_bytes(record)
        prompts = [p for n in range(2) for p in (root/'sys', root/'user', run/f'frame{n}')]
        executable = a.release_client if case == 'test-root' else a.client
        client = sp.Popen([executable, 'session', f'http://127.0.0.1:{server.server_port}',
                           root/'auditor', run/'record', run/'cred', *prompts],
                          stdout=sp.PIPE, stderr=sp.PIPE)
        stack.callback(stop, client)
        assert exact(nsm, len(PREFIX)) == PREFIX
        nonce = exact(nsm, 32)
        assert exact(nsm, len(MIDDLE)) == MIDDLE
        pk = exact(nsm, 65)
        variant = case if case in ('nonce', 'point', 'pcr2', 'pcr8', 'zero8') else 'ok'
        doc = sp.check_output([a.signer, variant], input=nonce+pk)
        nsm.sendall(struct.pack('>I', len(doc)) + doc)
        out, err = client.communicate(timeout=45)
        if case in ('ok', 'zero8', 'never-started'):
            assert client.returncode == 0, err
            assert phases == ['session', 'load', 'req', 'req', 'end']
            assert relay.wait(timeout=20) == 0 and gate.wait(timeout=3) == -signal.SIGKILL
            # The gate holds the weights from READY and truncates them in its terminal cleanup.
            assert stored == [WEIGHTS] * 2 and (run/'model').read_bytes() == b'', 'END must truncate /m'
            # Replay reads the client's own weights: the gate's copy is empty by now.
            replay = [a.client, 'replay', '--cutoff-ms', '1500', root/'engine', root/'weights', root/'tokenizer',
                      root/'sys', root/'user', run/'frame0']
            if case == 'never-started':
                # The gate cannot execute its engine. Each reply is N, and the session goes on to END.
                assert (run/'frame0').read_bytes() == b'ZR3N'.ljust(13857, b'\0'), out
                assert (run/'frame1').read_bytes() == (run/'frame0').read_bytes()
                for n in range(2):
                    assert b'request %d ending N truncated false bytes 0 (never started)\n' % n in out, out
                refused = sp.run(replay, capture_output=True, timeout=5)
                assert refused.returncode == 1 and b'FRAME has ending N' in refused.stderr, refused
                print(case, 'PASS', flush=True)
                return
            expected = b'ZR30\0' + struct.pack('>I', 7) + b'A  \nok\n'
            assert (run/'frame0').read_bytes() == expected.ljust(13857, b'\0'), out
            assert (run/'frame1').read_bytes() == (run/'frame0').read_bytes()
            sp.run(replay, check=True, timeout=5, stdout=sp.PIPE)
            (run/'frame0').write_bytes(expected.replace(b'ok', b'no').ljust(13857, b'\0'))
            assert sp.run(replay, capture_output=True, timeout=5).returncode != 0
        else:
            assert client.returncode != 0 and not (run/'frame0').exists(), (phases, err)
            if case in ('forged-load', 'wrong-key'):
                assert phases == ['session', 'load'] and b'HTTP 502' in err
                assert relay.wait(timeout=20) == 0 and gate.wait(timeout=3) == -signal.SIGKILL
            elif case == 'ready-tag':
                assert phases == ['session', 'load'] and b'authentication failed' in err
            elif case == 'rep-counter':
                assert phases == ['session', 'load', 'req'] and b'REP counter' in err
            else:
                assert phases == ['session'], (phases, err)
    print(case, 'PASS', flush=True)


def terminate(run):
    # The test gate belongs to this run. Require the specified terminal pause
    # before killing it so a successful END cannot hide an authentication failure.
    pid = int((run/'gate.pid').read_text())
    for _ in range(200):
        if Path(f'/proc/{pid}/wchan').read_text() in ('do_sys_pause', '__do_sys_pause'):
            os.kill(pid, signal.SIGKILL)
            return
        time.sleep(.01)
    raise AssertionError('gate did not reach its terminal pause')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--terminate':
        terminate(Path(sys.argv[2]))
        sys.exit(0)
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('client', 'relay', 'signer', 'gate', 'work'):
        p.add_argument(name, type=Path)
    p.add_argument('--release-client', type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory(dir=a.work) as temp:
        root = Path(temp)
        sp.run(['cc', '-O2', Path(__file__).with_name('echo.c'), '-o', root/'engine'], check=True)
        sp.run([a.signer, 'record', root], check=True)
        (root/'sys').write_bytes(b'A\0\n')
        (root/'user').write_bytes(b'ok')
        (root/'tokenizer').touch()
        (root/'weights').write_bytes(WEIGHTS)
        sealed = sp.check_output([a.client, 'seal-weights', root/'weights', root/'store', root/'credential'])
        chunks = sorted((root/'store'/sealed.decode().strip()).iterdir())
        assert [(f.name, f.stat().st_size) for f in chunks] == [('0000', 528), ('0001', 272)]
        sealer = [a.client, 'seal-weights', '-', root/'store', root/'another-credential']
        for invalid in (WEIGHTS[:-1], WEIGHTS + b'x'):
            assert sp.run(sealer, input=invalid, capture_output=True).returncode != 0
            assert not (root/'another-credential').exists()
            assert len(list((root/'store').iterdir())) == 1
        other_id = sp.check_output(sealer, input=WEIGHTS)
        assert other_id != sealed
        assert (root/'credential').read_bytes()[16:] != (root/'another-credential').read_bytes()[16:]
        for case in ('magic', 'length', 'type', 'eof', 'forged-load', 'wrong-key', 'ready-tag', 'rep-counter', 'bad-record',
                     'nonce', 'point', 'pcr2', 'pcr8', 'ok', 'zero8', 'never-started'):
            run_case(a, root, case)
        if a.release_client:
            run_case(a, root, 'test-root')
        for line, ending in [('exit1', '1'), ('other', 'E'), ('signal', 'S'), ('wait', 'K')]:
            (root/'user').write_text(line)
            frame = b'ZR3' + ending.encode() + bytes([0]) + struct.pack('>I', 4) + b'A  \n'
            (root/'expected').write_bytes(frame.ljust(13857, b'\0'))
            sp.run([a.release_client or a.client, 'replay', '--cutoff-ms', '200', root/'engine',
                    root/'weights', root/'tokenizer', root/'sys', root/'user', root/'expected'],
                   check=True, timeout=4)
        print('replay ending and cutoff cases PASS')

        def replay(engine, frame):
            (root/'expected').write_bytes(frame.ljust(13857, b'\0'))
            return sp.run([a.release_client or a.client, 'replay', '--cutoff-ms', '200', engine,
                           root/'weights', root/'tokenizer', root/'sys', root/'user', root/'expected'],
                          capture_output=True, timeout=4)
        # A stand-in that records that it ran, then exits 0 with no output.
        ran = root/'ran'
        sp.run(['cc', '-x', 'c', '-', '-o', root/'marker', f'-DRAN="{ran}"'], check=True,
               input=b'#include <stdio.h>\nint main(void) { return !fopen(RAN, "w"); }\n')
        result = replay(root/'marker', b'ZR30')
        assert result.returncode == 0 and ran.exists(), result
        ran.unlink()
        # An N frame records no run: replay refuses it and launches nothing. A malformed one is invalid.
        for frame, message in [(b'ZR3N', b'FRAME has ending N'), (b'ZR3N\1', b'invalid ZR3')]:
            for engine in (root/'marker', root/'no-engine'):
                result = replay(engine, frame)
                assert result.returncode == 1 and message in result.stderr and not result.stdout, result
                assert not ran.exists()
        # A RUNQ that cannot be launched is an error. It is not an N frame, and not a frame that differs.
        for engine, cause in [(root/'no-engine', b'No such file or directory'), (root/'tokenizer', b'Permission denied')]:
            result = replay(engine, b'ZR30')
            assert result.returncode == 1 and cause in result.stderr and not result.stdout, result
            assert b'differs' not in result.stderr, result
        # RUNQ is a path: a bare name is not looked up, although `true` would match this frame.
        result = replay('true', b'ZR30')
        assert result.returncode == 1 and b"RUNQ must be a path that contains '/'" in result.stderr, result
        print('replay refusal and launch failure cases PASS')
