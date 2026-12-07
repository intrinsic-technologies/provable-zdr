#!/usr/bin/env python3
"""Exercise a gate EIF under the pinned nitro-enclave machine.

minor EIF OUT: use the measurement PID 1 from tests/tools/gate-nsm-minor.c.
session EIF OUT: use a dev-unsigned client, test auditor, real relay and real runq.
negative EIF OUT: observe rejection and terminal silence at the guest socket.
"""
import argparse
import contextlib
import fcntl
import http.client
import http.server
import json
import os
from pathlib import Path
import select
import signal
import socket
import subprocess as sp
import sys
import tempfile
import threading
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tests/lib'))
from zdrlib import enc
from gate_negative import CASES, READY_CASES, guest_case

IMAGE = 'zdr-qemu:11.1.3-vdv0.3.0-r1'
MEM_MIB = 10752


def docker(*args, **kw):
    return sp.run(['docker', *args], check=True, **kw)


def wait_file(path, proc):
    for _ in range(600):
        if path.is_socket():
            return
        if proc.poll() is not None:
            raise RuntimeError(f'listener exited {proc.returncode}')
        time.sleep(.1)
    raise TimeoutError(path)


def stop(proc):
    if proc.poll() is None:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except sp.TimeoutExpired:
            proc.kill()
            proc.wait()


def start_vm(a, run, name, stack, mib):
    if a.tcg:
        # Run the pinned QEMU and vhost-device binaries under the caller's uid.
        def launch(args, logfile):
            log = stack.enter_context((run/logfile).open('wb'))
            proc = sp.Popen(args, stdout=log, stderr=sp.STDOUT)
            stack.callback(stop, proc)
            return proc

        vhost = launch(['vhost-device-vsock', '--vm',
                        f'guest-cid=16,socket={run}/vhost.sock,uds-path={run}/vsock.sock'], 'vhost.log')
        wait_file(run/'vhost.sock', vhost)
        proc = launch(['qemu-system-x86_64', '-M',
                       'nitro-enclave,vsock=c,id=i-00000000000000016-enc0000000000000016',
                       '-kernel', a.eif, '-m', str(mib), '-smp', '2', '-accel', 'tcg', '-cpu', 'max',
                       '-no-reboot', '-display', 'none', '-monitor', 'none', '-serial',
                       f'file:{run}/console.log', '-chardev', f'socket,id=c,path={run}/vhost.sock'],
                      'qemu.log')
        (run/'vm.pid').write_text(str(proc.pid))
        return proc
    eif = a.eif
    stack.callback(cleanup_vm, name, run)
    # The Docker daemon starts the VM in its own cgroup. Set its ceiling explicitly.
    docker('run', '-d', '--name', name, '--network', 'none', '--memory', '12g',
           '--memory-swap', '12g', '--device', '/dev/kvm', '--group-add', str(os.stat('/dev/kvm').st_gid),
           '--user', f'{os.getuid()}:{os.getgid()}', '-v', f'{run}:/run/zdr',
           '-v', f'{eif}:/guest.eif:ro', IMAGE, 'sh', '-ec', '''
vhost-device-vsock --vm guest-cid=16,socket=/run/zdr/vhost.sock,uds-path=/run/zdr/vsock.sock >/run/zdr/vhost.log 2>&1 &
while [ ! -S /run/zdr/vhost.sock ]; do kill -0 $!; sleep .05; done
exec qemu-system-x86_64 -M nitro-enclave,vsock=c,id=i-00000000000000016-enc0000000000000016 \
  -kernel /guest.eif -m "$1" -smp 2 -enable-kvm -cpu host -no-reboot -display none \
  -monitor none -serial file:/run/zdr/console.log -chardev socket,id=c,path=/run/zdr/vhost.sock
''', 'sh', str(mib), stdout=sp.DEVNULL)


def cleanup_vm(name, run):
    with (run/'qemu.log').open('wb') as log:
        sp.run(['docker','logs',name],stdout=log,stderr=sp.STDOUT)
    sp.run(['docker','rm','-f',name],stdout=sp.DEVNULL,stderr=sp.DEVNULL)


def record_peak(name, run):
    if (run/'vm.pid').exists():
        pid = (run/'vm.pid').read_text()
    else:
        pid = docker('inspect', '-f', '{{.State.Pid}}', name, capture_output=True, text=True).stdout.strip()
    entries = Path(f'/proc/{pid}/cgroup').read_text().splitlines()
    group = next(e[3:] for e in entries if e.startswith('0::'))
    peak = int((Path('/sys/fs/cgroup') / group.lstrip('/') / 'memory.peak').read_text())
    (run/'vm-peak-bytes').write_text(str(peak))


def measure(a, run, name, stack):
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
        sock.bind(str(run/'vsock.sock_5000'))
        sock.listen(1)
        sock.settimeout(120)
        start_vm(a, run, name, stack, 512)
        conn, _ = sock.accept()
        with conn, conn.makefile('rb') as stream:
            conn.settimeout(10)
            device, fs, capacity, mode = stream.readline(128).decode().split()
        record_peak(name, run)
        if (fs, int(capacity), mode) != ('1021994', 7 << 30, '755') or not device.startswith('10:'):
            raise ValueError(f'unexpected guest boot state {device} {fs} {capacity} {mode}')
        return dict(nsm_minor=int(device.split(':')[1]), rootfs='tmpfs', capacity_bytes=int(capacity), mode=mode)


@contextlib.contextmanager
def timed_relay(addr, timings, run):
    class Forward(http.server.BaseHTTPRequestHandler):
        def do_POST(self):
            with contextlib.closing(http.client.HTTPConnection(addr, timeout=3630)) as upstream:
                body = self.rfile.read(int(self.headers['Content-Length']))
                headers = {'Content-Type':'application/octet-stream'}
                if 'X-Weights-Id' in self.headers:
                    headers['X-Weights-Id'] = self.headers['X-Weights-Id']
                start = time.monotonic()
                upstream.request('POST', self.path, body, headers)
                resp = upstream.getresponse()
                data = resp.read()
                timings.append(dict(path=self.path, status=resp.status, seconds=time.monotonic()-start))
                (run/"timings.json").write_text(json.dumps(timings, indent=2)+"\n")
                self.send_response(resp.status)
                self.send_header('Content-Length',str(len(data)))
                self.end_headers()
                self.wfile.write(data)

    with http.server.HTTPServer(('127.0.0.1',0),Forward) as proxy:
        thread = threading.Thread(target=proxy.serve_forever, daemon=True)
        thread.start()
        try:
            yield f'http://127.0.0.1:{proxy.server_port}'
        finally:
            proxy.shutdown()
            thread.join()


def test_record(eif, run):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives import serialization
    report = json.loads(sp.check_output([sys.executable,'-I',ROOT/'image/zdr-pcr/zdr-pcr.py','--strict',eif]))
    body = enc({k.lower():bytes.fromhex(v) for k,v in report['pcrs'].items()})
    signer = Ed25519PrivateKey.generate()
    pk = signer.public_key().public_bytes(serialization.Encoding.Raw,serialization.PublicFormat.Raw)
    (run/'auditor').write_bytes(pk)
    (run/'record').write_bytes(enc(dict(key=pk, sig=signer.sign(b'zdr-gate/v1 release\0'+body), body=body)))


def start_heartbeat(run, stack):
    heartbeat = sp.Popen([sys.executable,'-I',ROOT/'host/harness/heartbeat.py',
                          '--listen',run/'vsock.sock_9000','--log',run/'heartbeat.jsonl'])
    stack.callback(stop, heartbeat)
    wait_file(run/'vsock.sock_9000', heartbeat)


def negative(a, run, name, stack):
    mib = MEM_MIB if a.case in READY_CASES else 512
    start_heartbeat(run, stack)
    with socket.socket(socket.AF_UNIX) as server:
        server.bind(str(run/'vsock.sock_5000'))
        server.listen(1)
        server.settimeout(180)
        vm = start_vm(a, run, name, stack, mib)
        sock, _ = server.accept()
        with sock:
            sock.settimeout(180)
            guest_case(sock, a.case, ROOT/'tests/tools/gate-weights.py', 5000)
        if vm is not None and vm.poll() is not None:
            raise RuntimeError(f'QEMU exited during rejection test: {vm.returncode}')
        record_peak(name, run)
    return dict(case=a.case, guest_mib=mib)


def session(a, run, name, stack):
    test_record(a.eif, run)
    # tmpfs sparse pages acquire backing on mmap faults. Delete the temporary ciphertext
    # store after END, before runq maps the separately generated sparse replay checkpoint.
    fixture = ROOT/'tests/tools/gate-weights.py'
    upload = None
    if a.sealed:
        store, credential = a.sealed
    else:
        upload = tempfile.TemporaryDirectory(dir=run)
        stack.callback(upload.cleanup)
        directory = Path(upload.name)
        store, credential = directory/'store', directory/'credential'
        with sp.Popen([sys.executable,'-I',fixture], stdout=sp.PIPE) as plain:
            try:
                sp.run([a.client,'seal-weights','-',store,credential],stdin=plain.stdout,check=True)
            finally:
                plain.stdout.close()
            if plain.wait() != 0:
                raise RuntimeError('synthetic checkpoint generator failed')
    start_heartbeat(run, stack)
    # A busy software-emulated guest may take over 530 host seconds for its 500 s slot.
    transport_env = dict(os.environ)
    full_slot_tcg = a.tcg and a.slot_ms == 500000
    transport_env['ZDR_GATE_QEMU_TCG'] = '1' if full_slot_tcg else '0'
    relay = sp.Popen([a.relay,'gate','127.0.0.1:0',store,'--unix',run/'vsock.sock_5000',
                      sys.executable,__file__,'terminate',name,run],text=True, stdout=sp.PIPE,
                     env=transport_env)
    stack.callback(stop, relay)
    wait_file(run/'vsock.sock_5000', relay)
    address = relay.stdout.readline().strip().split()[-1]
    vm = start_vm(a, run, name, stack, MEM_MIB)
    (run/'system').write_bytes(b'')
    (run/'user').write_bytes(b'Hi')
    prompts = [(run/'system', run/'user', run/'reply')]
    if a.requests == 2 or (a.requests is None and a.slot_ms == 5000):
        (run/'system-1').write_bytes(b'a\0b')
        (run/'user-1').write_bytes(b'next\nturn')
        prompts.append((run/'system-1', run/'user-1', run/'reply-1'))
    timings = []
    with timed_relay(address, timings, run) as url:
        timeout = 4300 + (3630 * len(prompts) if full_slot_tcg else 0)
        sp.run([a.client,'session',url,run/'auditor',run/'record',credential,
                *(path for triplet in prompts for path in triplet)], check=True, timeout=timeout,
               env=transport_env)
    if relay.wait(timeout=10) != 0:
        raise RuntimeError('relay termination failed')
    if json.loads((run/'heartbeat.jsonl').read_text().splitlines()[0])['replied'] != 'b7':
        raise AssertionError('boot heartbeat')
    requests = [t for t in timings if t['path']=='/v3/req']
    if len(requests) != len(prompts) or any(t['seconds'] < (a.slot_ms + 200)/1000 - .02 for t in requests):
        raise AssertionError(f'missing or early reply {requests}')
    if a.tcg:
        vm.wait(timeout=10)
    elif docker('inspect','-f','{{.State.Running}}',name,capture_output=True,text=True).stdout.strip()!='false':
        raise AssertionError('enclave still running after END')
    if upload is not None:
        upload.cleanup()
    with tempfile.TemporaryDirectory(dir=run) as tmp:
        model = Path(tmp)/'weights'
        sp.run([sys.executable,'-I',fixture,'--sparse',model],check=True)
        for triplet in prompts:
            sp.run([a.client, 'replay', a.engine, model, ROOT/'third_party/llama2.c/tokenizer.bin',
                    *triplet],check=True)
    replies = []
    for _, _, path in prompts:
        frame = path.read_bytes()
        replies.append(dict(ending=chr(frame[3]), truncated=bool(frame[4]),
                            output_bytes=int.from_bytes(frame[5:9], 'big')))
    return dict(timings=timings, slot_ms=a.slot_ms, replay='matched', replies=replies)


def main():
    if sys.argv[1:2] == ['terminate']:
        _, _, name, run = sys.argv
        record_peak(name, Path(run))
        pidfile = Path(run)/'vm.pid'
        if pidfile.is_file():
            # The parent harness owns and reaps this process after the relay returns.
            fd = os.pidfd_open(int(pidfile.read_text()))
            try:
                poller = select.poll()
                poller.register(fd, select.POLLIN)
                if poller.poll(0):
                    raise RuntimeError('QEMU exited before END termination')
                signal.pidfd_send_signal(fd, signal.SIGTERM)
                if not poller.poll(10000):
                    raise TimeoutError('QEMU termination')
            finally:
                os.close(fd)
        else:
            docker('stop','-t','1',name,stdout=sp.DEVNULL)
        return
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode',required=True)
    for mode in ['minor','session','negative']:
        p = modes.add_parser(mode)
        p.add_argument('eif',type=Path)
        p.add_argument('out',type=Path)
        p.add_argument('--tcg', action='store_true', help='use host TCG and the pinned tools on PATH')
        if mode=='negative':
            p.add_argument('--case', required=True, choices=CASES)
        if mode=='session':
            p.add_argument('--sealed', nargs=2, type=Path, metavar=('STORE', 'CREDENTIAL'),
                           help='reuse a sealed copy of the deterministic gate-weights fixture')
            p.add_argument('--requests', type=int, choices=(1, 2))
            for flag in ['client','relay','engine']:
                p.add_argument('--'+flag,type=Path,required=True)
            p.add_argument('--slot-ms',type=int,choices=[5000,500000],required=True)
    a=parser.parse_args()
    # The Docker path opens /dev/kvm in the container, under the device's own group, so the caller
    # needs no access to it. Fall back to TCG only where the device does not exist.
    a.tcg = a.tcg or not os.path.exists('/dev/kvm')
    run=a.out.resolve()
    a.eif=a.eif.resolve(strict=True)
    name='gate-test-'+uuid.uuid4().hex[:12]
    with contextlib.ExitStack() as stack:
        if a.mode == 'session':
            # Two ciphertext stores exceed the integration worker's scratch allocation.
            (ROOT/'build').mkdir(exist_ok=True)
            lock = stack.enter_context((ROOT/'build/gate-e2e.lock').open('a'))
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                parser.error('another full-size gate test is using this checkout')
        run.mkdir(parents=True)
        result = {'minor': measure, 'session': session, 'negative': negative}[a.mode](a,run,name,stack)
        if (run/'console.log').stat().st_size:
            raise AssertionError('unexpected guest console output')
        result['qemu_peak_bytes']=int((run/'vm-peak-bytes').read_text())
        result.setdefault('guest_mib', 512 if a.mode=='minor' else MEM_MIB)
        result['accelerator'] = 'tcg' if a.tcg else 'kvm'
        (run/'result.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result))


if __name__=='__main__':
    main()
