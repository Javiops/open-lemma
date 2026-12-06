#!/usr/bin/env python3
"""Start the local platform independently of the launcher, preserving its SQLite state."""
import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT.parent / '.demo'


def healthy(url):
    try:
        with urlopen(url, timeout=2) as response:
            return response.status == 200
    except OSError:
        return False


def wrangler_command():
    installed = shutil.which('wrangler')
    if installed:
        return [installed]
    # Reuse the pinned local npm package even when registry metadata is unavailable offline.
    for package in sorted((Path.home() / '.npm' / '_npx').glob('*/node_modules/wrangler/package.json')):
        try:
            if json.loads(package.read_text()).get('version') == '4.171.0':
                return [shutil.which('node') or 'node', str(package.parent / 'bin/wrangler.js')]
        except (OSError, ValueError):
            pass
    return [shutil.which('npx') or 'npx', '--yes', '--package=wrangler@4.171.0', 'wrangler']


def start(command, name, env):
    with (BASE / (name + '.log')).open('a') as log:
        child = subprocess.Popen(command, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                 stdout=log, stderr=log, start_new_session=True)
    (BASE / (name + '.pid')).write_text(str(child.pid))
    return child


def owned_listener(port, service):
    """Identify only this checkout's listener (or its Wrangler parent) before stopping it."""
    try:
        raw = subprocess.check_output(['lsof', '-nP', '-t', f'-iTCP:{port}', '-sTCP:LISTEN'], stderr=subprocess.DEVNULL, text=True)
    except subprocess.CalledProcessError:
        return None
    for value in raw.split():
        pid = int(value)
        for _ in range(4):
            command = subprocess.check_output(['ps', '-p', str(pid), '-o', 'command='], stderr=subprocess.DEVNULL, text=True)
            if service == 'web' and str(ROOT / 'site/serve.py') in command:
                return pid
            if service == 'worker' and 'wrangler' in command:
                cwd = subprocess.check_output(['lsof', '-a', '-p', str(pid), '-d', 'cwd', '-Fn'], stderr=subprocess.DEVNULL, text=True)
                if any(line == 'n' + str(folder) for line in cwd.splitlines() for folder in (ROOT, ROOT / 'worker')):
                    return pid
            parent = subprocess.check_output(['ps', '-p', str(pid), '-o', 'ppid='], stderr=subprocess.DEVNULL, text=True).strip()
            if not parent or int(parent) <= 1:
                break
            pid = int(parent)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--port', type=int, default=4173)
    parser.add_argument('--worker-port', type=int, default=8892)
    parser.add_argument('--restart', action='store_true', help='Restart processes previously started by this helper.')
    args = parser.parse_args()
    BASE.mkdir(exist_ok=True)
    if not (ROOT / 'site/dist/account/index.html').is_file():
        parser.error('Build the platform first with npm --prefix site run build.')
    if args.restart:
        try:
            for name, port in (('web', args.port), ('worker', args.worker_port)):
                pid = owned_listener(port, name)
                if pid:
                    os.kill(pid, signal.SIGTERM)
            time.sleep(1)
        except (OSError, ValueError, subprocess.SubprocessError):
            print('El entorno no permite reiniciar los servicios anteriores. Ejecuta este mismo launcher desde Terminal con tu usuario.')
            return 1
    origin = f'http://127.0.0.1:{args.port}'
    api = f'http://127.0.0.1:{args.worker_port}'
    env = dict(os.environ, WRANGLER_SEND_METRICS='false', WRANGLER_LOG_PATH=str(BASE / 'wrangler.log'))
    if not healthy(api + '/v1/graph?limit=1'):
        command = wrangler_command() + ['dev', '--config', str(ROOT / 'worker/wrangler.jsonc'), '--local', '--ip',
                                       '127.0.0.1', '--port', str(args.worker_port), '--var', 'SITE:' + origin,
                                       '--persist-to', str(BASE / 'state')]
        if (BASE / 'cuentas.env').is_file():
            command += ['--env-file', str(BASE / 'cuentas.env')]
        start(command, 'worker', env)
    if not healthy(origin + '/account/'):
        start([shutil.which('python3') or 'python3', str(ROOT / 'site/serve.py'), '--port', str(args.port),
               '--worker-port', str(args.worker_port)], 'web', env)
    for _ in range(60):
        if healthy(origin + '/v1/graph?limit=1') and healthy(origin + '/v1/matches?limit=1') and healthy(origin + '/validation/'):
            print('ClosedMath local: ' + origin + '/\nEstado permanente: ' + str(BASE / 'state') +
                  '\nLos servicios continúan al cerrar esta ventana. No se ha desplegado remotamente.')
            return 0
        time.sleep(0.5)
    print('No ha arrancado la plataforma. Consulta los logs locales en ' + str(BASE))
    return 1


if __name__ == '__main__':
    raise SystemExit(main())
