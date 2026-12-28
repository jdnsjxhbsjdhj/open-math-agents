"""Rebuild the Lean certificates. No search program or native library is needed."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--jobs', type=int, default=2, help='concurrent single-threaded slice checks')
parser.add_argument('--only42', action='store_true')
args = parser.parse_args()
if args.jobs < 1:
    parser.error('jobs must be positive')

work = root / '.kernel-check'
work.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(work))
version = subprocess.check_output(['lean','--version'], text=True, cwd=root)
print(version, flush=True)
if 'version 4.33.1,' not in version:
    raise SystemExit('Use Lean 4.33.1 for this build')

def build(name):
    print(name, flush=True)
    if (root / (name + '.lean')).exists() and not name.startswith(('Join','Slice')):
        shutil.copyfile(root / (name + '.lean'), work / (name + '.lean'))
    subprocess.run(['lean','-j1','-DElab.async=false','-o',name+'.olean',name+'.lean'],
                   cwd=work, env=env, check=True)

for name in ['Core','Sound','Single','Upper','Exact42']:
    build(name)
if args.only42:
    raise SystemExit(0)

for name in ['Witnesses','Bounds']:
    build(name)

# Split independent declarations without changing their statements or proof terms.
src = (root / 'Multi.lean').read_text().replace(':= \n',':=\n')
head = 'import Core\nnamespace MO386588\n'
end = 'end MO386588\n'
assert src.startswith(head) and src.endswith(end)
body = src[len(head):-len(end)]
leaves = re.findall(r'set_option.*?\n.*?\n',body)
assert len(leaves) == 1271 and body.startswith(''.join(leaves))
names = [f'Slice{i:02}' for i in range(40)]
for i,name in enumerate(names):
    (work / (name+'.lean')).write_text(head+''.join(leaves[i::len(names)])+end)
joins = ''.join('import '+name+'\n' for name in names)
joins += 'namespace MO386588\n' + body[len(''.join(leaves)):] + end
(work / 'Join.lean').write_text(joins)

with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    list(pool.map(build,names))
for name in ['Join','Conclusion','Main']:
    build(name)
