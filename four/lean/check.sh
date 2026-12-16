#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
python3 - "$work" <<'PY'
from pathlib import Path
from graphlib import TopologicalSorter
import re,subprocess,sys
src={'.'.join(f.with_suffix('').parts):f for f in Path('Four').glob('*.lean')}
assert len(src)==20
src['Audit']=Path('Audit.lean')
deps={m:[k for k in re.findall(r'^import (\S+)',f.read_text(),re.M) if k in src] for m,f in src.items()}
def reach(m):
 return {m}.union(*(reach(k) for k in deps[m]))
assert reach('Audit')==set(src)
for m in TopologicalSorter(deps).static_order():
 f=src[m]
 out=Path(sys.argv[1])/f.with_suffix('.olean')
 out.parent.mkdir(exist_ok=True)
 print('Checking',m,flush=True)
 subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(out),str(f)],check=True)
PY
leanchecker --fresh Audit
echo 'Fresh kernel replay passed.'
