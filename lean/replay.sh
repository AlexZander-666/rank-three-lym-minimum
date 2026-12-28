#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
if [[ -n "${PACKAGES:-}" ]]; then
  mkdir -p .lake
  test -e .lake/packages || ln -s "$PACKAGES" .lake/packages
fi
python3 -IB - <<'PY'
import json, subprocess, pathlib
for item in json.load(open('lake-manifest.json'))['packages']:
 d=pathlib.Path('.lake/packages')/item['name']
 def git(*args):return subprocess.check_output(['git','--no-optional-locks','-C',str(d),*args],text=True).strip()
 if git('rev-parse','HEAD')!=item['rev'] or git('status','--porcelain','--untracked-files=no'):raise ValueError(item['name'])
 print(item['name'],item['rev'])
PY
lean --version | grep 'version 4.33.1,'
obj=.lake/build/lib/lean
test ! -e "$obj"
mkdir -p "$obj"
export LEAN_PATH="$PWD/$obj"
for p in .lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$PWD/$p"; done
while read -r mod; do
  echo "building $mod"
  lean -DwarningAsError=true -j1 -M3200 -o "$obj/$mod.olean" "$mod.lean"
  echo "built $mod"
done <modules
while read -r mod; do
  leanchecker --verbose "$mod"
  echo "kernel OK $mod"
done <modules
