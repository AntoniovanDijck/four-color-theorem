#!/usr/bin/env bash
# tr.sh WORK MODULE NAME...  dump and translate the named theorems (standalone)
set -euo pipefail
. ~/env.sh
top=~/w/rattle/antt/mathlib; tr=$top/tools/translate; co=~/w/fct
work=$1; mod=$2; shift 2; mkdir -p $work; work=$(cd $work && pwd)
export LEAN_SYSROOT=$(cd $co && lean --print-prefix)
lean=$LEAN_SYSROOT/bin/lean
S=~/w/trans/shared; mkdir -p $S/lean
LEAN_PATH=$S/lean:$co/.lake/build/lib/lean
for p in $co/.lake/packages/*/; do LEAN_PATH+=:$p.lake/build/lib/lean; done
export LEAN_PATH LEAN_STACK_SIZE_KB=2000000 TR_THREADS=${JOBS:-3}
ulimit -s hard
if [ ! -x $S/lean/dump ]; then
  (cd $tr/lean && $lean -c $S/lean/Dump.c Dump.lean && ${lean}c -O2 -o $S/lean/dump $S/lean/Dump.c dump.c)
  cargo build --release --offline --quiet --manifest-path $tr/Cargo.toml --target-dir $S/target
  cp -rL $tr/base $S/base
  (cd $S/base && $lean -o $S/lean/TrOv.olean TrOv.lean)
  $S/lean/dump $S/overrides.dump -a TrOv
fi
roots=(); for n in "$@"; do roots+=(-r "$n"); done
echo "== dump"; time $S/lean/dump $work/lean.dump -i $mod "${roots[@]}"
rm -rf $work/out; mkdir $work/out
echo "== translate"
time TR_OV=$S/overrides.dump $S/target/release/tr run $work/lean.dump $work/out $S/base "$@"
