#!/usr/bin/env bash
# check.sh WORK NAME...
work=$(cd $1 && pwd); shift
A=~/w/rattle/antt; export PATH=$A/target/release:$PATH; ulimit -s hard
export JOBS=${JOBS:-3} TASK_MEMORY=${TASK_MEMORY:-4GiB}
touch $work/.mathlib-antt
exec python3 $A/mathlib/tools/check.py $work $A "$@"
