#!/bin/bash
# check.sh RATTLE: builds the program in a clone of anthropics/rattle, and runs it.
# The build checks every proof. The program ends with status 0 only if the theorem holds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$1/rattle"
[ -e fc4 ] || ln -s "$here/proof" fc4
bazel build //fc4/fourcolor
cat bazel-bin/fc4/fourcolor/fourcolor.verdict.axioms
bazel-bin/fc4/fourcolor/fourcolor < "$here/proof/data/certificate.bin"
