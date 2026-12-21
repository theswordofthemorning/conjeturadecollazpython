#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]];then
    echo "Uso: bash CodexBFormal.sh mathlib_local" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
ruta=$(cd "$1" && lake env printenv LEAN_PATH)
t=$(mktemp -d)
trap 'rm -f "$t/CodexBInterseccion.olean" "$t/CodexBInterseccion.lean" "$t/informe" "$t/reproduccion"; rmdir "$t"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
export LEAN_PATH="$t:$ruta"
cp "$c/CodexBInterseccion.lean" "$t/"
cd "$t"
lean --version
sha256sum CodexBInterseccion.lean
lean -j2 -DautoImplicit=false -o CodexBInterseccion.olean CodexBInterseccion.lean | tee informe
if grep -q 'sorry' informe;then exit 1;fi
test "$(grep -c 'depends on axioms' informe)" == 4
leanchecker -v CodexBInterseccion >reproduccion 2>&1
grep 'replaying CodexBInterseccion' reproduccion
