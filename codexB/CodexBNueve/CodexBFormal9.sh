#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]];then
    echo "Uso: bash CodexBFormal9.sh laboratorio mathlib_local" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
d=$(cd "$1/depuracion/fase4_20261218/lean" && pwd)
r=$(cd "$2" && lake env printenv LEAN_PATH)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LEAN_NUM_THREADS=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
export LEAN_PATH="$t:$r"
cd "$t"
lean --version
for f in Salidas Reinicios;do
    case "$f" in
    Salidas) cp "$d/../../raton20261212/$f.lean" . ;;
    Reinicios) cp "$d/../../zorro20261213/$f.lean" . ;;
    *) cp "$d/$f.lean" . ;;
    esac
    sha256sum "$f.lean"
    lean -j2 -o "$f.olean" "$f.lean" >"$f.log"
    if grep -q 'sorry' "$f.log";then exit 1;fi
done
for f in CodexBNueve CodexBTabla9 CodexBCincoJusta;do
    cp "$c/$f.lean" .
    sha256sum "$f.lean"
    lean -j1 -DautoImplicit=false -o "$f.olean" "$f.lean" | tee "$f.log"
    if grep -q 'sorry' "$f.log";then exit 1;fi
    test "$(grep -c 'depends on axioms' "$f.log")" = "$(grep -c '^#print axioms' "$f.lean")"
    leanchecker -v "$f" >"$f.check" 2>&1
    grep "replaying $f" "$f.check"
done
