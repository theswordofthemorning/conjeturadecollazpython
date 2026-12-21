#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]];then
    echo "Uso: bash CodexBFormal17.sh laboratorio mathlib_local" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
d=$(cd "$1/depuracion/fase4_20261218/lean" && pwd)
p=$(cd "$1/codexB/CodexBPrincipia" && pwd)
r=$(cd "$2" && lake env printenv LEAN_PATH)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
export LEAN_PATH="$t:$r"
cd "$t"
lean --version
for f in Salidas Reinicios GiroMinimo FranjaPalabras IntervaloVisita UltimoImpar PrecioLibre UnSigno FinDeRacha BandasLibres VueltaVecina DosCierres ReflejoUnos RelojDoble;do
    case "$f" in
    Salidas) cp "$d/../../raton20261212/$f.lean" . ;;
    Reinicios) cp "$d/../../zorro20261213/$f.lean" . ;;
    *) cp "$d/$f.lean" . ;;
    esac
    sha256sum "$f.lean"
    lean -j2 -o "$f.olean" "$f.lean" >"$f.log"
    if grep -q 'sorry' "$f.log";then exit 1;fi
done
for f in CodexBReflejo CodexBPase CodexBSalto17 CodexBPotencial CodexBPase17;do
    case "$f" in
        CodexBReflejo|CodexBPase) cp "$p/$f.lean" . ;;
        *) cp "$c/$f.lean" . ;;
    esac
    sha256sum "$f.lean"
    lean -j2 -DautoImplicit=false -o "$f.olean" "$f.lean" | tee "$f.log"
    if grep -q 'sorry' "$f.log";then exit 1;fi
    leanchecker -v "$f" >"$f.check" 2>&1
    grep "replaying $f" "$f.check"
done
test "$(cat CodexB*.log | grep -c 'depends on axioms')" == 24
