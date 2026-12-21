#!/usr/bin/env bash
set -euo pipefail
c=$(cd "$(dirname "$0")" && pwd)
d=$(realpath -m "$1")
lab=$(cd "$c/../.." && pwd)
if test -d "$lab/depuracion"; then
    case "$d/" in "$lab/"*) echo "El destino debe estar fuera del laboratorio" >&2; exit 2;; esac
fi
mkdir "$d"
cd "$d"
for nombre in Primera Segunda;do
    cp "$c/CodexB$nombre"5.cpp .
    g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS \
        "CodexB$nombre"5.cpp -o "$nombre"
    for par in "19182190591 97109839871" "985871810559 4990976040959" \
               "88080515071 88080515071" "94530240511 94530240511";do
        ./"$nombre" $par >>"$nombre.csv" 2>>"$nombre.fin"
    done
done
cmp Primera.csv Segunda.csv
cut -d, -f1,3 Segunda.fin | cmp - Primera.fin
echo "x,W,profundidad,altos" > CodexBEnteros5.csv
cat Primera.csv >> CodexBEnteros5.csv
echo "x,y,primera_bajada,bloque" > CodexBTardios5.csv
cat Segunda.fin >> CodexBTardios5.csv
python3 -B -I - <<'PY'
from collections import defaultdict
from csv import reader
def T(z):
    return z//2 if z%2==0 else (3*z+1)//2
def F(z,d):
    for i in range(d):
        z=T(z)
    return z
v=defaultdict(list)
for x,w,d,c in (map(int,s) for s in list(reader(open('CodexBEnteros5.csv')))[1:]):
    assert w==F(x,4 if x in (19182190591,985871810559) else 0)
    assert d==24*len(v[x]) and 0<=c<x
    assert not v[x] or c<=v[x][-1]
    v[x].append(c)
for x,y,j,i in (map(int,s) for s in list(reader(open('CodexBTardios5.csv')))[1:]):
    assert 0<y<x and i-8<j<=i and i%8==0
    z=y
    for k in range(1,j+1):
        z=T(z)
        assert (z>=x)==(k<j)
    assert len(v[x])==1+(j+23)//24 and v[x][0]==x-1 and v[x][-1]==0
    print(x,y,j)
for x,y,d,J in [(19182190591,14952300543,30,5),(985871810559,768475922431,30,5),
                (88080515071,73317642579,15,1),(94530240511,59014763775,13,1)]:
    assert 0<y<x and F(y,d)==F(x,J)
    print(x,J,F(x,J),y,d)
PY
for s in CodexBEnteros5.csv CodexBTardios5.csv;do
    if test -f "$c/$s"; then cmp "$s" "$c/$s"; fi
done
