#!/usr/bin/env bash
set -euo pipefail
c="$(cd "$(dirname "$0")" && pwd)"
d="$(realpath -m "$1")"
lab="$(cd "$c/../.." && pwd)"
if test -d "$lab/depuracion"; then
case "$d/" in "$lab/"*) echo "El destino debe estar fuera del laboratorio" >&2; exit 2;; esac
fi
mkdir "$d"
cd "$d"
mkdir p14 p16
cp "$c"/CodexB{Quinta.cpp,Inicio5.cpp,Veintidos5.cpp,Cota5.py,DosExtremos5.py} .
for b in Quinta Inicio5 Veintidos5; do
    g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS "CodexB$b.cpp" -o "$b"
done
for k in 14 16; do
    ./Quinta "$k" "p$k" | tee "p$k/control"
done
./Inicio5 p16 > CodexBInicios5.csv
./Veintidos5 p16 > CodexBNuevos5.csv
py="${PYTHON:-$HOME/venv/bin/python}"
"$py" -B -I CodexBCota5.py
"$py" -B -I CodexBDosExtremos5.py
for t in CodexB*.csv; do cmp "$t" "$c/$t"; done
echo "Siete archivos de datos cotejados."
