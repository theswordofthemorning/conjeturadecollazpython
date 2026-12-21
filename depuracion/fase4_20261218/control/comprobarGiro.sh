#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if (($# != 2)) || ! [[ "$2" =~ ^([1-9]|1[012])$ ]]; then
    echo "Uso: bash comprobarGiro.sh vueltas|minimos|visitas|avisos|formal hilos" >&2
    exit 2
fi
modo=$1
hilos=$2
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
compilar_giro() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/$1.cpp" -o "$1"
}
if [[ "$modo" == vueltas || "$modo" == visitas || "$modo" == avisos ]]; then
    python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
        --salida aristas > inversas
fi
case "$modo" in
    vueltas)
        for fuente in vueltaA vueltaB saldoVueltaA saldoVueltaB; do
            compilar_giro "$fuente"
        done
        ./vueltaA 15 aristas > uno
        ./vueltaB 15 aristas < inversas > dos
        cmp uno dos
        sha256sum uno | cut -c1-64 > huella
        cmp huella "$e/vueltas49.sha256"
        ./saldoVueltaA "$hilos" aristas uno salidas > saldo1
        ./saldoVueltaB "$hilos" aristas dos < inversas > saldo2
        cmp salidas "$e/salidasAltura.csv"
        cmp saldo1 saldo2
        cmp saldo2 "$e/vueltas49.csv"
        python3 -B -I "$c/unirVueltas.py" --evidencia "$e" --saldo saldo1 \
            --padres "$padres" > cruce
        cmp cruce "$e/unionVueltas.csv"
        ;;
    minimos)
        compilar_giro minimosGiro
        compilar_giro contrastarGiro
        ./minimosGiro "$padres" 389 35 "$hilos" > marcas
        cmp marcas "$e/cambios373.csv"
        python3 -B -I - <<'PY' > pisos
for j in range(390):
    w = next(i for i in range(j+2) if 3**i > 2**j)
    assert w == 4961*j//7863+1
    print(w)
PY
        ./contrastarGiro marcas pisos 389 "$hilos"
        python3 -B -I "$c/leerMinimos.py" --padres "$padres" --marcas marcas --censo "$e/70.csv" \
            --ultimos ultimos --fecha 389 --tope 2048 > perfil
        cmp ultimos "$e/minimos373.csv"
        cmp perfil "$e/minimos373.txt"
        ;;
    visitas)
        compilar_giro visitasMinimas
        compilar_giro contrastarVisitas
        ./visitasMinimas aristas "$e/minimos373.csv" 49 "$hilos" < inversas > uno
        ./contrastarVisitas "$e/minimos373.csv" aristas 49 "$hilos" > dos
        python3 -B -I "$c/leerVisitas.py" --minimos "$e/minimos373.csv" --uno uno \
            --dos dos --salida visitas --tope 49 > perfil
        cmp visitas "$e/visitas49.csv"
        cmp perfil "$e/visitas49.txt"
        ;;
    avisos)
        compilar_giro iguales34
        ./iguales34 "$hilos" "$padres" pares
        sha256sum pares | cut -c1-64 > huella
        cmp huella "$e/pares34.sha256"
        inicio_desde_cero() {
            python3 -B -I "$c/inicioDesdeCero.py" --inversas inversas --pares pares \
                --evidencia "$e" --pedidos pedidos --salida "$tmp" "$@"
        }
        inicio_desde_cero
        compilar_giro consultasAltura
        g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp -DPOR_PALABRAS \
            "$c/consultasAltura.cpp" -o porPalabras
        ./consultasAltura "$hilos" pedidos salidas > uno
        ./porPalabras "$hilos" pedidos aristas < inversas > dos
        cmp salidas "$e/salidasAltura.csv"
        cmp uno dos
        inicio_desde_cero --respuestas uno
        for nombre in avisos sociosMinimos visitasMixtas unionAvisos; do
            cmp "$nombre.csv" "$e/$nombre.csv"
        done
        ;;
    formal)
        python3 -B -I "$c/formalGiro.py" --destino filas --trabajos "$hilos" \
            --tabla "$e/minimos373.csv" --padres "$padres" > giro
        cmp giro "$e/giroAxiomas.txt"
        python3 -B -I "$c/formalAvisos.py" --destino avisos --evidencia "$e" > aviso
        cmp aviso "$e/avAxiomas.txt"
        ;;
    *) echo "Modo desconocido" >&2; exit 2;;
esac
echo "Control terminado para $modo"
