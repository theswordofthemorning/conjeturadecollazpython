#!/usr/bin/env bash
# Cada modo usa un temporal nuevo. Las entradas se reconstruyen con fuentes del laboratorio.
set -euo pipefail
modo=${1:-local}
case "$modo" in
    local|integridad|permanencia|clases|altura|redes|plazos|criba|gmp|cruce30|siete|gmp30|ventana|exceso|comparar|primeras|adelanto|cuatro|seis|sufijos6|racha6|anterior6|tardio|todo) ;;
    *) echo "Modo desconocido $modo" >&2; exit 2;;
esac
aqui=$(cd "$(dirname "$0")" && pwd -P)
zorro=$(realpath "$aqui/..")
raton=$(realpath "$zorro/../raton20261212")
previo="$zorro/victus_20261218"
ref="$previo/evidencia/fracciones_8192.txt"
ev="$aqui/evidencia"
c="$aqui/control"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2 LEAN_PATH="$tmp"
unset PYTHONOPTIMIZE PYTHONPATH
p="$tmp/piloto"
padres="$zorro/padres_tres_20261215.txt"
mkdir -p "$p/datos"
python3 -B -s -E "$previo/controles/piloto.py" --salida "$p/datos" > piloto.txt
cmp piloto.txt "$previo/evidencia/piloto.txt"
python3 -B -I "$c/verificar_redes.py"
contrastar() {
    local fichero
    for fichero in "$@"; do cmp "$fichero" "$ev/$fichero"; done
}
revisar_tablas() {
    python3 -B -I "$c/revisar.py" --referencia "$ref" --evidencia "$ev" "$@" > revision.txt
    contrastar revision.txt
}
programa() {
    local nombre=$1
    shift
    python3 -B -s -E "$c/$nombre.py" "$@"
}
compilar_control() {
    g++ -O3 -std=c++17 -Wall -Wextra "$c/$1.cpp" -o "$1"
}
medir_inversas() {
    local nombre=$1
    shift
    programa inversas --piloto "$p" --referencia "$ref" --pruebas "$@" --salida "$nombre.csv" > "$nombre.txt"
    contrastar "$nombre.csv" "$nombre.txt"
}
medir_padres() {
    programa padres --piloto "$p" --archivo "$padres" --h "$1" --dmax 3 --salida "padres$1.csv" > "padres$1.txt"
    contrastar "padres$1.csv" "padres$1.txt"
}
revisar_tablas --gmp "$ev/adelante8192.txt"
if [[ $modo = integridad ]]; then
    (cd "$aqui"; sha256sum -c --quiet SHA256SUMS)
    echo "Huellas, tablas del piloto y recuentos de referencia comprobados."
    exit 0
fi
if [[ $modo = local || $modo = permanencia || $modo = siete || $modo = primeras || $modo = adelanto || $modo = cuatro || $modo = seis || $modo = racha6 || $modo = tardio || $modo = todo ]]; then
    for f in Salidas PuenteFases Contraofensiva Reinicios TresCimas QuinceMenos IdentidadBase RedBase \
             Pareja Corte Fragmentos SaltoTernario RamaLateral Brecha Precio Pequenos Proteccion Anclas Piloto37 Veinte UltimaSalida Exceso FichasExceso; do
        case "$f" in
            Salidas|PuenteFases|Contraofensiva) fuente="$raton";;
            Reinicios|TresCimas|QuinceMenos|IdentidadBase|RedBase) fuente="$zorro";;
            *) fuente="$aqui/lean";;
        esac
        if [[ $f = FichasExceso ]]; then
            programa fichas_exceso --fuente "$ev/testigos24.csv" --casos 214 --destino FichasExceso.lean
        else
            cp "$fuente/$f.lean" .
        fi
        opciones=()
        if [[ "$fuente" = "$aqui/lean" ]]; then opciones=(-DautoImplicit=false); fi
        lean -j2 -s 131072 "${opciones[@]}" -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
        if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
    done
    { lean --version; cat Pareja.log Corte.log Brecha.log Precio.log Pequenos.log; } > axiomas.txt
    { lean --version; cat Proteccion.log Anclas.log Piloto37.log; } > axiomas_plazo.txt
    { lean --version; cat Fragmentos.log; } > axiomas_fragmentos.txt
    { lean --version; cat SaltoTernario.log RamaLateral.log; } > axiomas_entradas.txt
    contrastar axiomas_fragmentos.txt axiomas_entradas.txt
    { lean --version; cat Veinte.log; } > axiomas_veinte.txt
    { lean --version; cat UltimaSalida.log; } > axiomas_salida.txt
    { lean --version; cat Exceso.log FichasExceso.log; } > axiomas_exceso.txt
    contrastar axiomas.txt axiomas_plazo.txt axiomas_veinte.txt axiomas_salida.txt axiomas_exceso.txt
    echo "Pruebas y listas de axiomas cotejadas"
    if [[ $modo = permanencia || $modo = todo ]]; then
        programa perdices --raiz "$zorro/../.." --destino "$tmp/permanencia" --previos "$tmp" \
            --carpeta "$aqui/lean" > axiomas_permanencia.txt
        contrastar axiomas_permanencia.txt
        echo "Permanencia cotejada"
    fi
fi
if [[ $modo = primeras || $modo = todo ]]; then
    compilar_control primeras
    ./primeras 180 128 > vistos.csv
    programa primeras --archivo vistos.csv --cantidad 128 --ultimo 14 > primeras.txt
    programa fecha_impar --padres "$padres" --lean MuestraImpar.lean --soporte soporte_impar.csv > fecha_impar.txt
    programa soporte_impar --padres "$padres" --destino TodasImpares.lean --soporte soporte_impar.csv
    contrastar primeras.txt fecha_impar.txt soporte_impar.csv
    pruebas=(Primeras SitioCero FechaImpar ReglaImpar MuestraImpar SoporteImpar TodasImpares)
    lean --version > axiomas_primeras.txt
    for f in "${pruebas[@]}"; do
        if [[ ! -e $f.lean ]]; then cp "$aqui/lean/$f.lean" .; fi
        lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
        if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        cat "$f.log" >> axiomas_primeras.txt
    done
    contrastar axiomas_primeras.txt
    echo "Primera fecha y soporte de los 6800 padres cotejados"
fi
if [[ $modo = adelanto || $modo = todo ]]; then
    for f in FechaImpar ReglaImpar SoporteImpar AdelantoImpar IntervaloImpar BandasImpares; do
        if [[ -e $f.olean ]]; then continue; fi
        cp "$aqui/lean/$f.lean" .
        lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
        if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
    done
    cat > orden.lean <<'ORDEN'
import QuinceMenos
open QuinceMenos
#eval IO.println (String.intercalate " " (pendientes.map toString))
ORDEN
    lean orden.lean > orden.txt
    programa adelanto_impar --padres "$padres" --orden orden.txt --empates empates_impar.csv \
        --tramos tramos_impar.csv --destino cortes --bloque 100 > adelanto_impar.txt
    contrastar empates_impar.csv tramos_impar.csv adelanto_impar.txt
    (
        cd cortes
        export LEAN_PATH="$PWD:$tmp"
        while read -r f; do
            lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
            if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        done < lista_compilar.txt
    )
    { lean --version; cat AdelantoImpar.log IntervaloImpar.log BandasImpares.log cortes/CortesImpares.log; } > axiomas_adelanto_impar.txt
    contrastar axiomas_adelanto_impar.txt
    echo "Adelantos mínimos de los 6800 padres en 16 fechas cotejados"
fi
if [[ $modo = cuatro || $modo = todo ]]; then
    g++ -std=c++17 -O3 -Wall -Wextra -fopenmp "$c/cuatro.cpp" -o cuatro
    OMP_NUM_THREADS=${OMP_NUM_THREADS:-5} ./cuatro "$padres" 30 ramas4.csv totales4.csv
    sha256sum ramas4.csv totales4.csv > cuatro_sha.txt
    programa cuatro --padres "$padres" --tramos "$ev/tramos_impar.csv" --ramas ramas4.csv \
        --totales totales4.csv --referencia "$zorro/por_resto_cuarto_20261215.jsonl" --fichas fichas4.csv > cuatro.txt
    contrastar cuatro.txt cuatro_sha.txt fichas4.csv
    lean --version > axiomas_cuatro.txt
    for f in FechaImpar ReglaImpar SoporteImpar AdelantoImpar IntervaloImpar CuatroImpares \
            CuentaPares DesplazaCuatro ContrasteCuatro RedondeoCuatro InicialCuatro AltasCuatro; do
        if [[ ! -e $f.olean ]]; then
            cp "$aqui/lean/$f.lean" .
            lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
            if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        fi
        case "$f" in
            CuatroImpares|*Cuatro|CuentaPares) cat "$f.log" >> axiomas_cuatro.txt;;
        esac
    done
    for grupo in inicios altas; do
        programa fichas_cuatro --tipo "$grupo" --destino "$grupo" --bloque 250 --fichas fichas4.csv
        (
            cd "$grupo"
            export LEAN_PATH="$PWD:$tmp"
            while read -r f; do
                lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
                if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
                cat "$f.log" >> "$tmp/axiomas_cuatro.txt"
            done < orden.txt
        )
    done
    contrastar axiomas_cuatro.txt
    echo "Candidatos por redondeo y 4811 progresiones cotejados"
fi
if [[ $modo = seis || $modo = todo ]]; then
    programa seis --h 45 > seis.txt
    lean --version > axiomas_seis.txt
    for f in FechaImpar ReglaImpar SoporteImpar AdelantoImpar IntervaloImpar CuatroImpares CuentaPares \
            DesplazaCuatro DesplazaSeis PilotoSeis Deriva Interseccion ColisionSeis PrimeraSeis; do
        if [[ ! -e $f.olean ]]; then
            cp "$aqui/lean/$f.lean" .
            lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
            if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        fi
        case "$f" in
            *Seis|Deriva|Interseccion) cat "$f.log" >> axiomas_seis.txt;;
        esac
    done
    contrastar seis.txt axiomas_seis.txt
    echo "Primer aporte de seis impares en 45 cotejado"
fi
if [[ $modo = racha6 || $modo = tardio || $modo = todo ]]; then
    lean --version > axiomas_racha6.txt
    for f in FechaImpar ReglaImpar SoporteImpar AdelantoImpar IntervaloImpar CuatroImpares \
            RachaInversa DosSitiosSeis BandaImpar RelojSeis UnicaSeis OptimaSeis \
            RedondeoSeis DesvioImpar OnceSeis AntesSeis; do
        if [[ ! -e $f.olean ]]; then
            cp "$aqui/lean/$f.lean" .
            lean -j1 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
            if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        fi
        case "$f" in
            *Seis|RachaInversa|BandaImpar|DesvioImpar) cat "$f.log" >> axiomas_racha6.txt;;
        esac
    done
    programa racha6 --hasta 172 --extras 1024 8192 > racha6.txt
    contrastar axiomas_racha6.txt racha6.txt
    echo "Certificadas las progresiones para todas las fechas desde 45"
fi
if [[ $modo = local || $modo = todo ]]; then
    compilar_control redes
    programa sitios --redes "$tmp/redes" --potencia 16 > sitios.txt
    compilar_control ultimo_impar
    ./ultimo_impar 756994904050345 58 > ultimo_impar.txt
    programa puentes --desde 1 --hasta 18 --pares 9 --impares 8 > puentes.txt
    programa anclas --limite 65536 --hasta 32 > anclas.txt
    for f in piloto37 contraste37; do programa "$f" --pares 30 --trits 14 --reloj 320 > "$f.txt"; done
    contrastar sitios.txt ultimo_impar.txt puentes.txt anclas.txt piloto37.txt contraste37.txt
    medir_inversas inversas 33/{0..2} 64/{0..2} 128/{0..6} 640/{0..4}
    medir_padres 160
    for d in 1 3 6; do
        programa uniforme --piloto "$p" --h 160 --d "$d" > "uniforme$d.txt"
        contrastar "uniforme$d.txt"
    done
    programa cilindros --pasos 9 --bits 4 > cilindros.txt
    programa escalera --plazo 1536 --cifras 18 > escalera.txt
    programa fragmentos --hasta 13 > fragmentos.txt
    programa salto_ternario --maximo 15 --extras 0 1 3 13 71 > salto_ternario.txt
    programa intervalos --indices 129 --reloj 10 > intervalos.txt
    contrastar cilindros.txt escalera.txt fragmentos.txt salto_ternario.txt intervalos.txt
    echo "Controles locales cotejados"
fi
if [[ $modo = local || $modo = altura || $modo = todo ]]; then
    compilar_control altura
    ./altura 160 16 0 1 2 3 > altura160.csv
    contrastar altura160.csv
    programa factores --evidencia "$ev" > factores.txt
    contrastar factores.txt
    if [[ $modo = altura || $modo = todo ]]; then
        ./altura 65536 256 0 1 2 3 > altura65536.csv
        ./altura 1048576 1024 0 1 2 3 > altura1048576.csv
        contrastar altura65536.csv altura1048576.csv
    fi
    echo "Intervalos de altura cotejados"
fi
if [[ $modo = clases || $modo = todo ]]; then
    compilar_control igualdades
    ./igualdades "$padres" 13 grupos.csv diferencias.csv > esquema.csv
    programa clases --archivo "$padres" --evidencia . --piloto "$p" --salida veinte.csv > clases.txt
    contrastar esquema.csv grupos.csv diferencias.csv veinte.csv clases.txt
    echo "Igualdades de decisiones por profundidad cotejadas"
fi
if [[ $modo = redes || $modo = todo ]]; then
    g++ -O3 -std=c++17 -fopenmp "$c/cobertura.cpp" -o cobertura
    programa miniatura "$tmp/cobertura"
    ./cobertura padre 58 16 4 > cob58.csv
    compilar_control redes
    ./redes G 59 $(python3 -c 'print(*(1<<h for h in range(7,25)))') > G59_extendido.csv
    head -17 G59_extendido.csv > G59.csv
    cut -d' ' -f1 "$padres" > restos.txt
    ./redes M restos.txt 6800.csv $(python3 -c 'print(*(str(1<<h)+"/"+str(1<<(h-q)) for h in range(12,29) for q in ([0,h//8,6] if h>=18 else [0])))') > M.csv
    sha256sum -c --quiet "$ev/redes.sha256"
    programa verificar_redes --directorio .
    ./redes g 59 16777216 | LC_ALL=C awk -F, '$1=="id" && $2!=$3 && $5>=212383+589824*$3 {print $0} $1!="id" {print $0}' > enlaces24.csv
    compilar_control terminales
    ./terminales 16777216 59 > directos24.txt
    programa ramas --origen directos24.txt --piloto "$p" --enlaces enlaces24.csv --destino . --plazo 59 --limite 8192 > ramas.txt
    programa ganancia --h 8192 --evidencia . --referencia "$ref" --salida ganancia_exacto.txt > ganancia.txt
    contrastar G59_extendido.csv enlaces24.csv aristas.csv histograma.csv raices.csv ramas.txt ganancia.txt ganancia_exacto.txt
    echo "Redes, cobertura y ganancias cotejadas"
fi
if [[ $modo = plazos || $modo = todo ]]; then
    compilar_control plazos
    compilar_control primera_llegada
    ./plazos "$padres" 29 piloto29.csv primero29.csv atomos29.csv > plazos29.csv 2> plazos29.txt
    ./primera_llegada primero29.csv piloto29.csv > llegada29.txt
    contrastar piloto29.csv primero29.csv atomos29.csv plazos29.csv plazos29.txt llegada29.txt
    echo "Censo de plazos y testigos cotejados"
fi
if [[ $modo = criba || $modo = todo ]]; then
    medir_inversas inversas8192 8192/{0..3}
    medir_inversas inversas8192_mas 8192/{4..6}
    medir_padres 8192
    echo "Conteo por sufijos cotejado"
fi
compilar_gmp() {
    local fuente=$1
    if [[ -n ${GMP_PREFIX:-} ]]; then
        arch=$(g++ -dumpmachine)
        g++ -std=c++17 -O3 -I"$GMP_PREFIX/include" -I"$GMP_PREFIX/include/$arch" "$c/$fuente.cpp" \
            "$GMP_PREFIX/lib/$arch/libgmpxx.a" "$GMP_PREFIX/lib/$arch/libgmp.a" -o "$fuente"
    else
        g++ -std=c++17 -O3 "$c/$fuente.cpp" -lgmpxx -lgmp -o "$fuente"
    fi
}
if [[ $modo = gmp || $modo = todo ]]; then
    compilar_gmp adelante
    for d in {0..6}; do ./adelante "$p/datos/perfil_30.txt" 8192 "$d"; done > directa.txt
    cmp directa.txt "$ev/adelante8192.txt"
    revisar_tablas --gmp directa.txt
    echo "Segundo conteo en GMP cotejado"
fi
if [[ $modo = ventana || $modo = todo ]]; then
    if [[ $modo = ventana ]]; then
        cp "$raton/Salidas.lean" "$aqui/lean/UltimaSalida.lean" .
        lean -j2 -o Salidas.olean Salidas.lean
        lean -j2 -DautoImplicit=false -o UltimaSalida.olean UltimaSalida.lean > UltimaSalida.log
        { lean --version; cat UltimaSalida.log; } > axiomas_salida.txt
        contrastar axiomas_salida.txt
    fi
    programa ventana --padres "$padres" --limite 1024 --contraste --casos \
        0/0/1 1/0/1 1/1/1 4/2/1 8/4/1 10/8/1 12/8/1 14/12/1 16/12/1 16/16/1 \
        16/16/3 18/16/3 18/18/3 19/17/3 20/16/3 20/19/3 > ventana.txt
    contrastar ventana.txt
    echo "Última salida y conteo por ventanas cotejados"
fi
if [[ $modo = cruce30 || $modo = todo ]]; then
    compilar_control cruce30
    ./cruce30 "$p/datos/perfil_30.txt" 14 0 16384 cruce30.csv > cruce30.txt
    gzip -dc "$ev/cruce30.csv.gz" | cmp - cruce30.csv
    programa contraste30 --perfil "$p/datos/perfil_30.txt" --datos cruce30.csv --qmax 14 > contraste30.txt
    contrastar cruce30.txt contraste30.txt
    echo "Catorce cifras adicionales en el paso 30 cotejadas"
elif [[ $modo = siete || $modo = gmp30 || $modo = exceso ]]; then
    gzip -dc "$ev/cruce30.csv.gz" > cruce30.csv
fi
if [[ $modo = siete || $modo = todo ]]; then
    programa siete --lean "$aqui/lean/Siete.lean" --cruce cruce30.csv --salida siete.csv > siete.txt
    programa traslado7 --archivo "$padres" --salida transferencias.csv --pruebas prefijos7.csv > traslado7.txt
    contrastar siete.txt siete.csv transferencias.csv prefijos7.csv traslado7.txt
    compilar_control neto7
    ./neto7 "$padres" transferencias.csv prefijos7.csv neto7.csv > neto7.txt
    contrastar neto7.csv neto7.txt
    programa certificados7 --transferencias transferencias.csv --prefijos prefijos7.csv --destino CertificadosSiete.lean
    for f in Siete Directos TrasladoSiete CertificadosSiete; do
        if [[ $f != CertificadosSiete ]]; then cp "$aqui/lean/$f.lean" .; fi
        lean -j2 -s 131072 -DautoImplicit=false -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
        if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
    done
    { lean --version; cat Siete.log Directos.log TrasladoSiete.log CertificadosSiete.log; } > axiomas_siete.txt
    contrastar axiomas_siete.txt
    echo "Testigos del piloto y de su traslado cotejados"
fi
if [[ $modo = exceso || $modo = todo ]]; then
    compilar_control exceso
    compilar_control digito
    ./exceso "$padres" 24 10 pesos24.bin > exceso24.csv
    contrastar exceso24.csv
    sha256sum -c "$ev/pesos24.sha256"
    ./digito 24 10 testigos24.csv pesosbis24.bin > bis24.csv
    tail -n +2 exceso24.csv | cut -d, -f1-6,8 | cmp - bis24.csv
    cmp pesos24.bin pesosbis24.bin
    contrastar testigos24.csv
    programa proyeccion --q 24 --anterior cruce30.csv --salida proyeccion24.csv proyectar \
        --resumen exceso24.csv --pesos pesos24.bin > proyeccion24.txt
    contrastar proyeccion24.csv proyeccion24.txt
    echo "Veinticuatro cifras en el paso 16 y su cruce con el 30 cotejados"
fi
if [[ $modo = exceso || $modo = comparar || $modo = todo ]]; then
    programa cola_exceso --resumen "$ev/exceso24.csv" --b 6 --limite 18 --plazo 480 \
        --salida cola24.csv > cola24.txt
    programa comparar --b 6 --p 16 --limite 18 --plazo 480 --hasta 130 --resumen "$ev/exceso24.csv" \
        --archivo "$zorro/evidencia_diez_padres.txt" --salida comparacion24.csv \
        --patrones sufijos16.csv > comparacion24.txt
    compilar_control sufijos
    ./sufijos 16 22 130 | cmp - sufijos16.csv
    contrastar cola24.csv cola24.txt comparacion24.csv comparacion24.txt sufijos16.csv
    echo "Cola de las inversiones y orden del piloto cotejados"
fi
if [[ $modo = gmp30 || $modo = todo ]]; then
    compilar_gmp coeficientes
    casos=(30/0 33/1 64/1 128/0 128/1 128/3 128/6 640/6 8192/{0..6})
    for caso in "${casos[@]}"; do
        cortes=()
        if [[ $modo = todo && ( $caso = 128/6 || $caso = 8192/6 ) ]]; then cortes=(45 serie6); fi
        ./coeficientes "${caso%/*}" "${caso#*/}" "${cortes[@]}" > "coef-${caso%/*}-${caso#*/}.csv"
    done
    programa combinar30 --cruce cruce30.csv --directorio . --evidencia "$ev" --salida combinacion.csv \
        --cotejar 128 --casos "${casos[@]}" > combinacion.txt
    contrastar combinacion.csv combinacion.txt
    programa proyeccion --q 24 --anterior cruce30.csv --salida combinado24.csv combinar \
        --tabla "$ev/proyeccion24.csv" --directorio . --referencia combinacion.csv > combinado24.txt
    contrastar combinado24.csv combinado24.txt
    echo "Cruce en el horizonte 8192 cotejado"
fi
if [[ $modo = sufijos6 || $modo = todo ]]; then
    if [[ $modo = sufijos6 ]]; then
        compilar_control digito
        ./digito 24 1 testigos24.csv pesos24.bin > digito24.csv
        compilar_gmp coeficientes
        for h in 128 8192; do ./coeficientes "$h" 6 45 serie6 > "coef-$h-6.csv"; done
    fi
    sha256sum -c --quiet "$ev/pesos24.sha256" "$ev/sufijos6.sha256"
    programa sufijos6 --directorio . --evidencia "$ev" --salida sufijos6.csv --extendida serie6.csv > sufijos6.txt
    contrastar sufijos6.csv serie6.csv sufijos6.txt
    echo "Ganancias netas del paso 45 y de la serie completa cotejadas"
fi
if [[ $modo = anterior6 || $modo = todo ]]; then
    compilar_control negativas6
    compilar_control anterior6
    compilar_control otras6
    ./negativas6 73 52 > negativas6.csv
    ./anterior6 20 > anterior6.csv
    ./otras6 < negativas6.csv > otras6.csv
    programa cota6 --frente negativas6.csv --anterior anterior6.csv --otras otras6.csv \
        --plazo 300 > cota6.txt
    contrastar negativas6.csv anterior6.csv otras6.csv cota6.txt
    echo "Reuniones anticipadas y cota sin límite para el socio cotejadas"
fi
if [[ $modo = tardio || $modo = todo ]]; then
    programa pesos27 --margen 14 --plazo 240 --negativos 36 > pesos27.txt
    compilar_control prefijos27
    ./prefijos27 pesos27.txt "$padres" > prefijos27.csv
    contrastar pesos27.txt prefijos27.csv
    if [[ ! -e orden.txt ]]; then
        cat > orden.lean <<'ORDEN'
import QuinceMenos
open QuinceMenos
#eval IO.println (String.intercalate " " (pendientes.map toString))
ORDEN
        lean orden.lean > orden.txt
    fi
    programa filas27 --tabla prefijos27.csv --orden orden.txt --destino Filas27.lean --bloque 125
    lean --version > axiomas_tardio.txt
    for f in Conservacion DosDestinos TresSitios SocioTardio Tardio27 Filas27; do
        case "$f" in
            Conservacion|DosDestinos|TresSitios) cp "$zorro/$f.lean" .; opciones=();;
            Filas27) opciones=(-DautoImplicit=false);;
            *) cp "$aqui/lean/$f.lean" .; opciones=(-DautoImplicit=false);;
        esac
        lean -j1 -s 131072 "${opciones[@]}" -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
        if grep -E 'sorryAx|uses .sorry.|error:|ofReduceBool' "$f.log"; then exit 1; fi
        case "$f" in
            SocioTardio|Tardio27|Filas27) cat "$f.log" >> axiomas_tardio.txt;;
        esac
    done
    contrastar axiomas_tardio.txt
    programa cotejo27 --lab "$zorro" --padres "$padres" --tabla prefijos27.csv --pesos pesos27.txt \
        --plazo 240 --hasta 18 > cotejo27.txt
    contrastar cotejo27.txt
    echo "Una progresión por fecha desde 29 en cada uno de los 6800 padres"
fi
