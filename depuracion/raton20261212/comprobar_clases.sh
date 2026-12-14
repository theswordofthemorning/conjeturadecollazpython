#!/bin/sh
# Recibe la carpeta temporal absoluta con NuevasMarcas y PlazoPotencia compilados.
set -eu
cd "$(dirname "$0")"
directorio=${1:?Indicar el directorio temporal de comprobar_ocho.sh}
test -f "$directorio/NuevasMarcas.olean"
test -f "$directorio/PlazoPotencia.olean"
export LEAN_PATH="$directorio"
lean --version

revisar_modulo() {
    lean -j2 -o "$directorio/$1.olean" "$1.lean" > "$directorio/$1.log" 2>&1 || {
        cat "$directorio/$1.log"
        exit 1
    }
    cat "$directorio/$1.log"
    grep -q 'depends on axioms' "$directorio/$1.log"
    if grep -q 'sorryAx' "$directorio/$1.log"; then exit 1; fi
}

revisar_modulo CuatroNiveles
revisar_modulo PotencialInverso
revisar_modulo InterpolarPeso
revisar_modulo FrecuenciaSesentaTres
revisar_modulo TresNiveles
revisar_modulo PlazoTresNiveles
revisar_modulo SumaDePares
revisar_modulo CadenaDeCortes
revisar_modulo PrecioDeCortes
revisar_modulo CambiosFantasma
revisar_modulo PrecioFantasma
revisar_modulo CuentaCamaleonas
revisar_modulo ArmarCamaleonas
revisar_modulo RealizarCamaleonas
revisar_modulo NivelesCamaleonas
revisar_modulo RetornoCamaleonas
python3 -B control_maximo_camaleonas.py --tabla > "$directorio/automata_python.txt"
sed -n '/^def fila (s : Fin 29)/,/^$/p' AutomataCamaleonas.lean | sed '$d' > "$directorio/automata_lean.txt"
cmp "$directorio/automata_python.txt" "$directorio/automata_lean.txt"
revisar_modulo AutomataCamaleonas
revisar_modulo LecturaCamaleonas
revisar_modulo IntervaloCamaleonas
revisar_modulo TechoCamaleonas
revisar_modulo AlcanzarCamaleonas
revisar_modulo EspectroCamaleonas
revisar_modulo CriterioCamaleonas
revisar_modulo ProductoImpares
revisar_modulo TamanoCamaleonas
revisar_modulo BordeCamaleonas
revisar_modulo PrimeraCamaleonas
revisar_modulo RangosCamaleonas
revisar_modulo SeparacionRangos
revisar_modulo MitadesCamaleonas
revisar_modulo TamanoMitades
revisar_modulo IntervalosRangos
revisar_modulo DecimaMitades
revisar_modulo ReduccionMitades
revisar_modulo TramoComun
revisar_modulo QuintaMitades
revisar_modulo FraccionMitades
revisar_modulo TransporteRacional
revisar_modulo ParesOnce
revisar_modulo DispersionOnce
revisar_modulo FraccionInterior
revisar_modulo CadaVeinte
revisar_modulo RestosMitades
revisar_modulo PrefijoControlado
revisar_modulo MaximosPeso
revisar_modulo AjustarMaximos
revisar_modulo TechoDelCorte
revisar_modulo PerfilMaximos
revisar_modulo EquivalenciaCortes
revisar_modulo MinimosPerfil
revisar_modulo NumeradorVariable
revisar_modulo CajaMitades
revisar_modulo FiltroMitades
revisar_modulo CandidatasPerfil
revisar_modulo SufijoTernario
revisar_modulo EmpalmePerfil
revisar_modulo VentanasPerfil
python3 -B control_empalme_camaleonas.py --hasta 10 --escalas 2 3 8 --ventanas 0 10 20 > "$directorio/empalme_camaleonas.txt"
cmp "$directorio/empalme_camaleonas.txt" evidencia_empalme_camaleonas.txt
python3 -B control_perfil_camaleonas.py --filtro 8 --prefijos 14 --inversas 48 --escalas 2 3 8 > "$directorio/perfil_camaleonas.txt"
cmp "$directorio/perfil_camaleonas.txt" evidencia_perfil_camaleonas.txt
python3 -B control_fracciones_camaleonas.py --hasta 10 --escalas 1 2 8 20 > "$directorio/fracciones_camaleonas.txt"
cmp "$directorio/fracciones_camaleonas.txt" evidencia_fracciones_camaleonas.txt
python3 -B control_rangos_camaleonas.py --hasta 64 --plazo 20 --coberturas 10 --escalas 1 2 8 --bordes 1 5 > "$directorio/rangos_camaleonas.txt"
cmp "$directorio/rangos_camaleonas.txt" evidencia_rangos_camaleonas.txt
python3 -B control_maximo_camaleonas.py --hasta 729 --cotejo 13 --inicios 4096 --plazo 1200 --escalas 1 2 8 100 > "$directorio/maximo_camaleonas.txt"
cmp "$directorio/maximo_camaleonas.txt" evidencia_maximo_camaleonas.txt
python3 -B control_cuenta_camaleonas.py --hasta 180 --tramos 12 --realizar 14 --vueltas 50000 > "$directorio/cuenta_camaleonas.txt"
cmp "$directorio/cuenta_camaleonas.txt" evidencia_cuenta_camaleonas.txt
python3 -B control_tres_niveles.py --rondas 45 --tabla > "$directorio/tabla_inversa.txt"
sed -n '/^def tabla : List Nat :=$/,/^$/p' PotencialInverso.lean | sed '1d;$d' > "$directorio/tabla_lean.txt"
cmp "$directorio/tabla_inversa.txt" "$directorio/tabla_lean.txt"
python3 -B control_tres_niveles.py --rondas 45 --hasta 729 --plazos 0 1 5 11 20 > "$directorio/tres_niveles.txt"
cmp "$directorio/tres_niveles.txt" evidencia_tres_niveles.txt
python3 -B control_cambios_fantasma.py --hasta 1024 --plazo 300 --cotejo 32 --largo 3 --suma 16 > "$directorio/cambios_fantasma.txt"
cmp "$directorio/cambios_fantasma.txt" evidencia_cambios_fantasma.txt
revisar_modulo UnParRozier
revisar_modulo CasoRozier
revisar_modulo ContraejemploRozier
python3 -B generar_certificado_rozier.py --salida "$directorio/CertificadoLBH.lean"
cmp "$directorio/CertificadoLBH.lean" CertificadoLBH.lean
revisar_modulo CertificadoLBH
revisar_modulo DefectoMarca
revisar_modulo FechasMarca
revisar_modulo DesfaseMarca
python3 -B control_clases_marca.py --defecto 128 --ancho 9 --cotejo 156 --muestras 4 5 19 75 128 > "$directorio/clases_marca.txt"
cmp "$directorio/clases_marca.txt" evidencia_clases_marca.txt
python3 -B control_fechas_marca.py --hasta 256 --plazo 10000 --muestras evidencia_clases_grandes.txt > "$directorio/fechas_marca.txt"
cmp "$directorio/fechas_marca.txt" evidencia_fechas_marca.txt

if test "${COMPROBAR_FINITAS:-0}" = 1; then
    for paquete in ../gao20260920/formal/.lake/packages/*
    do
        if test -d "$paquete/.lake/build/lib/lean"; then
            LEAN_PATH="$LEAN_PATH:$PWD/$paquete/.lake/build/lib/lean"
        fi
    done
    revisar_modulo SumaMarcas
    revisar_modulo ProductoMarcas
    revisar_modulo ClasesFinitas
    revisar_modulo Representantes
    revisar_modulo DesfasesAislados
    revisar_modulo DesfaseInverso
    revisar_modulo DensidadAdelantos
    revisar_modulo PrecisionEntrada
    revisar_modulo SepararEntradas
    revisar_modulo ParidadesEntrada
    revisar_modulo EjemploEntradas
    revisar_modulo ImagenesEntrada
    revisar_modulo PresupuestoEntrada
    revisar_modulo AjustesEntrada
    revisar_modulo BloquesEntrada
    python3 -B control_entradas.py --hasta 512 --plazo 12000 --distancia 64 --umbral 128 --cotejo 35 --sitios 1 2 5 10 16 40 470 --cantidades 1 4 8 --fraccion 306 485 > "$directorio/entradas.txt"
    cmp "$directorio/entradas.txt" evidencia_entradas.txt
fi
