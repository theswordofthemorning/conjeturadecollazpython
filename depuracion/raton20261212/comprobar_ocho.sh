#!/bin/sh
# Regenerar y compilar cada tabla en un directorio temporal vacío.
set -eu
cd "$(dirname "$0")"
directorio=$(mktemp -d)
trap 'rm -rf "$directorio"' EXIT
export LEAN_PATH="$directorio"
lean --version

compilar_local() {
    lean -o "$directorio/$1.olean" "$1.lean"
}

compilar_generado() {
    (cd "$directorio" && lean -o "$1.olean" "$1.lean")
}

python3 -B banda_doce.py 768 --lean "$directorio/BandaDoce.lean" \
    --impares "$directorio/BandaSeis.lean" > "$directorio/doce.txt"
cmp "$directorio/doce.txt" evidencia_banda_doce.txt
python3 -B descenso_ramas.py 4096 30000 6 --lean "$directorio/RamasTabla.lean" \
    > "$directorio/descenso.txt"
cmp "$directorio/descenso.txt" evidencia_descenso_ramas.txt
python3 -B multiplo_ramas.py --multiplo 9 --inicio 36 --factor 2048 --nodos 30000 --niveles 8 \
    --lean "$directorio/TablaNueve.lean" > "$directorio/nueve.txt"
cmp "$directorio/nueve.txt" evidencia_multiplo_nueve.txt
python3 -B control_veintisiete.py caminos_veintisiete.txt --lean "$directorio/TablaVeintisiete.lean"
for modulo in Salidas PuenteFases Copa TresUnos LimitesTres ReduccionTres MapaFamilias \
    UnPasoMas InicioTernario DiferenciaTrece DesfaseTrece SaltoTrece BloquesTrece SieteRelojes Banda
do
    compilar_local "$modulo"
done
compilar_generado BandaDoce
compilar_generado BandaSeis
for modulo in BandaIntervalo BandaSiete BandaEscalas DescensoRamas
do
    compilar_local "$modulo"
done
compilar_local MultiploRamas
compilar_generado TablaNueve
compilar_generado TablaVeintisiete
compilar_local FamiliaVeinte
compilar_generado RamasTabla
compilar_local FamiliaOnce
for modulo in TransporteOnce TablasOcho AlturaTerminal DemoraOcho SieteJuntos CruceOnce CadenaOnce FuegoOnce BarreraOnce DirigirOnce PrefijoOnce FaseSiete SieteEnClase RetiroSiete PosicionesOnce TreceFases VeintitresOnce EsperaOnce Salida472 ReducirAltura SeisMenores BaseAlturas CuatroPuentes VentanaVeinte FranjaVeinte BarreraFranja PruebaMersenne BarreraMersenne OptimoMersenne RelojesMersenne CatorceMersenne CompararAlturas ProgresionesMersenne VerticeMersenne EjemploVertice VecindadMersenne PositivasP VecindadP MargenP MargenSeparacion MargenEstados MargenPeriodo MargenOptimo MargenEjemplos MargenFinito MargenCiclo MargenIndice MargenY IndiceFijo IndiceRapido IndiceLento IndiceOscila SalidaIndice SalidaPesos SalidaTestigos SalidaCifras SalidaExacta SalidaSiete SalidaComun SalidaVentaja SalidaEjemplo CotaRama PuentesSalida EnlaceSalida SegundaImagen RelojesLibres RamaVeinte DemoraComun MinimoLibre TreintaDos InicioMersenne
do
    compilar_local "$modulo"
done
compilar_local CadenaFases
python3 -B cadena_fases.py pasos_fases.txt --parametros 1 2 3 4 5 7 9 81 243 65537 1208925819614629174706176 --lean "$directorio/TablaFases.lean" > "$directorio/fases.txt"
cmp "$directorio/fases.txt" evidencia_cadena_fases.txt
compilar_generado TablaFases
compilar_local CorteFases
for m in DosRaices LeyPositiva EscalaTres BaseExponentes; do compilar_local "$m"; done
python3 -B control_ley_positiva.py --parametros 0 1 2 3 4 5 9 47 243 1208925819614629174706176 --limite 100000 > "$directorio/positiva.txt"
cmp "$directorio/positiva.txt" evidencia_ley_positiva.txt
compilar_local NucleoPositivo
compilar_local DescensoPositivo
compilar_local LlegadaNucleo
python3 -B control_nucleo.py pasos_nucleo.txt --exponente 7 --inicio 36 --parametros 0 1 2 3 4 5 7 9 81 243 65537 1208925819614629174706176 --lean "$directorio/TablaNucleo.lean" --llegada "$directorio/TablaLlegada.lean" > "$directorio/nucleo.txt"
cmp "$directorio/nucleo.txt" evidencia_nucleo.txt
compilar_generado TablaNucleo
compilar_generado TablaLlegada
for m in ElevarNucleo EscalaNucleo FuegoNucleo CiclosNucleo; do compilar_local "$m"; done
python3 -B control_fuego_nucleo.py --alturas 1 3 35 36 37 38 39 95 96 97 120 241 480 960 1025 --copias 1 2 3 7 81 65537 --potencias 1 2 3 6 7 14 48 49 68 100 > "$directorio/fuego_nucleo.txt"
cmp "$directorio/fuego_nucleo.txt" evidencia_fuego_nucleo.txt
for m in PodaMersenne RelojCimas TablaCimas ClasesCimas CatorceCimas SincroniaNucleo PlazoNucleo MenoresCimas RestoNucleo; do compilar_local "$m"; done
python3 -B control_cimas.py --hasta 1025 --copias 0 1 2 7 81 243 65537 1208925819614629174706176 > "$directorio/cimas.txt"
cmp "$directorio/cimas.txt" evidencia_cimas.txt
for m in PlazoRama PermutarRama CuentaRama CimaRama ExcepcionesRama CortesRama FrecuenciaRama FrecuenciaMersenne FrecuenciaNucleo PeriodoNucleo VecinoRama UnBitRama EjemplosUnBit; do compilar_local "$m"; done
python3 -B control_bloques_rama.py --bits 0 1 2 3 4 5 6 7 8 9 10 12 14 16 17 --directo 8 --ancho 4 --centros 4 22 40 238 274 1466 549755813887 1329227995784915872903807060280344575 2658455991569831745807614120560689151 35889155886192728568402790627569303464 --hasta 4096 --extra 90 --replicas 0 1 2 7 81 65537 1208925819614629174706176 > "$directorio/bloques_rama.txt"
cmp "$directorio/bloques_rama.txt" evidencia_bloques_rama.txt
for m in CuentaExtensiones UmbralExtensiones CosteExtensiones BloqueMersenne BloqueFila ExponenteDoce ClaseDoce DescensoExtensiones CapasMarcas NuevasMarcas RelojesMarcas CimasSinDescenso ParesMarcas DobleMarcas SubidasMarcas
do
    compilar_local "$m"
done
python3 -B control_extensiones.py --bits 0 1 2 3 4 5 8 9 10 14 16 --alturas 300 301 302 303 364 365 876 1388 --momento 12 --copias 0 1 2 3 729 65537 1208925819614629174706176 --marcas 1024 > "$directorio/extensiones.txt"
cmp "$directorio/extensiones.txt" evidencia_extensiones.txt
python3 -B control_nuevas_marcas.py --maximo 17 --directo 10 --relojes 240 > "$directorio/nuevas_marcas.txt"
cmp "$directorio/nuevas_marcas.txt" evidencia_nuevas_marcas.txt
python3 -B control_doble_marcas.py --terminos 30 --bloques 29 --relojes 160 --primera 4096 6000 12 > "$directorio/doble_marcas.txt"
cmp "$directorio/doble_marcas.txt" evidencia_doble_marcas.txt
lean -j1 -s 262144 -o "$directorio/CitaTardia.olean" CitaTardia.lean
python3 -B control_primera_cita.py --indice 3547 --margen 54349 --tope 150000 --ancho 16 > "$directorio/primera_cita.txt"
cmp "$directorio/primera_cita.txt" evidencia_primera_cita.txt
for m in VerticePotencia CertificadoPotencia BloquesPotencia PlazoPotencia LongitudPotencia EjemplosPotencia PresupuestoPotencia
do
    compilar_local "$m"
done
sh comprobar_clases.sh "$directorio"
python3 -B control_potencias.py --inicial 130 --directo 192 --prefijos 1024 128 4096 --enteros 32 25 --exponentes 10 19 --bloques 7 8 9 > "$directorio/potencias.txt"
cmp "$directorio/potencias.txt" evidencia_potencias.txt
python3 -B control_reunion_potencias.py --anchos 0 1 2 4 8 16 32 --semilla 20261213 --intentos 64 > "$directorio/reunion_potencias.txt"
cmp "$directorio/reunion_potencias.txt" evidencia_reunion_potencias.txt
python3 -B ocho_relojes.py --horizontes 91 92 110 111 128 150 151 256 512 1024 --copias 2 --limite 20000 --periodos 4 8 12 15 > "$directorio/ocho.txt"
cmp "$directorio/ocho.txt" evidencia_ocho_relojes.txt
python3 -B cadena_once.py --tramos 1 2 3 8 16 32 64 --colas 3 4 10 11 65 66 127 --limite 30000 > "$directorio/cadena.txt"
cmp "$directorio/cadena.txt" evidencia_cadena_once.txt
python3 -B fuego_once.py --tope 4608 --vueltas 0 1 2 19 128 > "$directorio/fuego.txt"
cmp "$directorio/fuego.txt" evidencia_fuego_once.txt
python3 -B dirigir_siete.py --hasta 165 --bits 5 --alturas 0 1 33 66 99 132 134 165 462 1122 5082 10032 --copias 0 1 19 4097 --candidatos 7 > "$directorio/dirigir.txt"
cmp "$directorio/dirigir.txt" evidencia_dirigir_siete.txt
python3 -B retirar_fases.py --alturas 0 1 15 18 52 53 54 55 85 132 512 5082 --copias 0 1 19 4097 --profundidades 0 1 2 7 23 65 --corte 8192 > "$directorio/retiro.txt"
cmp "$directorio/retiro.txt" evidencia_retirar_fases.txt
python3 -B salida_472.py --alturas 53 54 55 56 59 85 132 512 5082 --copias 0 1 2 3 4 5 6 7 8 4097 --corte 8192 > "$directorio/salida_472.txt"
cmp "$directorio/salida_472.txt" evidencia_salida_472.txt
python3 -B control_veinte.py --alturas 49 50 53 54 55 56 60 61 67 68 74 75 76 77 78 96 97 98 194 6072 10032 --copias 0 1 19 4097 --corte 8192 > "$directorio/veinte.txt"
cmp "$directorio/veinte.txt" evidencia_control_veinte.txt
python3 -B control_franja.py --potencias 0 1 2 3 10 11 12 22 37 100 --copias 0 1 19 4097 --vueltas 1 2 3 8 20 128 > "$directorio/franja.txt"
cmp "$directorio/franja.txt" evidencia_franja_veinte.txt
python3 -B control_mersenne.py --desde 120 --hasta 960 --paso 1 --limite 30000 --barrera 320 --borde 119 > "$directorio/mersenne.txt"
cmp "$directorio/mersenne.txt" evidencia_mersenne.txt
python3 -B control_catorce.py --periodos 2 --tope 80 > "$directorio/catorce.txt"
cmp "$directorio/catorce.txt" evidencia_catorce.txt
python3 -B control_vertice.py --n 0 --m 0 --bloque 8 --saltos 7 --fichas 119 --cortos 512 --alturas 5 6 7 8 9 12 13 14 15 16 22 23 42 63 90 119 132 --copias 0 1 7 123 > "$directorio/vertice.txt"
cmp "$directorio/vertice.txt" evidencia_vertice.txt
python3 -B control_vecindad.py --alturas 0 29 30 31 34 40 64 100 148 256 500 --bits 5 6 7 8 9 10 --copias 1 2 3 --limite 1000 --cantidad 128 --tope 3100 > "$directorio/vecindad.txt"
cmp "$directorio/vecindad.txt" evidencia_vecindad.txt
python3 -B control_separacion.py --alturas 148 149 150 271 872 873 874 875 1000 2026 --factores 1 27 81 --prueba 7 --limite 8192 > "$directorio/separacion.txt"
cmp "$directorio/separacion.txt" evidencia_separacion.txt
python3 -B control_fijo.py --factores 1 3 5 7 27 81 13579 --margenes 3 4 8 21 40 41 64 128 256 512 817 --copias 0 1 7 123 > "$directorio/fijo.txt"
cmp "$directorio/fijo.txt" evidencia_fijo.txt
python3 -B control_salida_indice.py --factores 1 5 --duraciones 768 1024 --mostrar 1024 --copias 0 1 7 > "$directorio/salida_indice.txt"
cmp "$directorio/salida_indice.txt" evidencia_salida_indice.txt
python3 -B control_enlace_salida.py --filas 0 1 2 3 4 5 6 7 12 81 768 1024 123456789 --copias 0 1 2 7 > "$directorio/enlace_salida.txt"
cmp "$directorio/enlace_salida.txt" evidencia_enlace_salida.txt
python3 -B control_rama_veinte.py --semillas 0 1 20 101 1466 --plazos 1 2 3 4 5 7 9 11 13 15 --pares 256 > "$directorio/rama_veinte.txt"
cmp "$directorio/rama_veinte.txt" evidencia_rama_veinte.txt
python3 -B control_treinta_dos.py --parametros 1 2 3 4 5 7 9 81 243 65537 --raices 81 --pares 128 > "$directorio/treinta_dos.txt"
cmp "$directorio/treinta_dos.txt" evidencia_treinta_dos.txt
