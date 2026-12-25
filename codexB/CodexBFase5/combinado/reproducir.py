"""Reproduce los lotes del ataque conjunto sin escribir en SQLite.

La opción completa regenera en un directorio nuevo y compara con los
ficheros versionados. El modo contraste trabaja sobre éstos directamente.
Las verificaciones se ejecutan en procesos separados y secuenciales.
"""

import argparse
import gzip
from itertools import zip_longest
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


AQUI = Path(__file__).resolve().parent


def ejecutar(nombre, *args):
    print("Ejecutando", nombre, *args, flush=True)
    subprocess.run([sys.executable, "-I", "-B", "-u", str(AQUI/(nombre+".py")),
                    *map(str, args)], check=True)


def verificar(nuevo):
    # La cabecera o el compresor pueden variar entre versiones de Python.
    with gzip.open(AQUI/nuevo.name) as f, gzip.open(nuevo) as g:
        for n, (a, b) in enumerate(zip_longest(f, g), 1):
            if a != b:
                raise ValueError(("No coincide", nuevo, n))
    print("Coincide", nuevo.name, flush=True)


def reproducir(raiz, temporal, completa, grupo):
    raiz = raiz.resolve()
    evidencia = raiz/"depuracion/fase4_20261218/evidencia"
    padres = raiz/"depuracion/zorro20261213/padres_tres_20261215.txt"
    lean = AQUI.parent/"cruces"

    def archivo(nombre):
        return (temporal if completa else AQUI)/(nombre+".jsonl.gz")

    primero, mapa, esquinas = map(archivo, ("inicial", "mapa", "esquinas"))
    fijo, frontera = map(archivo, ("exclusiones389", "exclusiones"))
    minimos, presion, retrasos = map(archivo, ("minimos", "presion", "retrasos"))
    if grupo in ("todos", "primero"):
        if completa:
            ejecutar("ensayo", "--raiz", raiz, "--salida", primero)
            verificar(primero)
            ejecutar("mapa", "--raiz", raiz, "--tope", 512, "--salida", mapa)
            verificar(mapa)
        ejecutar("contraste", "--raiz", raiz, "--lote1", primero, "--lote2", mapa)
        ejecutar("destino", "control", "--lote", mapa)
        if completa:
            ejecutar("destino", "generar", "--evidencia", evidencia, "--reloj", 721,
                     "--tope", 1024, "--salida", esquinas)
            verificar(esquinas)
            for modo, salida in (("fijo", fijo), ("frontera", frontera)):
                previa = temporal/(modo+".jsonl")
                ejecutar("negativos", "--fuente", esquinas, "--destino", previa,
                         "--modo", modo, "--maximo", 32)
                ejecutar("centros", "--entradas", previa, "--salida", salida,
                         "--bits", 14, "--niveles", 7)
                verificar(salida)
        ejecutar("contraste_frontera", "--archivo", esquinas, "--evidencia", evidencia,
                 "--bits", 13, "--fijo", fijo, "--frontera", frontera)
        if completa:
            ejecutar("minimos", "--evidencia", evidencia, "--candidatos", esquinas,
                     "--fijo", fijo, "--frontera", frontera, "--salida", minimos)
            verificar(minimos)
        ejecutar("contraste_red", "--lote", minimos, "--mapa", mapa)
        if completa:
            ejecutar("presion", "--padres", padres, "--salida", presion)
            verificar(presion)
        ejecutar("contraste_presion", "--evidencia", evidencia, "--lote", presion)
        if completa:
            ejecutar("retrasos", "--fuente", frontera, "--salida", retrasos)
            verificar(retrasos)
        ejecutar("contraste_retrasos", "--fuente", frontera, "--lote", retrasos, "--lean", lean)
        ejemplo = temporal/"escalones.jsonl.gz"
        ejecutar("escalones", "--padres", padres, "--salida", ejemplo)
        verificar(ejemplo)
    if grupo in ("todos", "extension"):
        recibo = raiz/"codexB/CodexBDieciseis"
        pendientes = recibo/"CodexBPendientes16.csv"
        if grupo == "extension":
            # Mantener los insumos de la tanda previa y verificar de nuevo
            # las ampliaciones aunque no se quiera repetir la primera tanda.
            esquinas, retrasos, ejemplo = (AQUI/(k+".jsonl.gz") for k in
                                          ("esquinas", "retrasos", "escalones"))
        for nombre in ("diferencias", "alturas", "ternas", "plantillas", "descuento", "cinco"):
            lote = archivo(nombre)
            salida = ["--salida", lote]
            control = ["--lote", lote]
            if nombre in ("diferencias", "alturas"):
                entradas = ["--esquinas", esquinas]
                if nombre == "diferencias":
                    entradas.extend(["--retrasos", retrasos, "--escalones", ejemplo])
                salida.extend(entradas)
                control.extend(entradas)
            elif nombre == "descuento":
                resumen = lote.with_name("descuento.csv")
                salida.extend(["--padres", padres, "--recibo", recibo, "--resumen", resumen])
                control.extend(["--evidencia", evidencia, "--recibo", recibo, "--resumen", resumen])
            else:
                salida.extend(["--padres", padres, "--pendientes", pendientes])
                control.extend(["--evidencia", evidencia])
                if nombre in ("plantillas", "cinco"):
                    control.extend(["--lean", lean])
                if nombre == "cinco":
                    salida.extend(["--buscar-hasta", 15942])
                if nombre == "plantillas":
                    salida.extend(["--intentos", 3342])
            if completa:
                ejecutar(nombre, *salida)
                verificar(lote)
                if nombre == "descuento" and resumen.read_text() != (AQUI/resumen.name).read_text():
                    raise ValueError("Resumen de 50 tritos")
            ejecutar("contraste_"+nombre, *control)
    print("Controles del ataque conjunto terminados")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--modo", choices=["completa", "contraste"], required=True)
    p.add_argument("--grupo", choices=["todos", "primero", "extension"], default="todos")
    p.add_argument("--salida", type=Path, help="carpeta nueva para conservar los cálculos")
    args = p.parse_args()
    if args.salida:
        args.salida.mkdir(parents=True)
        reproducir(args.raiz, args.salida, args.modo == "completa", args.grupo)
    else:
        with TemporaryDirectory() as temp:
            reproducir(args.raiz, Path(temp), args.modo == "completa", args.grupo)
