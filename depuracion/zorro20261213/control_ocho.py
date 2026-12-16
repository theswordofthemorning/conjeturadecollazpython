"""Contraste directo de los bordes, cobertura de partes y planes de ocho."""
import argparse
import hashlib
import json
import os
import subprocess
from collections import Counter
from math import factorial, prod
from pathlib import Path

from plan_ocho import contraste, generar


def exigir(condicion, lugar):
    if not condicion:
        raise ValueError(lugar)


def permutaciones(lista):
    # El orden de dos posiciones fijas se cuenta sin reemplazo.
    m = Counter(lista)
    n = factorial(8)//prod(factorial(a) for a in m.values())
    a, b = m[35] > 0, m[46]
    primer = n*b//8
    dos = n*b*(b-1)//56
    return [n, n*a, n*(b > 0), n*(a and b > 0), n, primer, primer, dos]


def plan(h, carpeta=None):
    filas = list(generar(h))
    grupos = []
    cantidad, segundo = contraste(h, lambda lista: grupos.append(permutaciones(lista)))
    exigir(filas == segundo, (h, "planes"))
    if carpeta is not None:
        guardadas = []
        for linea in (carpeta / f"plan{h}.txt").read_text().splitlines():
            d, t, minimo, largo, *opciones = map(int, linea.split())
            exigir(len(opciones) == largo, (h, d, t))
            guardadas.append((d, t, minimo, opciones))
        exigir(guardadas == filas, (h, "plan guardado"))
    tabla = {(d, t): (m, fechas) for d, t, m, fechas in filas}
    control = [f[c] for f in series(h, tabla) for c in ("total", "formula", "copa", "ambas")]
    exigir(control == list(map(sum, zip(*grupos))), (h, "permutaciones"))
    return cantidad, tabla


def rango(h, inicio, parte, cantidad):
    def limite(p):
        return inicio + (2**(h+1)-inicio)*p//cantidad
    return [h, limite(parte), limite(parte+1)]


def directo(h, inicio, fin, tabla):
    """Pasos unitarios y dos pruebas de divisibilidad, sin filtros de paridad."""
    cuenta = [0]*8
    base = 2**h

    def seguir(k, a, d, t):
        anterior = 0
        for j in tabla[d, t][1]:
            for _ in range(j-anterior):
                a = (3*a+1)//2 if a % 2 else a//2
            anterior = j
            for coeficiente, resto in ((9, 2), (81, 20)):
                m, r = divmod(a-resto, coeficiente)
                if r or not base <= m < k:
                    continue
                if d < 7 and m < tabla[d+1, t+j][0]:
                    continue
                cuenta[d] += 1
                if d < 7:
                    seguir(m, a, d+1, t+j)

    for k in range(inicio, fin):
        seguir(k, 9*k+2, 0, 0)
        seguir(k, 81*k+20, 0, 0)
    return [h, inicio, fin]+cuenta


def bordes(args):
    entorno = dict(os.environ, OMP_NUM_THREADS="1")
    lados = 0
    for h in range(args.desde, args.hasta+1):
        _, tabla = plan(h, args.carpeta)
        for p in (0, 65535):
            intervalo = rango(h, tabla[0, 0][0], p, 65536)
            linea = directo(*intervalo, tabla)
            lados += 2*(intervalo[2]-intervalo[1])
            for programa in args.programas:
                ruta = args.carpeta / f"plan{h}.txt"
                datos = subprocess.check_output([programa.resolve(), str(h), ruta,
                                                 str(p), "65536"], env=entorno, text=True)
                observada = list(map(int, datos.split()))
                exigir(len(observada) == 12 and observada[:-1] == linea, (programa, p, h))
            print(p, *linea, flush=True)
    print("Lados contrastados", lados)


def series(h, tabla):
    # Cada palabra ordenada tiene una sola continuación de estados al leerla.
    actual = Counter({(0, False, False, False, False): 1})
    for d in range(8):
        nuevo = Counter()
        for (t, ini, _, a, b), n in actual.items():
            for j in tabla[d, t][1]:
                primero = ini if d else j == 46
                nuevo[t+j, primero, j == 46, a or j == 35, b or j == 46] += n
        actual = nuevo
    total = sum(actual.values())
    for nombre, i in (("duraciones_ocho", 3), ("extremos_ocho", 1)):
        f = sum(n for p, n in actual.items() if p[i])
        c = sum(n for p, n in actual.items() if p[i+1])
        ambas = sum(n for p, n in actual.items() if p[i] and p[i+1])
        exigir(f+c-ambas == total if i == 3 else f == c, (h, nombre))
        yield dict(serie=nombre, fecha="2026-12-16", indice=h, plazo=6*h//5,
                   total=total, formula=f, copa=c, ambas=ambas)


def combinar(args):
    lineas = []
    for h in range(20, 36):
        partes = 1 << max(0, h-28)
        for parte in range(partes):
            nombre = f"r{h:02d}-{parte:03d}"
            a, b = [list(map(int, (ruta/nombre).read_text().split())) for ruta in args.rutas]
            exigir(len(a) == len(b) == 12 and a[:-1] == b[:-1], nombre)
            lineas.append(" ".join(map(str, a+b[-1:])))
    return lineas


def revisar(args):
    entrada = args.datos.read_text().splitlines() if args.accion == "revisar" else combinar(args)
    filas = []
    posicion = 0
    anteriores = [0]*11
    for h in range(20, 36):
        cantidad, tabla = plan(h, args.carpeta)
        filas.extend(series(h, tabla))
        inicial = tabla[0, 0][0]
        lados = 2*(2**(h+1)-inicial)
        partes = 1 << max(0, h-28)
        total = [0]*10
        extremo = inicial
        maximo = filas[-1]["total"]
        exigir(9*lados*maximo < 2**64, (h, "capacidad"))
        for parte in range(partes):
            fila = list(map(int, entrada[posicion].split()))
            posicion += 1
            exigir(len(fila) == 13 and fila[:3] == rango(h, inicial, parte, partes), fila)
            exigir(fila[1] == extremo and fila[1] < fila[2], fila)
            extremo = fila[2]
            exigir(all(0 <= x <= 2*(fila[2]-fila[1])*maximo for x in fila[3:11]), fila)
            exigir(0 <= fila[11] <= sum(fila[3:10])+2*(fila[2]-fila[1]), fila)
            exigir(0 <= fila[12] <= 2*(fila[2]-fila[1]), fila)
            exigir(fila[10] == 0, ("ocho enlaces", fila))
            total = [x+y for x, y in zip(total, fila[3:])]
        exigir(extremo == 2**(h+1), extremo)
        print(h, cantidad, maximo, inicial, lados, *total, flush=True)
        anteriores = [a+b for a, b in zip(anteriores, [lados]+total)]
    exigir(posicion == len(entrada) == 263, posicion)
    print("Total", *anteriores)
    contenido = "".join(json.dumps(f, separators=(",", ":"))+"\n" for f in filas)
    if args.accion == "unir":
        args.datos.write_text("\n".join(entrada)+"\n", encoding="ascii")
        args.cruce.write_text(contenido, encoding="ascii")
    else:
        exigir(args.cruce.read_text() == contenido, args.cruce)
    for ruta in (args.datos, args.cruce):
        print(hashlib.sha256(ruta.read_bytes()).hexdigest(), ruta.name)


def argumentos():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="accion", required=True)
    borde = sub.add_parser("bordes")
    borde.add_argument("carpeta", type=Path)
    borde.add_argument("programas", type=Path, nargs=2)
    borde.add_argument("--desde", type=int, default=20)
    borde.add_argument("--hasta", type=int, default=35)
    for accion in ("unir", "revisar"):
        p = sub.add_parser(accion)
        if accion == "unir":
            p.add_argument("carpeta", type=Path)
            p.add_argument("rutas", type=Path, nargs=2)
        else:
            p.add_argument("--carpeta", type=Path)
        p.add_argument("datos", type=Path)
        p.add_argument("cruce", type=Path)
    args = parser.parse_args()
    if args.accion == "bordes" and not 20 <= args.desde <= args.hasta <= 35:
        parser.error("se requiere 20 ≤ desde ≤ hasta ≤ 35")
    return args


if __name__ == "__main__":
    opciones = argumentos()
    if opciones.accion == "bordes":
        bordes(opciones)
    else:
        revisar(opciones)
