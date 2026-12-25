"""Lote de los primeros supervivientes con signo a 373 bits.

Integra el mapa, el control de fechas, los certificados negativos y el
nivel de F4-302. Los cálculos largos de las exclusiones se leen del
registro, se reproducen por separado y no se disparan al importar.
"""

import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
MAPA = runpy.run_path(str(AQUI/"mapa.py"))
DESTINO = runpy.run_path(str(AQUI/"destino.py"))
PRECISION = 1245
TOPE = 929


def comprobar(test, mensaje):
    if not test:
        raise ValueError(mensaje)


def archivo(ruta):
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        yield from map(json.loads, f)


def pendientes(evidencia):
    with (evidencia/"recibo16/pendientes.csv").open(encoding="utf-8", newline="") as f:
        return {int(v["padre"]) for v in csv.DictReader(f)}


def red_global(casos):
    rutas = {x: MAPA["caminata"](x, TOPE) for r, x, es, m, f, fr in casos}
    paso = {}
    datos = {}
    for x, v in rutas.items():
        largo, peso = len(v)-1, sum(t%2 for t in v[:-1])
        # R2095. Para cualquier sufijo z la potencia de 3 tiene al menos
        # 688 tritos. La relación local se obtiene quitando el primer paso.
        comprobar(TOPE <= largo+688 and peso+688 <= PRECISION and max(v) < 3**688,
                   ("hipótesis del mapa", x))
        paso[x] = 2**largo*3**(PRECISION-peso)
        datos[x] = largo, peso
    red, vecinos = MAPA["bosque"](rutas, paso, TOPE)
    for x in rutas:
        g = red.get(x)
        ruta = MAPA["camino"](x, g, vecinos, paso)
        citas = list(MAPA["relojes"](ruta, rutas, g))
        yield x, dict(h=g, ruta=ruta, citas=citas, al_uno=datos[x][0], peso=datos[x][1])


def afines(x, fr):
    for d, k, y, w, p in fr:
        D = max(16, d)
        b = max(0, p-w-2)
        A = 2**D*3**(2+b)
        B = 2**(D-d+k)*3**(2+b+w-p)
        comprobar(0 < B <= A and 0 < y < x and A%589824 == 0, ("regla", x, d, k))
        yield dict(D=D, b=b, d=d, k=k, y=y, w=w, p=p, paso_x=A, paso_y=B)


def rechazos(ruta):
    restos = defaultdict(list)
    for r, n, J, b, t, ensayos, res in archivo(ruta):
        margen = Fraction(int(res["margen_n"]), int(res["margen_d"]))
        comprobar(margen > Fraction(1, 8) and not res["centros"], ("piso", r))
        restos[r].append(dict(origen=int(n), J=J, b=b, indice=t, ensayos=ensayos, **res))
    return restos


def medir(fila, mapa, fijos, cortes, niveles, espera, saldo):
    r, x, es, m, f, fr = fila
    t = (x-r)//589824
    directo, d, k, y = DESTINO["primero"](es)
    reglas = list(afines(x, fr))
    primero = es[0]
    comprobar(0 <= t and x == r+589824*t and directo <= 688, ("origen", x))
    comprobar(primero[1] <= 721 and max(a[1] for a in es) <= 688, ("relojes", x))
    yield 1, "minimo373", "seleccionado", dict(x=x, t=t, primera_bajada=es[-1][0])
    yield 2, "esquinas", "exacto", dict(pares=es, d=d, k=k, y=y, cuadrado=directo)
    yield 7, "recibo373", "pendiente" if r in saldo else "sobre", dict(
        tritos_F4=f, mH=espera[r]["nivel14"], m_estrella=niveles[r]["nivel14"],
        coincide_H=t == espera[r]["nivel14"], coincide_estrella=t == niveles[r]["nivel14"])
    yield 9, "reglas", "una" if len(reglas) == 1 else "dos", dict(lista=reglas)
    g = mapa["h"]
    yield 12, "red373", "minimo" if g is None else "cadena", mapa
    dif = None if g is None else directo-g
    estado = "sin_menor" if dif is None else "empata" if not dif else (
        "adelanta" if dif > 0 else "retrasa")
    yield 13, "balance373", estado, dict(red=g, directo=directo, ventaja=dif)
    b = DESTINO["nivel"](m) if m else None
    if m is not None:
        comprobar(b == min(a["b"] for a in reglas if a["D"] <= 389), ("precio", x))
        if b > 14:
            comprobar(f < 0 and espera[r]["nivel14"] == niveles[r]["nivel14"] == t,
                       ("casilla", r))
    yield 14, "precio389", "sin_regla" if b is None else "previo" if b <= 14 else "refinado", dict(
        b=b, testigo=m)
    yield 15, "oliveira", "cota_externa", dict(primera_d=primero[0], socio=primero[2],
        primer_k=primero[1], reloj_comprobado=721, maximo_externo=722)
    fijo = fijos.pop(r, [])
    bloque = cortes.pop(r, [])
    comprobar(len(fijo) == int(b != 0) and
               len(bloque) == sum(a["D"] > 16 for a in reglas), ("controles", r))
    for clave, lista in (("corte389", fijo), ("cortes", bloque)):
        if lista:
            yield 8, clave, "reserva", dict(testigos=lista)


def decimales(v):
    if isinstance(v, int) and abs(v) >= 2**63:
        return str(v)
    if isinstance(v, (list, tuple)):
        return [decimales(x) for x in v]
    if isinstance(v, dict):
        return {k: decimales(x) for k, x in v.items()}
    return v


def generar(candidatos, fijo, frontera, evidencia, salida):
    base = list(archivo(candidatos))
    comprobar(len({r for r, *_ in base}) == len(base) == 6800, "catálogo")
    mapas = dict(red_global(base))
    fijos, cortes = rechazos(fijo), rechazos(frontera)
    niveles = DESTINO["filas"](evidencia/"siguientes/primeros.csv")
    espera = DESTINO["filas"](evidencia/"dobles/primeroH.csv")
    saldo = pendientes(evidencia)
    cuenta = Counter()
    with salida.open("xb") as dest:
        with gzip.GzipFile(filename="", fileobj=dest, mode="wb", compresslevel=6, mtime=0) as z:
            for fila in base:
                r, x = fila[:2]
                datos = list(medir(fila, mapas.pop(x), fijos, cortes, niveles, espera, saldo))
                for m, p, v, d in datos:
                    cuenta[m, p, v] += 1
                linea = [f"S{r}", r, "superviviente", datos]
                z.write((json.dumps(decimales(linea), separators=(",", ":"))+"\n").encode())
    comprobar(not (mapas or fijos or cortes), "filas sobrantes")
    for clave in sorted(cuenta):
        print(*clave, cuenta[clave])
    print("Resultados", sum(cuenta.values()))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("candidatos", "fijo", "frontera", "evidencia", "salida"):
        p.add_argument("--"+k, type=Path, required=True)
    args = p.parse_args()
    generar(**vars(args))
