"""Compara el primer encuentro libre y las filas con los ejemplos archivados.
Dos comprobaciones de los mínimos. Los plazos limitan el cálculo del control.
La inducción al caer bajo el origen certifica que no queda un visitante tardío.
"""

import argparse
import csv
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
LEGADO = BASE.parents[1] / "depuracion"
ARCHIVO = LEGADO / "fase4_20261218/evidencia/104.csv"
CITAS = LEGADO / "fase4_20261218/evidencia/primerGlobal/citas.csv"
PADRES = LEGADO / "zorro20261213/padres_tres_20261215.txt"


def paso(x):
    return (x*3+1)//2 if x % 2 else x//2


def clave(t):
    assert t % 3 != 0
    return t if t % 3 == 1 else 2*t


def sitio(n):
    assert n % 3 == 1
    return n if n % 2 else n//2


def seleccionado(t):
    return t % 3 == 2 or t % 6 == 1


def caminos(limite, plazo):
    """Cierra en el primer camino incorporado. Detecta ciclos inesperados."""
    o = {1: 1, 2: 1}
    for z in range(3, limite+1):
        y = z
        for _ in range(plazo):
            if y in o:
                break
            o[y] = z
            y = paso(y)
        else:
            raise ValueError(("aumentar el plazo", z))
        assert o[y] < z
    return o


def por_descensos(limite, plazo, destinos):
    """Sin memoria de órbitas. Se corta justo al bajar del inicio.

    Si un primer visitante de un destino lo encontrara después de bajar,
    el valor de bajada llegaría a ese mismo destino desde un origen menor.
    Se devuelven sólo los destinos pertinentes.
    """
    hallados = {1: 1, 2: 1}
    for z in range(3, limite+1):
        y = z
        for _ in range(plazo):
            if y < z:
                break
            if y in destinos:
                hallados.setdefault(y, z)
            if y & 1:
                y += (y+1) >> 1
            else:
                y >>= 1
        else:
            raise ValueError(("falta bajar del inicio", z))
    return hallados


def primera(x, o, plazo):
    y = x
    pasos = []
    for _ in range(plazo):
        if o[y] < x:
            return pasos, y
        assert o[y] == x
        pasos.append(y)
        y = paso(y)
    raise ValueError(("primera visita sin determinar", x))


def fila(n, o):
    assert n % 3 == 1
    a = n if n % 2 else o[(n-1)//3]
    b = o[2*n]
    assert min(a, b) == o[sitio(n)]
    assert a % 2 and b % 2 and a % 3 != 2 and b % 3 != 2
    assert 3*max(a, b)+1 <= 4*n
    return a, b


def contraste(plazo):
    with ARCHIVO.open(encoding="utf8") as entrada:
        ejemplos = [(int(r["origen_previo"]), int(r["primera_fecha"]),
                     int(r["destino_previo"])) for r in csv.DictReader(entrada)
                    if int(r["primera_fecha"])]
    casos = ejemplos+[(x, 0, 0) for x in (13, 19, 25, 31, 39, 159, 327)]
    # Solo hace falta incorporar hasta el mayor inicio designado o su relevo.
    limite = max((4*x-1)//3 for x, _, _ in casos if x % 3 == 1)
    assert limite >= max(x for x, _, _ in casos)
    o = caminos(limite, plazo)
    tramos = {x: primera(x, o, plazo) for x, _, _ in casos}
    filas = {clave(t) for _, t in tramos.values()}
    filas.update(x for x in tramos if x % 3 == 1)
    filas.update(y for _, _, y in ejemplos)
    destinos = {1, 2}
    for n in filas:
        destinos.update((n if n % 2 else (n-1)//3, 2*n, sitio(n)))
    for x, (tramo, t) in tramos.items():
        destinos.update(tramo)
        destinos.update((x, t))
    g = por_descensos(limite, plazo, destinos)
    assert all(o[y] == g[y] for y in destinos)
    # Verificación de los tramos registrados por pasos clásicos.
    for x, (tramo, t) in tramos.items():
        y = x
        for z in tramo:
            assert y == z and g[y] == x
            if y % 2:
                y = 3*y+1
            y //= 2
        assert y == t and g[t] < x
    assert fila(1, g) == (1, 1)
    assert fila(76, g) == (25, 39) and fila(19, g) == (19, 25)
    print("Cotejo de los mínimos", len(destinos), "destinos hasta el origen", limite,
          file=sys.stderr)
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["x", "fecha_inversa", "destino_inverso", "H", "sitio_H", "minimo_sitio_H",
                "V_asignada", "n", "sitio_fila", "izq", "der", "filas_como_menor",
                "mayor_en_fila_x", "relevo_del_anterior"])
    previo = None
    relevos = []
    for x, fecha, y in casos:
        tramo, t = tramos[x]
        h = len(tramo)
        n = clave(t)
        v = (2 if t % 3 == 2 else 4)*t if h else ""
        a, b = fila(n, g)
        assert a != b and max(a, b) == x
        assert sitio(n) in (t, paso(t))
        num = sum(map(seleccionado, tramo))
        assert h//2 <= num <= h and len(set(tramo)) == h
        hijo = max(fila(x, g)) if x % 3 == 1 else ""
        relevo = False
        if fecha and previo:
            u, j, z = previo
            relevo = u == n and t == u and z == y and h+j == fecha
            if relevo:
                assert max(fila(u, g)) == x and g[u] == u
                relevos.append((u, x, h))
        if fecha:
            previo = x, fecha, y
        w.writerow([x, fecha or "", y or "", h, t, g[t], v, n, sitio(n), a, b, num,
                    hijo, int(relevo)])
    assert len(relevos) == 7 and (80299, 89119, 16) in relevos
    print("Relevos", relevos, file=sys.stderr)


def heredadas():
    """F4-319. Aquí se verifican la llegada y la geometría, no la exclusión."""
    padres = {int(linea.split()[0]) for linea in PADRES.read_text().splitlines() if linea}
    assert len(padres) == 6800
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["x", "r", "t", "H_archivado", "destino", "socio_archivado",
                "reloj_socio", "V_asignada", "n", "sitio_fila", "filas_como_menor"])
    with CITAS.open(encoding="utf8") as f:
        for fila0 in csv.DictReader(f):
            x, j, y, d, z, a, b = map(int, fila0.values())
            if x not in {217740015, 1200991791, 1827397567, 2788008987}:
                continue
            t, r = divmod(x, 589824)
            assert 0 < y < x and r in padres
            u, q, num = x, 0, 0
            for _ in range(j):
                q += u % 2
                num += int(seleccionado(u))
                u = paso(u)
            assert u == z and q == a
            u, q = y, 0
            for _ in range(d):
                q += u % 2
                u = paso(u)
            assert u == z and q == b
            n = clave(z)
            w.writerow([x, r, t, j, z, y, d, z*(2 if z % 3 == 2 else 4), n, sitio(n), num])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazo", type=int, default=1000)
    p.add_argument("--heredadas", action="store_true")
    a = p.parse_args()
    if not __debug__:
        raise ValueError("Se necesitan las verificaciones activas")
    if a.heredadas:
        heredadas()
    else:
        contraste(a.plazo)


if __name__ == "__main__":
    principal()
