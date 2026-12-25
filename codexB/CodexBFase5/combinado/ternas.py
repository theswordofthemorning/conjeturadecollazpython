"""Dos familias con tres reglas necesarias. El corte de cada padre se
verifica con el árbol de R2133. Los hallazgos originales se reproducen
con busca_ternas.py y se comprueba la elevación afín exacta.
"""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
BUSCAR = runpy.run_path(str(AQUI/"busca_ternas.py"))["buscar"]
EJEMPLOS = (
    # h, p, c, Z, x, d, U
    (41, 26, 1846426772967, 2134297173476, 1247745374875, 23, 11),
    (42, 27, 4328384636391, 7504813538018, 2964864607611, 5, 23),
)


def exigir(ok, detalle):
    if not ok:
        raise ValueError(detalle)


def trayectoria(n, k):
    v, w = [n], 0
    for _ in range(k):
        w += n%2
        n = n//2 if n%2 == 0 else (3*n+1)//2
        v.append(n)
    return v, w


def arbol(x, Z, k):
    """La desigualdad de altura permite eliminar todas las ramas restantes."""
    pila = [(Z, k)]
    tamano = 0
    while pila:
        z, i = pila.pop()
        tamano += 1
        if z < x:
            return True, tamano
        if not i or ((z+1) << i) > 3**i*x:
            continue
        pila.append((2*z, i-1))
        if z%3 == 2:
            pila.append(((2*z-1)//3, i-1))
    return False, tamano


def verificar_busqueda():
    encontradas = set(BUSCAR(2, 78, 135000, 6, 42, 1))
    exigir(all(e[:4] in encontradas for e in EJEMPLOS), "faltan ternas")
    control = (38, 24, 144315000295, 148279718423)
    exigir(control in encontradas, "falta control")
    for h, p, c, Z in encontradas:
        for b in (0, 2, 4):
            v, w = trayectoria(c+b, h)
            exigir((v[-1], w) == (Z, p), ("terna", h, c, b))
    # El control comparte destino pero un antecesor lo abarata demasiado.
    v, w = trayectoria(52070792751, 8)
    exigir((v[-1], w) == (control[3], 6) and (3**6 << 39) >= (3**25 << 8), "precio del control")
    print("Ternas obtenidas", len(encontradas), "control descartado en 38")


def comprobar(e, a, pendientes):
    h, p, c, Z, base, d, U = e
    D = max(16, d)
    salto = 2**(D-d)
    x = base+((a*3**U) << d)
    r = x%589824
    y, fechas = [], []
    for i in range(3):
        t = a+salto*i
        z = next(c+b+(t << h) for b in (0, 2, 4) if (c+b+(t << h))%3 == 2)
        Y = (2*z-1)//3
        X = base+((t*3**U) << d)
        u, m = trayectoria(X, d)
        v, n = trayectoria(Y, h+1)
        exigir(0 < Y < X and u[-1] == v[-1] == Z+3**p*t, ("cita", r))
        exigir((m, n) == (p-U, p+1), ("pesos", r))
        y.append(Y)
        fechas.append(next(j for j in range(d+1) if u[j] == v[j+h+1-d]))
    exigir((1 << (h+1-d)) < 3**(U+1), ("pendiente", r))
    K = (3**U).bit_length()-1
    exigir(h+1-d == K+2, ("retraso", r))
    destino = trayectoria(x, D)[0][-1]
    hay, nodos = arbol(x, destino, D+K)
    exigir(not hay, ("rival", r, x))
    b = dict(a=a, x=x, D=D, U=U, d=d, k=h+1, exp_y=h+1+D-d, y=y, fechas=fechas)
    f = dict(destino=destino, tope=D+K, nodos=nodos, retraso=K+2, pendiente=r in pendientes)
    return ["P"+str(r), r, "padre", [
        [14, "tres_filas", "exacto", b],
        [13, "ausencia", "sin_visita", f],
    ]]


def generar(padres, pendientes, salida):
    verificar_busqueda()
    lista = {int(s.split()[0]) for s in padres.read_text().splitlines()}
    with pendientes.open(encoding="utf-8", newline="") as csvfile:
        pen = {int(f["padre"]) for f in csv.DictReader(csvfile)}
    exigir(len(lista) == 6800 and len(pen) == 446, "catálogos")
    vistas, resumen, maximo, nodos = set(), Counter(), 0, 0
    with salida.open("xb") as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0, compresslevel=6) as g:
            for e in EJEMPLOS:
                h, p, c, Z, base, d, U = e
                v, w = trayectoria(base, d)
                exigir((v[-1], w) == (Z, p-U), ("origen", d))
                for a in range(1 << max(0, 16-d)):
                    r = (base+((a*3**U) << d))%589824
                    if r not in lista:
                        continue
                    exigir(r not in vistas, ("repetido", r))
                    vistas.add(r)
                    fila = comprobar(e, a, pen)
                    g.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())
                    resumen[d, r in pen] += 1
                    cuenta = fila[3][1][3]["nodos"]
                    maximo, nodos = max(maximo, cuenta), nodos+cuenta
    exigir(len(vistas) == 265, "alcance")
    print("Por fecha y pertenencia a los 446", resumen, "nodos", nodos, "máximo", maximo)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("padres", "pendientes", "salida"):
        p.add_argument("--"+k, type=Path, required=True)
    generar(**vars(p.parse_args()))
