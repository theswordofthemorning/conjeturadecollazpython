"""Control de sincronía y primeras visitas entre los lados todavía pendientes."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def exigir(condicion, dato):
    if not condicion:
        raise ValueError(dato)


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def trayecto(x, h):
    valores, pesos = [x], [0]
    for _ in range(h):
        pesos.append(pesos[-1]+x % 2)
        x = paso(x)
        valores.append(x)
    return valores, pesos


def tablas():
    # Comparar las potencias por búsqueda directa entre las dos vecinas.
    for r in range(1, 403):
        a = 3**r
        b = 1
        while b < a:
            b *= 2
        exigir(3000*a < 2999*b and 3000*(b//2) < 2999*a, r)
    filas = []
    for r in range(8192):
        if r % 64 not in (21, 63) and r % 512 != 303 and r != 39768215 % 8192:
            continue
        x, p = trayecto(9*r+2, 13)
        y, q = trayecto(81*r+20, 13)
        if x[-1] != y[-1]:
            continue
        exigir(p[-1] == q[-1]+2, r)
        # Construcción de un visitante anterior con l lineal en t.
        for j in range(4):
            for m, b in ((9, 2), (81, 20)):
                for z in range(2**j):
                    v, w = trayecto(m*z+b, j)
                    a, c = divmod(x[-1]-v[-1], m*3**w[-1])
                    s, d = divmod(9*3**p[-1], m*3**w[-1])
                    l = z+2**j*a
                    u = 2**j*s
                    if not c and not d and 0 <= l < r and 0 <= u <= 8192:
                        filas.append((r, m, b, j, l, u))
        exigir(filas and filas[-1][0] == r, r)
    print("Visitantes para k=r+8192t. Columnas r, m, b, j, base de l y paso de l")
    for fila in filas:
        print(*fila)


def primera(k, x):
    for i in range(401):
        if x % 81 == 20 and x < 81*k+20:
            return i, (x-20)//81, 1
        if x % 9 == 2 and x < 9*k+2:
            return i, (x-2)//9, 0
        x = paso(x)
    raise ValueError(k)


def falta(u, v, cruce):
    return (u and v) or ((u or v) and not cruce)


def registro(serie, h, H, n, a, b, c):
    return dict(serie=serie, fecha="2026-12-16", indice=h, plazo=H, total=n,
                formula=a, copa=b, ambas=c)


def evaluar(h, H, ruta):
    n = 2**h
    anterior = n-1
    pendientes = dobles = directas = cruces = quedan = 0
    tipos = Counter()
    cuenta = Counter()
    rutas = {}
    maximo = 0
    for linea in ruta.read_text(encoding="ascii").splitlines():
        k, _, _, directa, _, _, u, v, cruce = map(int, linea.split())
        exigir(anterior < k < 2*n, k)
        anterior = k
        if not falta(u == 4, v == 4, cruce):
            continue
        pendientes += 1
        if u == v == 4:
            dobles += 1
            tipos[k % 64] += 1
            cruces += cruce
            x, p = trayecto(9*k+2, H)
            y, q = trayecto(81*k+20, H)
            citas = [(i, j) for i, a in enumerate(x) for j, b in enumerate(y) if a == b]
            exigir(bool(citas) == bool(directa), k)
            for i, j in citas:
                exigir(i == j and i >= 14 and p[i] == q[j]+2, (k, i, j))
            if citas:
                directas += 1
                i = citas[0][0]
                exigir(cruce and len(citas) == H+1-i, k)
                print("Cita", h, H, k, i, p[i], q[i], x[i])
                for t in (1, 2, 31, 2**127):
                    r = k+t*2**i
                    a, _ = trayecto(9*r+2, i)
                    b, _ = trayecto(81*r+20, i)
                    exigir(a[i] == b[i] == x[i]+t*9*3**p[i], (k, i, t))
        destinos = [primera(k, 9*k+2) if u == 4 else None,
                    primera(k, 81*k+20) if v == 4 else None]
        sigue = [bool(z and z[0] >= H+6) for z in destinos]
        if not falta(*sigue, cruce):
            continue
        quedan += 1
        for lado, activo in enumerate(sigue):
            if not activo:
                continue
            i, m, y = destinos[lado]
            largo, suma = rutas.get((m, y), (0, 0))
            rutas[k, lado] = largo+1, suma+i
            cuenta[largo+1] += 1
            maximo = max(maximo, suma+i)
    print("h H pendientes dobles directas cruces quedan lados distribución máximo")
    print(h, H, pendientes, dobles, directas, cruces, quedan, len(rutas),
          sorted(cuenta.items()), maximo)
    print("Dobles por resto módulo 64", sorted(tipos.items()))
    print(sha256(ruta.read_bytes()).hexdigest(), ruta.name)
    return [registro("sincronia_doble", h, H, dobles, directas, cruces, directas),
            registro("sincronia_pendientes", h, H, n, pendientes, quedan, quedan),
            registro("sincronia_cadenas", h, H, len(rutas), len(rutas)-cuenta[1],
                     len(rutas)-cuenta[1]-cuenta[2], len(rutas)-cuenta[1]-cuenta[2])]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archivos", type=Path, nargs=3, help="Filas de (20,24), (21,24) y (21,25)")
    parser.add_argument("--cruce", required=True, type=Path)
    args = parser.parse_args()
    tablas()
    filas = []
    for (h, H), ruta in zip(((20, 24), (21, 24), (21, 25)), args.archivos):
        filas.extend(evaluar(h, H, ruta))
    args.cruce.write_text("".join(json.dumps(f, separators=(",", ":"))+"\n" for f in filas))
