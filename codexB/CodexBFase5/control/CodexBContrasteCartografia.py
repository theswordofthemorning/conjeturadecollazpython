"""R104. Segundo cálculo sin recurrir al lector por salidas a 16.
Verifica cada distancia del CSV y la versión anterior a la bajada.
"""
import csv
from functools import lru_cache
from pathlib import Path
import sys

B = Path(__file__).resolve().parents[1]
W = set(int(a.split()[0]) for a in
        (B.parents[1]/"depuracion/zorro20261213/padres_tres_20261215.txt").read_text().splitlines())
M = 589824
assert __debug__ and len(W) == 6800


@lru_cache(None)
def visita(z):
    # Retroceso literal, sin ninguna tabla de T^16.
    f = [z]
    for j in range(45):
        if any(y % M in W for y in f):
            return 45-j
        g = []
        for t in f:
            g.append(2*t)
            if t % 3 == 2:
                g.append((2*t-1)//3)
        f = g
    raise ValueError(("Falta respaldo a 44", z))


def perfil(x):
    a = []
    z = x
    p = 0
    while z != 2:
        a.append((z, p))
        z = 3*(z//2)+2 if z & 1 else z//2
        p += a[-1][0] & 1
        assert len(a) < 1500
    a.append((2, p))
    # Propagar desde TODAS las fronteras sucesivas. Si se agota la
    # trayectoria antes de una de ellas, el valor terminal 2 ya está cubierto.
    r = [45]
    while r[-1] < len(a)-1:
        r.append(r[-1]+visita(a[r[-1]][0]))
    return a, r


def control(archivo):
    with open(archivo, encoding="utf8") as f:
        tabla = list(csv.DictReader(f))
    assert list(map(lambda r: int(r["x"]), tabla)) == sorted(W)
    datos = {x: perfil(x) for x in W}
    # Invertir el orden de la prueba principal. Fijar primero el presupuesto
    # derecho. Para CADA punto, registrar el menor origen capaz de alcanzarlo.
    # Una vez hecho esto, cruzar toda la tabla con cada frontera izquierda.
    topes = max(len(r) for _, r in datos.values())
    mejores = {x: [10**6]*3 for x in W}
    antes = {x: next(i for i, (z, _) in enumerate(a) if z < x)
             for x, (a, r) in datos.items()}
    testigos = {}
    for b in range(topes):
        for x in sorted(W, reverse=True):
            a, r = datos[x]
            if b >= len(r):
                continue
            for i in range(0 if b == 0 else r[b-1]+1, min(r[b]+1, len(a))):
                z = a[i][0]
                if x < testigos.get(z, M):
                    testigos[z] = x
        for x, (a, r) in datos.items():
            for i, (z, _) in enumerate(a):
                if testigos.get(z, M) < x:
                    c = next(k for k, j in enumerate(r) if i <= j)
                    v = mejores[x]
                    v[0] = min(v[0], 1+b+c)
                    v[1] = min(v[1], i)
                    if i < antes[x]:
                        v[2] = min(v[2], 1+b+c)
                    break
    for f in tabla:
        x = int(f["x"])
        assert int(f["bajada"]) == antes[x]
        assert mejores[x] == [int(f[k] or 10**6) for k in ("distancia", "primera_capa", "distancia_antes")], x
        if x == 27:
            assert not f["distancia"]
            continue
        i, j, y, z = (int(f[k]) for k in ("i", "j", "y", "z"))
        a, r = datos[x]
        u, s = datos[y]
        assert y < x and z == a[i][0] == u[j][0] and (not i or not j or a[i-1][0] != u[j-1][0])
        assert (a[i][1], u[j][1]) == (int(f["peso_x"]), int(f["peso_y"]))
        assert 1+sum(k < i for k in r)+sum(k < j for k in s) == mejores[x][0]
        assert a[mejores[x][1]][0] == datos[int(f["testigo_capa"])][0][int(f["fecha_del_otro"])][0]
    print("Comprobado por retroceso literal y cruce por presupuestos en orden inverso")
    print("Representantes", len(tabla), "fronteras distintas retrocedidas", visita.cache_info().currsize)
    print("Mismos mínimos de enlaces, primeras capas y costes anteriores a la bajada")


if __name__ == "__main__":
    control(sys.argv[1] if len(sys.argv) == 2 else B/"evidencia/CodexBCartografia.csv")
