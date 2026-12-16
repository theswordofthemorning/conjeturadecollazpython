"""Contraste literal, testigos, distribución de distancias y ventanas altas."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

from contraste_huellas import ampliar, prefijo
from control_quince_doble import exigir, valores
from control_terminales import guardar, leer, cubierto, hojas


def valor(v):
    return valores(v//2)[v % 2]


def literal(h, H, filas, rutas):
    # Se conservan las salidas I y U y se comprueba cada tope por búsqueda.
    L = 2 << h
    puntos = []
    inversa = defaultdict(list)
    vecinos = []
    for v in range(2*L):
        p = ampliar(prefijo(valor(v), H))
        puntos.append(p)
        for a in p:
            inversa[a].append(v)
        vecinos.append(min(inversa[a][0]//2 for a in p))

    def buscar(v, tope):
        cola = [(v, 0)]
        vistos = {v}
        for w, d in cola:
            if vecinos[w] < v//2:
                return d+1, 0
            for a in puntos[w]:
                for i in inversa[a]:
                    if i//2 > tope:
                        break
                    if i not in vistos:
                        vistos.add(i)
                        cola.append((i, d+1))
        return 0, len(vistos)

    def primero(v, maximo):
        bajo, alto = v//2-1, L
        while alto-bajo > 1:
            mitad = (alto+bajo)//2
            d, _ = buscar(v, mitad)
            if 0 < d <= maximo:
                alto = mitad
            else:
                bajo = mitad
        return alto

    propios = []
    for k in range(L//2, L):
        v = 2*k
        if cubierto(vecinos[v] < k, vecinos[v+1] < k, puntos[v] & puntos[v+1]):
            continue
        propios.append((k, *(primero(v+b, m) for m in (2*L, 2) for b in range(2))))
    exigir(propios == filas, (h, H, "topes literales"))
    for v, d, *resto in rutas:
        exigir(buscar(v, L-1) == (d, 0 if d else resto[0]), v)


@lru_cache(2048)
def terminales(v, H):
    return set().union(*(hojas(a) for a in prefijo(valor(v), H)))


def distancias(h, H, filas, rutas, ventanas, f, g):
    L = 2 << h
    pendientes = {2*k+b: (r, u) for k, x, y, p, q in filas
                  for b, (r, u) in enumerate(((x, p), (y, q))) if r > k}
    esperados = sorted(pendientes)
    exigir(esperados == [r[0] for r in rutas] == [v[0] for v in ventanas], (h, H))
    largos, tamanos = Counter(), Counter()
    n0 = n1 = n2 = maximo = 0
    for n, ((v, d, *resto), (_, j, t0, t1, t2, sitio)) in enumerate(zip(rutas, ventanas)):
        if n % 256 == 0:
            hojas.cache_clear()
        r, u = pendientes[v]
        k = v//2
        exigir(k < r <= u <= L and (r == L) == (d == 0) and (u < L) == (d == 2), v)
        exigir((t0 > 0) >= (t1 > 0) >= (t2 > 0) >= (d == 0), v)
        exigir((t2 > 0) == (sitio > 0), v)
        n0 += t0 > 0
        n1 += t1 > 0
        n2 += t2 > 0
        maximo = max(maximo, j)
        largos[d] += 1
        if not d:
            exigir(len(resto) == 1 and resto[0] > 0, v)
            tamanos[resto[0]] += 1
            continue
        exigir(len(resto) == d and 0 <= resto[-1]//2 < k, v)
        exigir(all(k <= w//2 < L for w in resto[:-1]), v)
        camino = [v]+resto
        exigir(len(set(camino)) == len(camino), v)
        marcas = [min(terminales(a, H) & terminales(b, H)) for a, b in zip(camino, resto)]
        if d >= 4:
            print(h, H, d, *camino, *marcas, file=g)
    if h == 12:
        literal(h, H, filas, rutas)
    guardar(f, "longitudes_red", h, H, len(rutas), largos[2], len(rutas)-largos[0], largos[2])
    guardar(f, "aislados_red", h, H, len(rutas), tamanos[1], largos[0], tamanos[1])
    guardar(f, "novedades_red", h, H, len(rutas), n0, n1, n1)
    guardar(f, "ventanas_red", h, H, len(rutas), n2, largos[0], largos[0])
    print(h, H, "distancias", sorted(largos.items()), "tamaños", sorted(tamanos.items()), flush=True)
    print(h, H, "ventanas", len(rutas), n0, n1, n2, largos[0], "máximo", maximo, flush=True)


def procesar(carpeta, f, g):
    for h, H in ((12, 12), (16, 16), (20, 24), (21, 25)):
        L = 2 << h
        anterior = leer(carpeta/f"p{h}")
        series = []
        for delta in (0, 5):
            j = H+delta
            sufijo = f"{h}_{delta}"
            filas = leer(carpeta/("p"+sufijo))
            exigir([r[:3] for r in filas] == leer(carpeta/("q"+sufijo)), sufijo)
            indices = [k for k, x, y, c, _, _ in anterior if not cubierto(x <= j, y <= j, c <= j)]
            exigir(indices == [p[0] for p in filas] == sorted(set(indices)), sufijo)
            a = {k for k, x, y, u, v in filas if max(u, v) < L}
            b = {k for k, x, y, u, v in filas if max(x, y) < L}
            exigir(a <= b, (h, j))
            guardar(f, "intermedios_red", h, j, len(filas), len(a), len(b), len(a))
            print(h, j, "parejas", len(filas), len(a), len(b-a), len(filas)-len(b), flush=True)
            series.append((set(indices), set(indices)-b))
            distancias(h, j, filas, leer(carpeta/("c"+sufijo)), leer(carpeta/("v"+sufijo)), f, g)
        (p, r), (q, s) = series
        exigir(s <= (q & r) and q <= p, h)
        guardar(f, "ampliaciones_red", h, H, len(p), len(p-r), len(p-q), len(p-r-q))
        print(h, "sólo red, sólo plazo, ambos por separado, combinación, quedan",
              len(q-r), len(r-q), len(p-r-q), len((q & r)-s), len(s), flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("carpeta", type=Path)
    p.add_argument("cruce", type=Path)
    p.add_argument("largos", type=Path)
    a = p.parse_args()
    with a.cruce.open("w", encoding="ascii", newline="\n") as f, a.largos.open("w", encoding="ascii", newline="\n") as g:
        procesar(a.carpeta, f, g)


if __name__ == "__main__":
    main()
