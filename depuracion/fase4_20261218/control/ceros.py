"""F4-57 y F4-58. Casillas binarias y parámetros terminados en ceros."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def paso(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def umbral(j):
    return 4961*j//7863+1


def trayectoria(n, fin):
    sitios = [n]
    pesos = [0]
    for _ in range(fin):
        pesos.append(pesos[-1]+sitios[-1]%2)
        sitios.append(paso(sitios[-1]))
    return sitios, pesos


def directo(sitios, pesos, fin):
    exige = False
    for j in range(16, fin):
        exige |= pesos[j] == umbral(j)
        if sitios[j]%3 == 1:
            if exige and sitios[j]%2 == 0:
                return j+1
            exige = False
        if pesos[j+1] < umbral(j+1):
            return j+1
    return fin+1


def retrogrado(sitios, pesos, fin):
    # El primer resto 1 ya decidido de cada sufijo manda el signo.
    # Si no ha aparecido, elegir 1. El último sitio todavía no da su bit.
    if pesos[fin] < umbral(fin):
        return False
    signo = 1
    for j in range(fin-1, 15, -1):
        if sitios[j]%3 == 1:
            signo = sitios[j]%2
        if 7863*(pesos[j]+signo-1) <= 4961*j:
            return False
    return True


def palabras(peso, resto, fin):
    fila = Counter({(peso, resto, False): 1})
    for j in range(16, fin):
        nueva = Counter()
        for (w, a, pide), veces in fila.items():
            exige = pide or w == umbral(j)
            nueva[w+1, 2, exige and a == 2] += veces
            if w >= umbral(j+1) and not (a == 1 and exige):
                nueva[w, 3-a, exige and a == 2] += veces
        fila = nueva
    return sum(fila.values())


def completaciones(fin):
    # Contar desde el corte hacia atrás. Dos estados de memoria,
    # con los dos restos. En el corte se permite todo signo posible.
    v = {(w, a, e): 1 for w in range(umbral(fin), fin+1)
         for a in (1, 2) for e in (0, 1)}
    for j in range(fin-1, 15, -1):
        nueva = {}
        for w in range(umbral(j), j+1):
            for e in (0, 1):
                f = int(w == umbral(j) or e)
                nueva[w, 1, e] = v.get((w+1, 2, 0), 0)+(1-f)*v.get((w, 2, 0), 0)
                nueva[w, 2, e] = v.get((w+1, 2, f), 0)+v.get((w, 1, f), 0)
        v = nueva
    return v


def casillas(padres, fin):
    grupos = Counter()
    for linea in padres.read_text().splitlines():
        r = int(linea.split()[0])
        x, w = trayectoria(r, 16)
        grupos[w[-1], x[-1]%3] += 1
    assert sum(grupos.values()) == 6800
    v = completaciones(fin)
    print("peso16,resto3,padres,conservadas,total_por_padre")
    for (w, a), cantidad in sorted(grupos.items()):
        valor = palabras(w, a, fin)
        assert valor == v[w, a, 0]
        print(w, a, cantidad, valor, 2**(fin-16), sep=",")


def leer(archivo, r, bits, fin, inverso):
    datos = {}
    for fila in archivo.read_text().splitlines():
        t, j = map(int, fila.split())
        assert 0 <= t < 2**bits and 16 <= j <= fin and t not in datos
        n = r+589824*t
        x, w = trayectoria(n, fin)
        if not inverso and j < fin:
            assert x[j] > (2**128-2)//3
        if inverso and j < fin-12:
            assert x[j] >= 2**117
        datos[t] = retrogrado(x, w, fin) if inverso else directo(x, w, fin) > fin
    return sorted(t for t in datos if datos[t])


def testigos(r, bits, fin, techo, a, b):
    lista = leer(a, r, bits, fin, False)
    assert lista == leer(b, r, bits, fin, True)
    print("t,origen,sitio_corte,peso_corte,descarte,primer_descenso,peso_descenso,menor")
    for t in lista:
        n = r+589824*t
        x, w = trayectoria(n, techo)
        h = directo(x, w, techo)
        assert fin < h <= techo
        assert retrogrado(x, w, h-1) and not retrogrado(x, w, h)
        j = next(i for i, y in enumerate(x) if y < n)
        # Todo el cilindro t+2^(j-16)*q alcanza un menor a la misma fecha.
        assert 3**w[j] < 2**j and all(3**w[i] >= 2**i for i in range(j))
        assert h <= j
        print(t, n, x[fin], w[fin], h, j, w[j], x[j], sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--fecha", required=True, type=int)
    sp = p.add_subparsers(dest="orden", required=True)
    c = sp.add_parser("casillas")
    c.add_argument("--padres", type=Path, required=True)
    t = sp.add_parser("testigos")
    t.add_argument("--padre", type=int, required=True)
    t.add_argument("--bits", type=int, required=True)
    t.add_argument("--techo", type=int, required=True)
    t.add_argument("--listas", type=Path, nargs=2, required=True)
    op = p.parse_args()
    assert 16 <= op.fecha <= 8192
    if op.orden == "casillas":
        casillas(op.padres, op.fecha)
    else:
        testigos(op.padre, op.bits, op.fecha, op.techo, *op.listas)
