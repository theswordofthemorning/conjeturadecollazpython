"""Árboles de la cima 4616, su copia y los predecesores que se pierden.
Recuento exacto sobre enteros de Python. Las pruebas para todo el parámetro
se encuentran en CodexBCuenta27, CodexBPoda27 y CodexBVuelta27.
"""

import argparse
from collections import Counter
import csv
import sys


P = 4616
D = 2**14 * 3**50
NOMBRES = [27, 31, 91, 103, 175, 111, 283, 319, 159, 607]


def atajo(x):
    return ((3*x + 1) if x % 2 else x) // 2


def cima(x):
    while x % 2:
        x = atajo(x)
    return x


def arbol(p):
    # Se indexa por la palabra en el orden de avance de T.
    nodos = {"": p}
    cola = [""]
    for palabra in cola:
        x = nodos[palabra]
        if 2*x < p:
            nodos["0"+palabra] = 2*x
            cola.append("0"+palabra)
        if x % 3 == 2:
            nodos["1"+palabra] = (2*x - 1)//3
            cola.append("1"+palabra)
    assert len(set(nodos.values())) == len(nodos) == len(cola)
    return nodos


def division(word):
    j, w = len(word), word.count("1")
    return 2**j, 3**w


def paso(word):
    a, b = division(word)
    assert D % b == 0
    return a * (D // b)


def corte(word):
    """Primer corte en sentido inverso. Se conserva el nodo raíz."""
    for k in range(1, len(word) + 1):
        a, b = division(word[-k:])
        if a > b:
            return word[-k:]
    return ""


def testigo(p, x):
    sitios = set()
    while x < p:
        if x in sitios:
            return False
        sitios.add(x)
        x = atajo(x)
    return x == p


def arboles():
    viejo = arbol(P)
    copia = arbol(P + D)
    assert set(viejo.values()) == {x for x in range(1, P+1) if testigo(P, x)}
    assert len(viejo) == 1171 and len(copia) == 1130
    assert max(map(len, viejo)) == 77
    assert max(w.count("1") for w in viejo) == 49
    assert {w for w in viejo if not corte(w)} == set(copia)
    for w, y in copia.items():
        assert y == viejo[w] + paso(w)
        assert (not w and y == P + D) or (y < P + D and atajo(y) == copia[w[1:]])
    directos = Counter((len(w), w.count("1")) for w in viejo if w and corte(w) == w)
    assert directos == {(46, 29): 8, (65, 41): 14, (73, 46): 2}
    assert sorted(copia, key=copia.get) == sorted(copia, key=lambda w: (paso(w), viejo[w]))
    return viejo, copia


def cortes(salida):
    viejo, copia = arboles()
    salida.writerow(["entrada", "pasos", "impares", "corte_en", "pasos_corte",
                     "impares_corte", "efecto", "palabra_T"])
    for w in sorted(viejo.keys() - copia.keys(), key=lambda w: (len(corte(w)), viejo[corte(w)], len(w), viejo[w])):
        u = corte(w)
        assert u and u[1:] in copia
        assert viejo[u] + paso(u) > P + D
        salida.writerow([viejo[w], len(w), w.count("1"), viejo[u], len(u), u.count("1"),
                         "directo" if w == u else "detrás", w])


def vuelta(salida):
    viejo, copia = arboles()
    palabras = {x: w for w, x in viejo.items()}

    def recta(x):
        w = palabras[x]
        assert w in copia
        j, k = 14 + len(w), 50 - w.count("1")
        assert 2**j * 3**k == paso(w)
        return x, j, k

    assert recta(27) == (27, 59, 17)
    assert recta(P) == (P, 14, 50)
    salida.writerow(["i", "nombre", "bits", "tritos", "cima", "bits_cima", "tritos_cima",
                     "nombre_siguiente"])
    for i, x in enumerate(NOMBRES):
        p = cima(x)
        assert cima(copia[palabras[x]]) == copia[palabras[p]]
        salida.writerow([i, *recta(x), *recta(p), NOMBRES[(i+1) % 10]])


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--vuelta", action="store_true")
    (vuelta if args.parse_args().vuelta else cortes)(csv.writer(sys.stdout, lineterminator="\n"))
