"""Comparar las uniones de todas las bajadas con los emparejamientos entre fuentes."""
import argparse
from array import array
from collections import Counter

from control_cierre_techo import destino, fuente
from control_regreso_total import exigir
from control_techo_terminal import anadir, representante


def parejas(hasta):
    # Índice -1 para el 1. Las demás claves representan s_n.
    padre = {}
    minimos = {}

    def buscar(a):
        if a not in padre:
            padre[a] = a
            minimos[a] = 1 if a == -1 else fuente(a)
        while a != padre[a]:
            padre[a] = padre[padre[a]]
            a = padre[a]
        return a

    for n in range(hasta+1):
        k = destino(n)
        i, j = buscar(n), buscar(-1 if k is None else k)
        a, b = minimos[i], minimos[j]
        if i != j:
            padre[i] = j
            minimos[j] = min(a, b)
        yield n, a, b


def grafo(hasta, cotejo):
    padre = array("I", [0, 1])
    pares = {}
    entrantes = {}
    cierres = []
    origenes = set()
    for n, a, b in parejas(hasta):
        s = fuente(n)
        if n <= cotejo:
            for x in range(len(padre), 24*n+17):
                padre.append(x)
                anadir(padre, x)
            exigir(a == representante(padre, s), (n, a))
            exigir(b == representante(padre, 18*n+13), (n, b))
        if a == b:
            cierres.append(s)
            continue
        m = max(a, b)
        exigir(s not in pares and m not in entrantes, (n, s, m))
        pares[s] = m
        entrantes[m] = s
        if a > b:
            origenes.add(s)
    return pares, entrantes, cierres, origenes


def separar(pares, entrantes):
    abiertos = []
    circuitos = []
    vistos = set()
    for x in pares.keys()-entrantes.keys():
        camino = [x]
        while x in pares:
            exigir(x not in vistos, x)
            vistos.add(x)
            x = pares[x]
            camino.append(x)
        abiertos.append(camino)
    for x in pares.keys()-vistos:
        if x in vistos:
            continue
        camino = []
        while x not in vistos:
            vistos.add(x)
            camino.append(x)
            x = pares[x]
        exigir(x == camino[0], x)
        circuitos.append(camino)
    exigir(len(vistos) == len(pares), len(vistos))
    return abiertos, circuitos


def revisar(hasta, cotejo):
    pares, entrantes, cierres, origenes = grafo(hasta, cotejo)
    abiertos, circuitos = separar(pares, entrantes)
    alturas = {fuente(n): n for n in range(hasta+1)}
    maximos = {max(c, key=alturas.get) for c in circuitos}
    exigir(maximos == origenes, (len(maximos), len(origenes)))
    conteo = Counter(map(len, circuitos))
    longitud = max(conteo, default=0)
    print("índices", hasta+1, "red completa hasta n", cotejo, "cierres", len(cierres))
    print("pares", len(pares), "circuitos", len(circuitos), "puntos fijos", conteo[1],
          "longitud máxima", longitud)
    print("cadenas abiertas con aristas", len(abiertos), "longitud máxima",
          max((len(t)-1 for t in abiertos), default=0))
    primeros = sorted((c for c in circuitos if len(c) > 1), key=min)[:3]
    for c in primeros:
        i = c.index(min(c))
        print("circuito desde el menor", *c[i:], *c[:i])
    return pares, entrantes, abiertos, circuitos


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--cotejo", type=int, required=True)
    args = parser.parse_args()
    if not 0 <= args.cotejo <= args.hasta:
        parser.error("Se requiere 0 ≤ cotejo ≤ hasta")
    revisar(args.hasta, args.cotejo)


if __name__ == "__main__":
    main()
