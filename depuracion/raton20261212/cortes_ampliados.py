"""Control de las ramas con desfase d≤1. Véase MARGEN_VARIABLE.md."""

import argparse
from collections import defaultdict

from cotejar_tres_unos import paso


Z = 1594319
LIMITE = 786430


def blancos(techo):
    """Se admite todo b entre 2 y 2^v si v>0, aun sin palabra que lo realice."""
    tabla = defaultdict(list)
    v = 0
    while 3**v * Z - 2**(v+1) - 1 <= 3 * techo:
        base = 3**v * Z
        for b in range(1 if v == 0 else 2, 2**v+1):
            k = 0
            while 2**k * base - b <= techo:
                tabla[2**k * base-b].append((k, v, b, -1))
                k += 1
            for bit in (0, 1):
                num = base - 2*b - bit
                if num % 3**bit == 0 and num <= techo * 3**bit:
                    tabla[num // 3**bit].append((-1, v, b, bit))
        v += 1
    return tabla


def pertenece(y):
    """Control inverso por intervalos, sin generar el conjunto de blancos."""
    v = 0
    while 3**v * Z - 2**(v+1) - 1 <= 3*y:
        base = 3**v * Z
        minimo, maximo = (1 if v == 0 else 2), 2**v
        k = 0
        while 2**k * base - maximo <= y:
            b = 2**k * base - y
            if minimo <= b <= maximo:
                yield k, v, b, -1
            k += 1
        for bit in (0, 1):
            par = base - 3**bit*y - bit
            if par % 2 == 0 and minimo <= par//2 <= maximo:
                yield -1, v, par//2, bit
        v += 1


def descenso(tope, tabla):
    duraciones = [0]*(LIMITE+1)
    tocados = {}
    alto = 1
    for a in range(2, LIMITE+1):
        n = a
        visitas = []
        s = 0
        for t in range(tope+1):
            if n < a:
                break
            alto = max(alto, n)
            if n in tabla:
                visitas.extend((n, t, s, *p) for p in tabla[n])
            s += n % 2
            n = paso(n)
        else:
            raise ValueError(f"No hubo descenso dentro del plazo desde {a}")
        if n in tocados:
            visitas.extend((y, i+t, j+s, *p) for y, i, j, *p in tocados[n])
        duraciones[a] = t + duraciones[n]
        if visitas:
            tocados[a] = visitas
    return tocados, max(duraciones), alto


def inverso(tope):
    """Orden descendente de orígenes y visitas recuperadas de sufijos resueltos."""
    memoria = {1: ()}
    for a in range(LIMITE, 1, -1):
        n = a
        pila = []
        while n not in memoria:
            if len(pila) >= tope:
                raise ValueError(f"Ruta sin resolver desde {a}")
            pila.append(n)
            n = (n + (2*n+1)*(n & 1)) >> 1
        for x in reversed(pila):
            ahora = tuple((x, 0, 0, *p) for p in pertenece(x)) if x >= 500000 else ()
            memoria[x] = ahora + tuple((y, t+1, s+x%2, *p) for y, t, s, *p in memoria[n])
            n = x
    assert max(memoria) < 2**36
    return {a: list(visitas) for a, visitas in memoria.items() if a <= LIMITE and visitas}


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tope", required=True, type=int)
    opciones = argumentos.parse_args()
    if not __debug__:
        raise ValueError("Se requieren las aserciones de Python")
    assert LIMITE*9**6 < 8**6*Z < (LIMITE+1)*9**6
    tabla = blancos(2**36)
    assert min(tabla) >= 500000
    tocados, duracion, alto = descenso(opciones.tope, tabla)
    assert alto < 2**36
    assert tocados == inverso(opciones.tope)
    assert tocados == {786427: [(1594318, 18, 12, 0, 0, 1, -1)]}
    print("Orígenes de 1 a", LIMITE, "blancos distintos hasta 2^36:", len(tabla))
    print(f"Máximo en las rutas={alto}, tiempo máximo a 1={duracion}")
    print("a0 -> (blanco, pasos, impares, k, v, b, bit final si k=-1)")
    print(tocados)


if __name__ == "__main__":
    ejecutar()
