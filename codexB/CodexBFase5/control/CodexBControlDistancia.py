"""Dos comprobaciones. BFS directo en plazos cortos y control de
cadenas mínimas para los casos que interesan a la fase 5.
"""
from collections import deque
from functools import lru_cache
from pathlib import Path
import runpy

D = runpy.run_path(str(Path(__file__).with_name("CodexBDistancia.py")))
W, M, T, busca, imprime = (D[k] for k in ("W", "M", "T", "busca", "imprime"))
assert __debug__


@lru_cache(maxsize=500)
def vecinos(x, d):
    """Todas las preimágenes de la órbita corta completa, sin usar G."""
    alcanzados = set()
    z = x
    for _ in range(d+1):
        alcanzados.add(z)
        z = T(z)
    frente = alcanzados.copy()
    for _ in range(d):
        siguiente = set()
        for z in frente:
            siguiente.add(2*z)
            if z % 3 == 2:
                siguiente.add((2*z-1)//3)
        frente = siguiente-alcanzados
        alcanzados |= frente
    return {y for y in alcanzados if y % M in W}


def bola(x, d, radio):
    distancias = {x: 0}
    cola = deque([x])
    while cola:
        y = cola.popleft()
        n = distancias[y]
        if n == radio:
            continue
        for z in vecinos(y, d):
            if z not in distancias:
                distancias[z] = n+1
                cola.append(z)
    return distancias


def control():
    semillas = (27, 91, 27327, 83103, 116731, 31483, 31483+2*M,
                65535, 262143, 327679, 458751, 524287)
    positivos = negativos = maximo = 0
    for d in (0, 1, 8, 14, 16, 17, 18):
        for x in semillas:
            vistos = bola(x, d, 3)
            for y, k in vistos.items():
                r = busca(x, y, d, 3)
                assert r.estado == "mínima" and len(r.pasos) == k, (d, x, y, k)
                maximo = max(k, maximo)
                positivos += 1
            for y in semillas:
                if y in vistos:
                    continue
                r = busca(x, y, d, 3)
                assert r.estado != "mínima"
                negativos += 1
    assert maximo == 3
    print("Comparación con búsqueda en anchura hasta radio 3")
    print("Con cadena", positivos, "sin cadena en el radio", negativos)
    print("Casos exactos de la red")
    for x, y, d, esperado in (
            (83103, 27327, 17, 2),
            (1889806600921947, 5536542779631, 44, None),
            (1889806600921947, 5536542779631, 45, 1),
            (293903667026367, 19417308703, 45, 2),
            (327679, 27, 45, 6)):
        r = imprime(x, y, d)
        if esperado is None:
            assert r.estado == "separados"
        else:
            assert r.estado == "mínima" and len(r.pasos) == esperado
            assert busca(y, x, d, esperado-1).estado == "sin cadena dentro de la cota"
            s = busca(y, x, d, esperado)
            assert s.estado == "mínima" and len(s.pasos) == esperado
    print("Las cinco cabeceras de peso 16 con índice cero")
    for x in semillas[-5:]:
        r = busca(x, 27, 45)
        assert r.estado == "mínima"
        print(f"{x:6d}   distancia al 27 = {len(r.pasos)}")


if __name__ == "__main__":
    control()
