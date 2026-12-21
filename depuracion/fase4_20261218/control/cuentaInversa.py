"""Reconstruye cada ruta por las palabras inversas y cuenta hacia delante."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from re import MULTILINE, findall


def leer(ruta):
    filas = [tuple(map(int, c.split(","))) for c in findall(
        r"^  ⟨([, \d-]+)⟩", ruta.read_text(encoding="utf-8"), flags=MULTILINE)]
    assert len(filas) == 92 and filas[2] == (1, 3, -2, 3, 2)
    return filas


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def rutas(k):
    modulo = 3**k
    for z in range(modulo):
        peso, largo, salida = 0, 0, z
        capa = {z: 0}
        for j in range(1, modulo.bit_length()):
            sigue = {}
            for v, p in capa.items():
                sigue[2*v] = p
                if v % 3 == 2 and p < k:
                    sigue[(2*v-1)//3] = p+1
            capa = sigue
            for x, p in capa.items():
                if (3**p << largo) > (3**peso << j):
                    peso, largo, salida = p, j, x
        y = salida
        impares = 0
        for _ in range(largo):
            impares += y % 2
            y = paso(y)
        assert y == z and impares == peso <= k
        yield peso, largo, salida


def directo(k, filas, datos, resto):
    nivel = {(16, resto, False, 2, 1, 0): 1}
    modulo = 3**k
    umbral = [4961*j//7863+1 for j in range(390)]
    for j in range(16, 390):
        sigue = defaultdict(int)
        cotas = [p+umbral[j-l] for p, l, _ in datos]
        for (peso, r, pendiente, nodo, m, z), n in nivel.items():
            if m == modulo and peso < cotas[z]:
                continue
            if j == 389:
                sigue[0] += n
                continue
            if m > 1:
                assert r == z % 3
            espera = pendiente or peso <= umbral[j]
            pide = r == 2 and espera
            par, impar = filas[nodo][3:] if j < 68 else (0, 0)
            if impar != 1:
                u = min(3*m, modulo) if j >= 68 else 1
                a = (3*z+1)*((u+1)//2) % u
                sigue[peso+1, 2, pide, impar, u, a] += n
            if par != 1 and peso >= umbral[j+1] and not (r == 1 and espera):
                a = (z+m*(z%2))//2
                sigue[peso, 3-r, pide, par, m, a] += n
        nivel = sigue
    return nivel[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    opciones = parser.parse_args()
    k = opciones.k
    texto = (opciones.lean/"RutasInversas.lean").read_text(encoding="utf-8")
    datos = list(rutas(k))
    assert f"def K : ℕ := {k}\n" in texto
    assert [(l, x) for p, l, x in datos] == [
        (int(l), int(x)) for l, x in findall(r"\((\d+),(\d+)\)", texto)]
    filas = leer(opciones.lean/"TablaVecino.lean")
    print("K,resto,conservadas,total")
    for r in (2, 1):
        print(k, r, directo(k, filas, datos, r), 2**373, sep=",", flush=True)


if __name__ == "__main__":
    main()
