"""Dos filas que se reúnen a un mismo reloj. Los parámetros se leen de Lean.

El control normal agrupa los caminos por valor y peso exactos.
--directa conserva y recorre individualmente los caminos de todos
los orígenes antes de comprobar el mismo resultado.
"""
import argparse
from collections import Counter
from pathlib import Path
import re

M = 589824
B = Path(__file__).resolve().parents[1]
FUENTE = B.parents[1] / "depuracion/zorro20261213/padres_tres_20261215.txt"
PADRES = tuple(int(fila.split()[0]) for fila in FUENTE.read_text().splitlines())
assert len(set(PADRES)) == len(PADRES) == 6800 and all(0 < r < M for r in PADRES)


def parametro(nombre, letra):
    datos = (B / "cruces" / ("CodexB"+nombre+".lean")).read_text()
    numero, = re.findall(r"(?m)^def "+letra+r"₀ : ℕ := (\d+)$", datos)
    return int(numero)


def paso(x, w):
    if x & 1:
        return (3*x+1) >> 1, w+1
    return x >> 1, w


def comprueba(nombre, k, w, indices, directa):
    t = parametro(nombre, "t")
    z = parametro(nombre, "z")
    d = 16+k
    assert 0 < t < 1 << k and z % 3 == 2
    assert 2*z < 9*t and 2*3**(w+2) <= 9*(1 << k)
    base = M*t
    estados = Counter((base+r, 0) for r in indices)
    for _ in range(d-1):
        nuevos = Counter()
        for (x, p), cantidad in estados.items():
            nuevos[paso(x, p)] += cantidad
        estados = nuevos
    par = estados[2*z, w]
    impar = estados[(2*z-1)//3, w-1]
    assert 0 < par and 0 < impar and par+impar == len(indices)
    assert all(paso(x, p) == (z, w) for x, p in estados)
    if directa:
        for r in indices:
            x, p = base+r, 0
            for _ in range(d):
                if x & 1:
                    p += 1
                    x = 3*x+1
                x >>= 1
            assert (x, p) == (z, w), (r, x, p)
    print(nombre, "orígenes", len(indices), "bits", k, "tritos", 0)
    print("t₀", t)
    print("z₀", z)
    print("Pasos de T", d, "impares", w, "pasos de C hasta la V", d+w-1)
    print("Entradas a la V por la rama par", par, "y la impar", impar)
    brazos = {0: [], 1: []}
    for r in PADRES:
        x, p = base+r, 0
        for _ in range(d-1):
            x, p = paso(x, p)
        brazos[x % 2].append(r)
    print("De los padres por cada rama", len(brazos[0]), len(brazos[1]))
    print("Primer padre de cada rama", brazos[0][0], brazos[1][0])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directa", action="store_true")
    args = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    comprueba("FilaDePadres", 370, 202, (0, *PADRES, M), args.directa)
    comprueba("FilaSinHuecos", 444, 230, range(M+1), args.directa)


if __name__ == "__main__":
    main()
