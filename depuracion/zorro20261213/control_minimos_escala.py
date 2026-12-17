"""Primeras marcas, mínimos bajo un techo mayor y fecha de la caída."""
import argparse
from array import array

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from red_finita import indice_exterior


def observar(M, x, h):
    z = None
    t = None
    caida = None
    y = x
    for i in range(h+1):
        if z is None and i >= 2 and y % 27 == 20 and 8*y > 9*M+7:
            z, t = y, i
        if y < x and caida is None:
            caida = i
        y = paso(y)
    return z, t, caida


def censo(X, M, padre):
    h = X.bit_length()-1
    L = 3*h//8
    raices = set()
    cortas = set()
    minimos = {}
    total = 0
    for x in range(1, X+1):
        m = representante(padre, x)
        z, j, t = observar(M, x, h)
        if z is not None:
            raices.add(z)
            if j <= L:
                cortas.add(z)
        if x > 1 and m == x:
            total += 1
            if t is not None:
                exigir(z is not None and j < t, (M, x, z, j, t))
            if z is not None:
                exigir(z not in minimos, (M, z, x))
                minimos[z] = x
                y = x
                for i in range(j-2):
                    exigir(indice_exterior(M, y) is None, (M, x, i))
                    y = paso(y)
                exigir(indice_exterior(M, y) == (z-20)//27, (M, z, y))
    exigir(set(minimos) <= raices and len(raices) <= total, (X, M))
    print("X", X, "M", M, "mínimos", total, "primeras marcas hasta h", len(raices),
          "hasta L", len(cortas), "M·mínimos/X² en millonésimas", 10**6*M*total//X**2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    args = parser.parse_args()
    if min(args.factores) < 2 or min(args.techos) < max(args.factores):
        parser.error("Se exige 2 ≤ factor ≤ techo para cada par")
    padre = array("I", [0, 1])
    for M in sorted(set(args.techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            anadir(padre, a)
        for K in args.factores:
            censo(M//K, M, padre)


if __name__ == "__main__":
    main()
