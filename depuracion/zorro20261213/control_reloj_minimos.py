"""Visitas a la misma marca, orden de ganancias y plazo de la primera caída."""
import argparse
from array import array

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from red_finita import indice_exterior


def observar(x, M, plazo):
    y = x
    w = 0
    marca = fecha = peso = None
    for j in range(plazo+1):
        if marca is None and j >= 2 and y % 27 == 20 and 8*y > 9*M+7:
            marca, fecha, peso = y, j, w
        if y < x:
            return marca, fecha, peso, j
        w += y % 2
        y = paso(y)
    return marca, fecha, peso, None


def orden(L, limite):
    vistos = {}
    coincidencias = 0
    for x in range(6**L, 6**L+limite):
        y = x
        w = 0
        for i in range(L+1):
            if y not in vistos:
                vistos[y] = x, i, w
            else:
                a, j, v = vistos[y]
                exigir(a <= x and 3**w*2**j <= 3**v*2**i, (a, x, y, i, j))
                coincidencias += 1
            w += y % 2
            y = paso(y)
    print("L", L, "orígenes", limite, "comparaciones de ganancias", coincidencias)


def medir(M, K, padre, plazo):
    X = M//K
    grupos = {x for x in range(2, X+1) if representante(padre, x) == x}
    marcas = set()
    resueltas = antes = suma_ida = suma_vuelta = 0
    for m in grupos:
        z, j, w, t = observar(m, M, plazo)
        if t is None:
            continue
        exigir(z is not None and j < t and z not in marcas, (m, z, j, t))
        marcas.add(z)
        y = m
        for _ in range(j-2):
            exigir(indice_exterior(M, y) is None and y >= m, (m, y))
            y = paso(y)
        exigir(indice_exterior(M, y) == (z-20)//27, (m, z))
        exigir(3**w*m <= 2**j*z < 3**w*(m+2**j), m)
        y = z
        for _ in range(t-j):
            exigir(y >= m, (m, y))
            y = paso(y)
        exigir(y < m, (m, y))
        resueltas += 1
        antes += t < X.bit_length()
        suma_ida += j
        suma_vuelta += t-j
    print("M", M, "K", K, "mínimos", len(grupos), "con caída hasta el plazo", resueltas,
          "hasta h", antes, "suma de fechas de marca", suma_ida,
          "suma de plazos posteriores", suma_vuelta)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    parser.add_argument("--plazo", type=int, required=True)
    parser.add_argument("--largos", nargs="+", type=int, required=True)
    parser.add_argument("--origenes", type=int, required=True)
    args = parser.parse_args()
    if min(args.factores) < 2 or min(args.techos) < max(args.factores):
        parser.error("Se exige 2 ≤ factor ≤ techo")
    if min(args.largos+[args.origenes, args.plazo]) < 1:
        parser.error("Se requieren parámetros positivos")
    for l in args.largos:
        orden(l, args.origenes)
    padre = array("I", [0, 1])
    for M in sorted(set(args.techos)):
        for x in range(len(padre), M+1):
            padre.append(x)
            anadir(padre, x)
        for K in args.factores:
            medir(M, K, padre, args.plazo)


if __name__ == "__main__":
    main()
