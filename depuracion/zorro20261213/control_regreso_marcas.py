"""Marcas con regreso a un nivel bajo, por fechas y por componentes."""
import argparse
from array import array

from control_espera_marcas import visita
from control_minimos_escala import observar
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def medir(X, M, padre, divisores):
    h = X.bit_length()-1
    niveles = sorted({X//d for d in divisores})
    fechas = {}
    minimos = {}
    juntas = {Y: {} for Y in niveles}
    for x in range(1, X+1):
        z, j, _ = observar(M, x, h)
        if z is None:
            continue
        fechas[z] = min(j, fechas.get(z, j))
        m = representante(padre, x)
        exigir(m > 1 and minimos.setdefault(z, m) == m, (x, z, m))
        y = x
        for n in range(1, h+1):
            y = paso(y)
            if n <= j:
                continue
            for Y in niveles:
                if y <= Y:
                    juntas[Y][z] = min(n, juntas[Y].get(z, n))
    exigir(len(minimos) == len(set(minimos.values())), M)
    separadas = {Y: {} for Y in niveles}
    for z, j in fechas.items():
        n, camino = visita(M, minimos[z])
        exigir(27*n+20 == z, (M, n, z))
        y, v, r = z, minimos[z], 0
        for _ in range(len(camino)+2):
            v = paso(v)
        valores = []
        for k in range(h-j+1):
            exigir(y == v, (z, k))
            valores.append(y)
            for Y in niveles:
                if 3**r*(z+2**k) <= 2**k*Y:
                    exigir(y <= Y, (z, Y, k))
                if y > Y:
                    continue
                exigir(3**r*M <= 2**k*Y, (z, k, r))
                for w in range(k+1):
                    exigir(valores[k-w] <= 2**w*Y, (z, Y, w))
                separadas[Y].setdefault(z, j+k)
                if minimos[z] > Y:
                    exigir(v < minimos[z], (M, z, Y))
            r += y % 2
            y, v = paso(y), paso(v)
    exigir(juntas == separadas, (X, M))
    for Y in niveles:
        datos = juntas[Y]
        utiles = sum(minimos[z] > Y for z in datos)
        print("X", X, "M", M, "Y", Y, "visibles", len(fechas), "regresos hasta",
              h, len(datos), "hasta h-1", sum(n < h for n in datos.values()),
              "con mínimo mayor que Y", utiles)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    parser.add_argument("--factores", type=int, nargs="+", required=True)
    parser.add_argument("--divisores", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if (min(args.factores) < 2 or min(args.divisores) < 1
            or min(args.techos) < max(args.factores)*max(args.divisores)):
        parser.error("Se requiere 1≤Y≤X y M≥2X")
    padre = array("I", [0, 1])
    for M in sorted(set(args.techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            anadir(padre, a)
        for K in args.factores:
            medir(M//K, M, padre, args.divisores)


if __name__ == "__main__":
    main()
