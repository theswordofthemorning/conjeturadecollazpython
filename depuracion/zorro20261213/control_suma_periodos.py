"""Contar ciclos internos y contrastar las componentes con el término principal."""
import argparse
from array import array

from control_longitud_prefijos import umbrales, directo
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir
from red_finita import cola_binomial


def terminales(M):
    total = 0
    for r in range(2, (M+1).bit_length()):
        v = (M+1) >> r
        for a in ((1, 5) if r % 2 else (7, 11)):
            total += (v+12-a)//12
    return total


def ciclos(M):
    terminados = bytearray(M+1)
    encontrados = []
    for x in range(1, M+1):
        camino = {}
        y = x
        while y <= M and not terminados[y] and y not in camino:
            camino[y] = len(camino)
            y = paso(y)
        if y in camino:
            encontrados.append(tuple(z for z in camino if camino[z] >= camino[y]))
        for z in camino:
            terminados[z] = 1
    return encontrados


def cotas(h):
    maximos = umbrales(h)
    q = maximos[h-1]
    arbol = sum(directo(h, t, q, maximos) for t in range(h))
    S = h*h+min(cola_binomial(h, q), arbol)
    L = max(1, h//4)
    return S, 4**L+S//L


def controlar(techos, anchos):
    padre = array("I", [0, 1])
    componentes, U = 1, 0
    for M in sorted(set(techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            uniones, n = anadir(padre, a)
            componentes += 1-uniones
            U += n is not None
        exigir(U == terminales(M), (M, U))
        exceso = componentes-1-U+(M+7)//24
        exigir(exceso >= 0, (M, componentes))
        internos = ciclos(M)
        puntos = [x for ciclo in internos for x in ciclo]
        exigir(set(map(paso, puntos)) == set(puntos), (M, puntos))
        impares = sum(x % 2 for x in puntos)
        exigir(2**len(puntos) <= 3**impares*(M+1), (M, puntos))
        exigir(all(max(ciclo) < 4**len(ciclo) for ciclo in internos), M)
        ajenos = sum(1 not in c for c in internos)
        S, limite = cotas((9*(M+1)-1).bit_length()-1)
        exigir(ajenos <= exceso <= limite and len(puntos) <= S, M)
        print("M", M, "U", U, "componentes", componentes, "24C-M", 24*componentes-M,
              "exceso", exceso, "puntos periódicos internos", len(puntos))
    for h in anchos:
        S, limite = cotas(h)
        print("h", h, "bits de S", S.bit_length(), "bits de la cota de ciclos",
              limite.bit_length(), "millonésimas de N", 10**6*limite//2**h)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or min(args.anchos) < 1:
        parser.error("Los parámetros deben ser positivos")
    controlar(args.techos, args.anchos)


if __name__ == "__main__":
    main()
