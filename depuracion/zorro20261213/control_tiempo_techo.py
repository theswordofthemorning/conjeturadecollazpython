"""Todas las etiquetas y primeras visitas en componentes con fuente cerrada."""
import argparse
from array import array
from collections import defaultdict

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def numero(M, a, i):
    if i == 0:
        return 2*M+1+a
    return ((M+1) >> (i-1)) + ((a+1) >> (i-1)) - 1


def revisar(M):
    padre = array("I", [0, 1])
    fuentes = []
    for a in range(2, M+1):
        padre.append(a)
        _, n = anadir(padre, a)
        if n is not None and 24*n+17 > M:
            fuentes.append((a, n))
    destinos = {representante(padre, a): 27*n+20 for a, n in fuentes}
    exigir(len(fuentes) == len(destinos) and 1 not in destinos, M)
    posiciones = bytearray(3*M+2)
    puntos = defaultdict(set)
    recorridos = []
    for a in range(1, M+1):
        m = representante(padre, a)
        if m in destinos:
            recorridos.append((m, a))
        x = a
        r = ((a+1) & -(a+1)).bit_length()-1
        for i in range(r+2):
            c = numero(M, a, i)
            exigir(0 <= c < len(posiciones) and not posiciones[c], (M, a, i, c))
            posiciones[c] = 1
            if m in destinos:
                puntos[m].add(x)
            x = paso(x)
    exigir(sum(posiciones) == 3*M+1-(M+1).bit_count(), M)
    maximos = defaultdict(int)
    tiempos = {}
    for m, a in recorridos:
        j, x = 0, a
        anteriores = set()
        while x != destinos[m]:
            exigir(x in puntos[m] and x not in anteriores, (M, m, x, a))
            anteriores.add(x)
            j += 1
            x = paso(x)
        if a == m:
            tiempos[m] = j
        maximos[m] = max(maximos[m], j)
    exigir(len(tiempos) == len(maximos) == len(fuentes), M)
    exigir(sum(tiempos.values()) <= sum(maximos.values()) <= sum(posiciones), M)
    print("M", M, "componentes cerradas", len(fuentes), "órbitas", len(recorridos),
          "etiquetas", sum(posiciones), "tope", len(posiciones))
    print("suma desde mínimos", sum(tiempos.values()), "suma de máximos",
          sum(maximos.values()), "máxima fecha", max(maximos.values(), default=0))


def escalas(k):
    N = 192*(2**126)**k
    M = 216*(3**26*2**100)**k
    D = 256*(3**51)**k
    H = 4*(2**100)**k//(3**25)**k+1
    J = H+100*k
    exigir(3*M+2 < D*H and J**25 <= N**12, k)
    if k >= 2048:
        exigir((N*2**126)**16 < D**25, k)
    print("k", k, "bits D, H y J", D.bit_length(), H.bit_length(), J.bit_length(),
          "margen temporal en bits", (N**12//J**25).bit_length()-1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--escalas", nargs="+", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or min(args.escalas) < 100:
        parser.error("Se requieren techos ≥ 1 y escalas ≥ 100")
    for M in args.techos:
        revisar(M)
    for k in args.escalas:
        escalas(k)


if __name__ == "__main__":
    main()
