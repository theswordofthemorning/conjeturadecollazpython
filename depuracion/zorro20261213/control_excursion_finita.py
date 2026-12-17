"""Escalas enteras del teorema y ejemplos pequeños con el grafo completo."""
import argparse
from array import array
from collections import Counter
from math import comb

from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante


def escalas(k):
    l, w, r = 100*k, 25*k, 26*k+3
    N = 24*2**(r+l)
    M = 8*3**r*2**l
    B = 19*3**(r+w)
    exigir((N, M, B) == (192*2**(126*k), 216*(3**26*2**100)**k, 513*3**(51*k)), k)
    exigir(4**l >= (l+1)*2*B*3**(l-w), k)
    elegir = comb(l, w)
    exigir(elegir >= 2*B, k)
    exigir(M**25 > N**28 and B**25 > N**16, k)
    if k >= 2048:
        exigir(M**25 > (N*2**126)**28 and B**25 > (N*2**126)**16, k)
    print("k", k, "bits de N, M, B y C(l,w)", N.bit_length(), M.bit_length(),
          B.bit_length(), elegir.bit_length(), "margen binomial en bits", (elegir//(2*B)).bit_length()-1)


def caida(m):
    x = pico = m
    for i in range(1, 10001):
        x = paso(x)
        if x < m:
            return i, x, pico
        pico = max(pico, x)
    raise ArithmeticError(("no hubo caída en el control", m))


def muestra(padre, r, l, M):
    N = 24*2**(r+l)
    pesos = Counter()
    palabras = set()
    minimos = set()
    bajas = []
    for u in range(2**l):
        v = 12*(2**l+u)+1
        s = 2**r*v-1
        F = 3**r*v
        n = F//36
        exigir(F == 36*n+27 and s < N <= M < 24*n+17, (s, u, r))
        m = representante(padre, s)
        exigir(1 < m <= s and m not in minimos, (m, s))
        minimos.add(m)
        z = 27*n+20
        exigir(4*z == 3*F-1, (s, z))
        x = m
        for j in range(10001):
            if x == z:
                break
            x = paso(x)
        exigir(x == z, (s, m, z))
        codigo = w = 0
        for _ in range(l):
            codigo = 2*codigo+x % 2
            w += x % 2
            x = paso(x)
        pesos[w] += 1
        palabras.add(codigo)
        exigir(x < 19*3**(r+w), (x, r, w))
        i, y, pico = caida(m)
        exigir(M < pico, (m, i, pico, M))
        if w == l//4 and x < m:
            bajas.append((m, s, z, j, x, i, y, pico))
    exigir(len(palabras) == 2**l and all(pesos[w] == comb(l, w) for w in range(l+1)), l)
    print("r", r, "L", l, "N", N, "M", M, "mínimos con caída", len(minimos),
          "peso L/4", pesos[l//4], "final bajo el mínimo en ese peso", len(bajas))
    if bajas:
        print("m,s,z,fecha z,final,primera caída,valor,pico", min(bajas))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--escalas", nargs="+", type=int, required=True)
    parser.add_argument("--muestras", nargs="+", type=str, required=True, metavar="R,L")
    args = parser.parse_args()
    casos = [tuple(map(int, x.split(","))) for x in args.muestras]
    if min(args.escalas) < 100 or any(r < 3 or not r % 2 or l < 4 or l % 4 for r, l in casos):
        parser.error("Se requieren escalas ≥ 100, R impar ≥ 3 y L positivo múltiplo de 4")
    for k in args.escalas:
        escalas(k)
    padre = array("I", [0, 1])
    for M, r, l in sorted((8*3**r*2**l, r, l) for r, l in casos):
        for a in range(len(padre), M+1):
            padre.append(a)
            anadir(padre, a)
        muestra(padre, r, l, M)


if __name__ == "__main__":
    main()
