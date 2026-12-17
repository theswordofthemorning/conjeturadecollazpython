"""Cotejar por inversión entera y por numeradores la separación por capas."""
import argparse
from collections import defaultdict

from control_regreso_total import exigir, paso


def verificar(h):
    grupos = defaultdict(list)
    potencias = [3**r for r in range(h+1)]
    inversas = [pow(2**h, -1, t) for t in potencias]
    for mascara in range(2**(h-1), 2**h):
        # El bit más bajo es la primera elección inversa.
        r = mascara.bit_count()
        m = potencias[r]
        q = 0
        s = 1
        for j in range(h):
            q *= 2
            if mascara >> j & 1:
                q += s
                s *= 3
        y = q*inversas[r] % m
        z = y+m
        x = z
        for j in range(h):
            otro = 2*x
            if mascara >> j & 1:
                exigir(x % 3 == 2, (h, mascara, j))
                otro = (2*x-1)//3
            exigir(paso(otro) == x, (h, mascara, j))
            x = otro
        exigir(s == m and m*x+q == 2**h*z and q % 2 == 1, (h, mascara, y))
        grupos[r, y].append(q)
    ajustadas = dobles = 0
    for (r, y), numeradores in grupos.items():
        m = potencias[r]
        numeradores.sort()
        for a, b in zip(numeradores, numeradores[1:]):
            exigir(b-a >= 2*m and (b-a) % (2*m) == 0, (h, r, y))
            dobles += b-a == 2*m
        n = len(numeradores)
        margen = sum(numeradores)+n*2**h-m*n*n
        exigir(margen >= 0, (h, r, y))
        ajustadas += margen == 0
    print(h, 2**(h-1), len(grupos), max(map(len, grupos.values())), dobles, ajustadas)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--hasta', type=int, required=True)
    a = p.parse_args()
    exigir(a.hasta >= 1, a.hasta)
    print('h palabras grupos máximo separaciones_mínimas sumas_ajustadas')
    for h in range(1, a.hasta+1):
        verificar(h)


if __name__ == '__main__':
    main()
