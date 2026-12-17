"""Buscar todos los orígenes de una primera marca en la red finita."""
import argparse
from collections import Counter, defaultdict
from math import comb

from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def niveles(M, n, h):
    """Cada nivel enumera los rastros limpios de longitud exacta i."""
    c = 24*n+17
    exigir(0 <= M < c and h >= 0, (M, n, h))
    capa = [36*n+26, 108*n+80]
    for i in range(h+1):
        if not capa:
            break
        yield i, capa
        if i == h:
            return
        anterior = []
        for y in capa:
            if 2*y <= 5*c and indice_exterior(M, 2*y) is None:
                anterior.append(2*y)
            if y % 3 == 2:
                # La otra preimagen es impar y menor que y.
                anterior.append((2*y-1)//3)
        capa = anterior


def minimo(M, n, h):
    """Devuelve 0 si queda un rastro y M+1 si la clase está vacía."""
    a = M+1
    for i, capa in niveles(M, n, h):
        if i == h:
            return 0
        a = min(a, min(capa))
    return a


def directo(L, h):
    fondo = [set() for _ in range(h+1)]
    rastros = defaultdict(set)
    for u in range(1, 5*L+1):
        y = u
        pico = u
        anterior = -1
        for i in range(h+1):
            z = paso(paso(y))
            if z % 27 == 20:
                n = z//27
                c = 24*n+17
                if c <= L and u <= 5*c:
                    fondo[i].add(n)
                    if anterior < n and pico <= 5*c:
                        rastros[n, i].add(u)
                anterior = max(anterior, n)
            y = paso(y)
            pico = max(pico, y)
    for n in range((L-17)//24+1):
        inverso = dict(niveles(24*n+16, n, h))
        for i in range(h+1):
            capa = inverso.get(i, [])
            exigir(len(capa) == len(set(capa)) and set(capa) == rastros[n, i], (n, i))
            exigir(not capa or n in fondo[i], (n, i))
    print('L fecha fondos rastros cota')
    for i in range(h+1):
        total = sum(comb(i, r) for r in range(i+1) if 2**i < 10*3**r)
        cota = 2**i+(5*L//2**i)*total
        exigir(len(fondo[i]) <= cota, (L, i, cota))
        print(L, i, len(fondo[i]), sum(j == i and bool(v) for (_, j), v in rastros.items()), cota)


def plazos(hasta, cortes):
    maximo = max(cortes)
    histograma = Counter()
    for n in range(hasta+1):
        ultimo = max(i for i, _ in niveles(24*n+16, n, maximo))
        histograma[ultimo] += 1
    print('índices corte con_rastro sin_rastro')
    for h in cortes:
        quedan = sum(v for j, v in histograma.items() if j >= h)
        print(hasta+1, h, quedan, hasta+1-quedan)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--limite', type=int, required=True)
    p.add_argument('--directo', type=int, required=True)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--cortes', type=int, nargs='+', required=True)
    a = p.parse_args()
    exigir(min(a.limite, a.directo, a.hasta, *a.cortes) >= 0, vars(a))
    directo(a.limite, a.directo)
    plazos(a.hasta, a.cortes)


if __name__ == '__main__':
    main()
