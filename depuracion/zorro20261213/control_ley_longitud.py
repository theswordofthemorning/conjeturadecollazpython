"""Histogramas de cadenas y circuitos, con normalización por techo."""
import argparse
from array import array
from collections import Counter
from fractions import Fraction

from control_cierre_techo import destino, fuente
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir


def terminales(M):
    potencia = 4
    total = 0
    while potencia <= M+1:
        for r in ((7, 11) if potencia % 3 == 1 else (1, 5)):
            total += ((M+1)//potencia+12-r)//12
        potencia *= 2
    return total


def masa(tabla):
    return sum(k*v for k, v in tabla.items())


def verificar(M, a, b):
    pares, entrantes, cierres, _ = grafo((M-17)//24, -1)
    caminos, vueltas = separar(pares, entrantes)
    abiertos = Counter(map(len, caminos))
    abiertos[1] += terminales(M)-masa(abiertos)-sum(map(len, vueltas))
    exigir(not cierres and a == abiertos and b == Counter(map(len, vueltas)), M)


def emitir(M, tabla, previa, nombre):
    n = sum(tabla.values())
    m = masa(tabla)
    diferencia = sum(k*abs(Fraction(tabla[k], M)-previa.get(k, 0))
                     for k in tabla.keys() | previa.keys())
    print(M, nombre, n, m, Fraction(m, n) if n else '-',
          int(diferencia*10**9), sorted((k, v) for k, v in tabla.items() if v))
    return {k: Fraction(v, M) for k, v in tabla.items()}


def recorrer(techos, cotejo):
    salidas = array('q')
    vivas = {}
    ciclos = Counter()
    previas = {}
    print('M tipo cantidad nodos media cambio_ponderado_por_10^9 histograma')
    for M in techos:
        fin = (M+7)//24
        for n in range(len(salidas), fin):
            k = destino(n)
            k = -1 if k is None else k
            while 0 <= k < n:
                k = salidas[k]
            exigir(k != n, ('cierre', n))
            salidas.append(k)
            a, i = vivas.pop(n, (fuente(n), 1))
            b, j = vivas.get(k, (1 if k < 0 else fuente(k), 1))
            exigir(a != b, (n, k, a, b))
            if a > b:
                ciclos[i] += 1
            else:
                exigir(k > n, k)
                vivas[k] = a, i+j
        cadenas = Counter(i for _, i in vivas.values())
        cadenas[1] = terminales(M)-fin-len(vivas)
        exigir(cadenas[1] >= 0 and masa(cadenas)+masa(ciclos) == terminales(M), M)
        if M <= cotejo:
            verificar(M, cadenas, ciclos)
        for nombre, tabla in [('cadena', cadenas), ('circuito', ciclos)]:
            previas[nombre] = emitir(M, tabla, previas.get(nombre, {}), nombre)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--cotejo', type=int, required=True)
    a = p.parse_args()
    exigir(min(a.techos) >= 1 and a.cotejo >= 0, vars(a))
    recorrer(sorted(set(a.techos)), a.cotejo)


if __name__ == '__main__':
    main()
