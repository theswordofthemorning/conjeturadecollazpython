"""Cortar al entrar en la primera clase ternaria ganadora, aunque gane otra palabra."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

from control_regreso_total import exigir


@lru_cache(maxsize=None)
def inverso(l, a):
    return pow(l, -1, a)


def cilindros(H, K):
    u, v = K.numerator, K.denominator
    pendientes = [(1, 0, 1, 0)]
    ganancias = {}
    while pendientes:
        a, q, l, j = pendientes.pop()
        if a*v > l*u:
            y = q*inverso(l, a) % a
            ganancias[a, y] = min(l, ganancias.get((a, y), l))
        elif j < H:
            pendientes.append((a, 2*q, 2*l, j+1))
            pendientes.append((3*a, 2*q+a, 2*l, j+1))
    primeras = {}
    for (a, y), l in sorted(ganancias.items()):
        b = a//3
        while b > 1 and (b, y % b) not in primeras:
            b //= 3
        if b == 1:
            exigir(K < Fraction(a, l) <= 3*K/2, (a, y, l))
            primeras[a, y] = l
    return primeras


def revisar(H, K):
    cortes = cilindros(H, K)
    masa = valor = fuera = anticipadas = 0
    capas = defaultdict(lambda: [0, 0])
    pendientes = [(1, 0, 1, 0)]
    while pendientes:
        a, q, l, j = pendientes.pop()
        clave = (a, q*inverso(l, a) % a) if q % 2 else None
        if clave not in cortes and j < H:
            exigir(a*K.denominator <= l*K.numerator, (a, q, l))
            pendientes.append((a, 2*q, 2*l, j+1))
            pendientes.append((3*a, 2*q+a, 2*l, j+1))
            continue
        factor = a*8**(H-j)
        masa += factor*l
        valor += factor*(3*a-2*(q+l))
        if clave in cortes:
            exigir(l >= cortes[clave], (clave, l))
            anticipadas += l > cortes[clave]
            fila = capas[clave, l]
            fila[0] += 1
            fila[1] += q+l
        else:
            exigir(a*K.denominator <= l*K.numerator, (a, q, l))
            fuera += factor*l
    exigir(masa == valor == 8**H, (H, K, masa, valor))
    exigir(all((c, l) in capas for c, l in cortes.items()), (H, K))
    total = sum((Fraction(1, a) for a, y in cortes), Fraction())
    suma = Fraction()
    for ((a, y), l), (n, s) in capas.items():
        exigir(s >= a*n*n, (a, y, l, n, s))
        suma += Fraction(a, l*l)*(n*(1+Fraction(a, l)/K)-Fraction(2*a*n*n, 3*l)/K)
    superior = sum((K*K/a*polinomio(Fraction(a, l)/K)
                    for (a, y), l in cortes.items()), Fraction())
    inferior = 1+1/(3*K)-2*Fraction(fuera, masa)
    exigir(inferior <= suma <= superior <= Fraction(135, 28)*K*K*total, (H, K))
    print(H, K, len(cortes), anticipadas, total, Fraction(fuera, masa), int(10**6*K*K*total))


def polinomio(x):
    return 3*x/4+x*x+3*x**3/7


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    p.add_argument('--umbrales', type=Fraction, nargs='+', required=True)
    a = p.parse_args()
    exigir(min(a.alturas) >= 0 and min(a.umbrales) >= 1, vars(a))
    print('H K cilindros prefijos_anticipados Haar sin_parar K²_Haar_por_millón')
    for H in a.alturas:
        for K in a.umbrales:
            revisar(H, K)


if __name__ == '__main__':
    main()
