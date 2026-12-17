"""Eliminar el efecto de continuaciones cortas mediante una suma finita exacta."""
import argparse
from collections import Counter
from fractions import Fraction as Q

from control_compensa_ternaria import cilindros
from control_momento_ternario import COEF, F, log_superior
from control_regreso_total import exigir

TOPE = Q(3, 2)


def ley(h):
    # Sólo importan los valores de ganancia entre uno y el tope.
    valores = {Q(1), TOPE}
    for j in range(1, h+1):
        for r in range(1, j+1):
            g = Q(3**r, 2**j)
            if 1 < g < TOPE:
                valores.add(g)
    anterior = Q(1)
    masas = {}
    for g in sorted(valores):
        if g == TOPE:
            nueva = Q(0)
        else:
            clases = cilindros(h, g)
            nueva = sum((Q(1, a) for a, _ in clases), Q(0))
        exigir(anterior >= nueva, (h, g))
        if anterior > nueva:
            masas[g] = anterior-nueva
        anterior = nueva
    return masas


def directa(h):
    # Distribución por unión de todas las palabras, sin parar en cruces.
    maximos = {}
    for j in range(1, h+1):
        for palabra in range(2**(j-1), 2**j):
            a = 3**palabra.bit_count()
            if a <= 2**j:
                continue
            q = sum(3**((palabra % (1 << i)).bit_count())*2**(j-i-1)
                    for i in range(j) if palabra >> i & 1)
            y = q*pow(2**j, -1, a) % a
            maximos[a, y] = max(maximos.get((a, y), Q(1)), min(TOPE, Q(a, 2**j)))
    tabla = Counter({Q(1): Q(1)})
    for (a, y), g in maximos.items():
        antigua = Q(1)
        b = a//3
        while b > 1:
            antigua = max(antigua, maximos.get((b, y % b), Q(1)))
            b //= 3
        if g > antigua:
            tabla[g] += Q(1, a)
            tabla[antigua] -= Q(1, a)
    return {k: v for k, v in tabla.items() if v}


def integral(g, n):
    u = TOPE/g
    exigir(u > 1, g)
    z = (u-1)/(u+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    hi = log_superior(u, n)
    base = F(TOPE)*(1-u**(-2))
    for i in (1, 3, 4):
        base -= 2*COEF[i-1]*g**i*(u**(i-2)-1)/(i-2)
    return base-2*COEF[1]*g*g*hi, base-2*COEF[1]*g*g*lo


def verificar(h, n, precision):
    masas = ley(h)
    exigir(masas == directa(h) and sum(masas.values()) == 1, masas)
    p = masas[1]
    medio = {g: v for g, v in masas.items() if 1 < g < TOPE}
    exigir(3*p > 7*TOPE*sum(medio.values()), (p, medio))
    exigir(2*COEF[1] > 3 and 3*COEF[2]+4*TOPE*COEF[3] > 0 and
           COEF[0]+2*COEF[1]*TOPE+3*COEF[2]*TOPE**2 < 7, COEF)
    termino = {Q(1): Q(1)/p}
    suma = Counter()
    indice = 0
    while termino:
        siguiente = Counter()
        for g, valor in termino.items():
            suma[g] += valor
            for b, peso in medio.items():
                if g*b < TOPE:
                    siguiente[g*b] -= valor*peso/p
        termino = siguiente
        indice += 1
    inversa = Counter()
    bajo = alto = Q(0)
    for g, valor in suma.items():
        for b, peso in masas.items():
            if b*g < TOPE:
                inversa[b*g] += valor*peso
        a, b = integral(g, n)
        bajo += min(valor*a, valor*b)
        alto += max(valor*a, valor*b)
    exigir(inversa[1] == 1 and all(g == 1 or v == 0 for g, v in inversa.items()), inversa)
    exigir(0 < bajo <= alto < F(TOPE), (bajo, alto))
    escala = 10**precision
    limite = escala//(F(TOPE)-bajo)
    exigir(limite*(F(TOPE)-bajo) < escala, limite)
    print('h', h, 'potencia nula', indice, 'productos', len(suma))
    print('Ganancia y masa', ' '.join(f'{g}={v}' for g, v in sorted(masas.items())))
    print('Integral por', escala, 'entre', int(bajo*escala), 'y', int(alto*escala)+1)
    print('c por', escala, 'mayor que', limite)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    p.add_argument('--terminos', type=int, required=True)
    p.add_argument('--precision', type=int, required=True)
    a = p.parse_args()
    exigir(min(*a.alturas, a.terminos, a.precision) >= 1, vars(a))
    for h in a.alturas:
        verificar(h, a.terminos, a.precision)


if __name__ == '__main__':
    main()
