"""Palabras de lectura, clases de la segunda hoja y márgenes en cuatro novenos."""
import argparse
from collections import Counter
from fractions import Fraction

from contraste_franja_tardia import padres
from control_fecha_red import DERECHA, IZQUIERDA, trayectoria
from control_intervalo_red import invertir
from control_regreso_total import exigir, factor, paso
from control_segunda_hoja import lectores
from control_ventana_exacta import limite
from reloj_terminales import F, recorrido

M = 3**89
RHO = Fraction(3, 2)


def reconocer(p, A, j):
    s = 54*p+13
    x = 81*p+20
    R, _ = factor(x+1, 2)
    y = F(x)-1
    z, v = A, 0
    for _ in range(j):
        v += z%2
        z = paso(z)
    # Buscar físicamente ambas previas y guardar el primer sitio encontrado.
    t, w = z, v
    for i in range(limite(z)+1):
        if t in (y, 3*y+2):
            break
        w += t%2
        t = paso(t)
    exigir(t in (y, 3*y+2), (p, A, j))
    fisica = Fraction(2)**(j+i-R)*Fraction(3)**(R+int(t!=y)-w)
    letras = ''
    while i:
        if z%2 == 0:
            letras += 'P'
            z //= 2
            i -= 1
        elif z%4 == 1:
            if i == 1:
                break
            letras += 'D'
            z = (3*z+1)//4
            i -= 2
        elif F(z)%4 == 1:
            letras += 'V'
            z //= 2
            i -= 1
        else:
            break
    if letras.endswith('V'):
        letras = letras[:-1]
        z = 2*z+1
    palabra = letras.replace('VD', 'L')
    exigir('V' not in palabra and 'LP' not in palabra, (A, letras))
    l = factor(z+1, 3)[0]
    f = Fraction(z+1, s+1)/RHO**l
    exigir(f in (1,2), (p, z, l, f))
    lam = Fraction(2, 3)*f*RHO**l*Fraction(2**j, 3**v)
    lam *= 2**palabra.count('P')*Fraction(4, 3)**palabra.count('D')
    lam *= Fraction(8, 3)**palabra.count('L')
    exigir(lam == fisica, (p, A, j, lam, fisica, letras))
    return palabra, l, int(f == 2), lam


def contrastar(fin, plazo, factor_maximo):
    libres = Counter()
    lecturas = Counter()
    for p in range(3, fin, 8):
        if F(81*p+20)%4 != 3:
            continue
        s = 54*p+13
        cola, vistos = [s], {s}
        while cola:
            z = cola.pop()
            a, l, b, _ = reconocer(p, z, 0)
            libres['L' in a, b] += 1
            for c in padres(z):
                if c <= factor_maximo*s and c not in vistos:
                    vistos.add(c)
                    cola.append(c)
        v, _ = lectores(p, s, plazo)
        exigir(v.pop(2*p+1) == 0, p)
        for codigo, j in v.items():
            A = 81*(codigo//2)+20 if codigo%2 else 9*(codigo//2)+2
            a, l, b, lam = reconocer(p, A, j)
            exigir(s in recorrido(A, j)[0], (p, codigo, j))
            if 2**j <= p:
                exigir(lam <= Fraction(33, 16), lam)
            lecturas['L' in a, b] += 1
    print('inversión libre', fin, factor_maximo, sum(libres.values()), sorted(libres.items()))
    print('otros lados', fin, plazo, sum(lecturas.values()), sorted(lecturas.items()))


def clase(d):
    R = d-3
    k = 2**(d+18)
    u = -5113563*pow(3, -R-7, 2**21) % 2**21
    p = M*((2**R*u-21)*pow(81*M, -1, k) % k)
    return p, k*M


def segunda(inicio, ultima):
    total = 0
    for d in range(inicio, ultima+1):
        R = d-3
        p, k = clase(d)
        y = 3**R*((81*p+21)//2**R)-1
        t = y//2
        m = 3**R*81*k//2**(R+1)
        n, posibles, _ = invertir(p, k, (t, m), d-1, (2, 1), False)
        exigir(not posibles, (d, posibles))
        total += n
        for b in (p+k, p+2*k):
            a = 81*b+20
            l = 9*((9*b-3)//16)+2
            s = 54*b+13
            u = trayectoria(3**R*((a+1) >> R)-1, DERECHA)
            w = trayectoria(3**(R-4)*((l+1) >> (R-4))-1, IZQUIERDA)
            exigir(u[18] == w[18] and u[17] in recorrido(l, d)[0], d)
            exigir(recorrido(a, d-1)[0] == [s, u[1]], d)
            exigir(min(recorrido(a, d)[0]) == s, d)
            v, _ = lectores(b, u[1], d-1)
            exigir(v == {2*b+1: R-1}, d)
    print('segunda hoja', inicio, ultima, 'estados', total,
          'contrastes en enteros', 2*(ultima-inicio+1))


def margen(h):
    E = 4*h//9
    p0, k = clase(E)
    p = 2**h+(p0-2**h)%k
    cantidad = (2**(h+1)-1-p)//k+1
    num, den = 2**15*19**E, 8**E
    minimo = 2**(h-E-162)
    exigir(4*minimo <= cantidad and num < minimo*den, h)
    print('borde', h, E, 'cifras en el número de candidatos', cantidad.bit_length(),
          'margen de bits sobre el error', (minimo*den//num).bit_length()-1)
    for b in (p, p+(cantidad-1)*k):
        R = E-3
        a = 81*b+20
        l = 9*((9*b-3)//16)+2
        exigir(2**h <= b < 2**(h+1) and b%M == 0 and 16*(l+1) == a+1, h)
        u = trayectoria(3**R*((a+1) >> R)-1, DERECHA)
        w = trayectoria(3**(R-4)*((l+1) >> (R-4))-1, IZQUIERDA)
        exigir(u[18] == w[18] and u[17] > 54*b+13, h)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fin', type=int, required=True)
    parser.add_argument('--plazo', type=int, required=True)
    parser.add_argument('--factor', type=int, required=True)
    parser.add_argument('--desde', type=int, required=True)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    args = parser.parse_args()
    contrastar(args.fin, args.plazo, args.factor)
    segunda(args.desde, args.hasta)
    for h in args.alturas:
        margen(h)
