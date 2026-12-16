"""Reuniones de índices menores. Control exacto por franja y por regla."""
from argparse import ArgumentParser
from fractions import Fraction

from saltos_simultaneos import leer


def progresion(w, c):
    n = w-c
    modulo = 3**(w+2)
    resto = (3**(w-2)*44*pow(2, -n, 81)-1)*pow(4, -1, modulo)
    return resto % modulo, modulo


def parametros(k):
    v, w = 4*k+1, 2
    while v % 3 == 0:
        w += 1
        v //= 3
    for c in (1, 0):
        n = w-c
        if c == 0 and w < 4:
            continue
        t, resto = divmod(2**n*v-44, 81)
        if resto == 0:
            assert t >= 0 and 6*t+3 < 8*t+4 < k
            return t, n
    return None


def verificar(k, t, n):
    i, j = 8*t+4, 6*t+3
    assert leer(9*i+2, 2)[0][-1] == 9*j+2
    assert leer(81*i+20, n+5)[0][-1] == 9*k+2
    assert leer(81*j+20, n+3)[0][-1] == 81*k+20


def indices(a, b, r, m):
    return range(a+(r-a) % m, b, m)


def triangular(a, b):
    casos = set()
    w = 2
    while 3**(w-2) <= 4*(b-1)+1:
        for c in (1, 0):
            if not c and w < 4:
                continue
            for k in indices(a, b, *progresion(w, c)):
                assert k not in casos
                casos.add(k)
        w += 1
    # Otras dos orientaciones, con el índice mayor igual a 8t+4.
    for i in indices(a, b, 68, 128):
        u = (i-68)//128
        verificar(81*u+43, 16*u+8, 2)
        assert max(81*u+43, 96*u+51) < i
    for i in indices(a, b, 100, 256):
        u = (i-100)//256
        verificar(243*u+95, 32*u+12, 3)
        assert max(243*u+95, 192*u+75) < i
    return casos


def revisar(h):
    a, b = 2**h, 2**(h+1)
    triangulo = triangular(a, b)
    etiquetas = ['551', '767', 'quince', 'otras_4_7', 'triángulo', 'vuelta2', 'vuelta3', 'potencia']
    filas = [[0]*6 + [None] for _ in etiquetas]
    for k in range(a, b):
        dato = parametros(k)
        assert (k in triangulo) == (dato is not None)
        if dato is not None:
            verificar(k, *dato)
        v, r = divmod(k, 27)
        x, y = 9*k+2, 81*k+20
        potencia = (4*k+1) % 3**10 == 0
        reglas = [k % 216 == 61, k % 216 == 85, r == 15, r in (4, 7),
                  dato is not None, k % 128 == 68, k % 256 == 100, potencia]
        if not any(reglas):
            continue
        if potencia:
            m = (4*k+1)//3**10
            for i, z in enumerate((x, y)):
                p = 2**(12+i)*m-1
                assert 0 < p and 12*(p+1) <= x and leer(p, 14+i)[0][-1] == z
        izq, der = leer(x, h)[0], leer(y, h)[0]
        bajo = 12*(min(izq)+1) <= x
        otro = 12*(min(der)+1) <= x
        directa = not set(izq).isdisjoint(der)
        antes = directa or (bajo and otro)
        if r in (4, 7, 15):
            l, reloj = {4: (8*v+1, 3), 7: (16*v+4, 4), 15: (4*v+2, 2)}[r]
            p = 9*l+2
            assert l < k and leer(9*p+2, reloj)[0][-1] == x
            reglas[3] &= 12*(min(leer(p, h)[0])+1) <= x
            if reglas[0] or reglas[1] or reglas[2]:
                u = k//216
                fin = 81*u+23 if reglas[0] else 81*u+32 if reglas[1] else 18*v+10
                pasos = 7 if reglas[0] else 6 if reglas[1] else 1
                assert leer(p, pasos)[0][-1] == fin and 12*(fin+1) <= x
        libre = not antes
        for i, aplica in enumerate(reglas):
            if not aplica or (i < 4 and not otro):
                continue
            f = filas[i]
            f[0] += 1
            f[1] += antes
            f[2] += not antes and not libre
            if libre:
                f[3] += 1
                f[4] += not bajo and not otro
                f[5] += min(izq) >= x and min(der) >= x
                if f[6] is None:
                    f[6] = k
                libre = False
    print('h', h, 'regla aplican ya_directa_o_dos solape_anterior nuevos sin_ningún_corte ambos_sobre_x primer_k')
    for nombre, f in zip(etiquetas, filas):
        assert f[0] == sum(f[1:4]) and f[5] <= f[4] <= f[3]
        print(nombre, *f)
    print('Ganancia respecto a directa o doble', sum(f[3] for f in filas))


def bordes(w_max):
    print('w c k_inicial módulo t_inicial')
    suma = Fraction()
    for w in range(2, w_max+1):
        for c in (1, 0):
            if not c and w < 4:
                continue
            r, m = progresion(w, c)
            t, n = parametros(r)
            assert n+c == w
            verificar(r, t, n)
            verificar(r+m, *parametros(r+m))
            print(w, c, r, m, t)
            suma += Fraction(1, m)
    assert suma+Fraction(1, 3**(w_max+2)) == Fraction(5, 243)
    print('Densidad con ambas orientaciones', 1-(1-Fraction(5, 243))*(1-Fraction(3, 256)))
    for h in (0, 1, 2, 3, 20, 100, 1000):
        m = 2**(h+3)
        u = -597*pow(729, -1, m) % m
        k = 81*u+66
        x = 9*k+2
        izq, der = leer(x, h)[0], leer(9*x+2, h)[0]
        assert min(izq) >= x and min(der) >= x and set(izq).isdisjoint(der)
        assert all(z % 8 == 7 for z in izq) and all(z % 8 != 7 for z in der)
        verificar(k, *parametros(k))
        print('Altos', h, 'bits de k', k.bit_length())


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', required=True, type=int, nargs='+')
    p.add_argument('--potencias', required=True, type=int)
    args = p.parse_args()
    if not __debug__ or args.potencias < 4 or min(args.alturas) < 0:
        p.error('Usar comprobaciones activas, potencias desde 4 y alturas no negativas.')
    bordes(args.potencias)
    for altura in args.alturas:
        revisar(altura)
