"""Progresiones proporcionales en las potencias de dos, para d≤33."""
from argparse import ArgumentParser
from fractions import Fraction
from math import prod

from control_potencias import directa


def cota(t, r):
    return (2**(t-r)*(3**r-2**r)-3**r+2**(r+1))//2**t


def inicios(hasta):
    # La primera llegada da el mismo exceso que cualquier llegada posterior.
    limites = [max(cota(t, r) for t in range(1, d+2) for r in range(1, t+1))
               for d in range(hasta+1)]
    origenes = [[] for _ in limites]
    excesos = [0]*(limites[-1]+1)
    for w in range(2, len(excesos)):
        x, p = w, 0
        while x >= w:
            if x % 2:
                x = (3*x+1)//2
                p += 1
            else:
                x //= 2
                p -= 1
        excesos[w] = p+excesos[x]
        d = excesos[w]-2
        if 0 <= d <= hasta and w <= limites[d] and (pow(2, d, 3)+w) % 3 == 2:
            origenes[d].append(w)
    return limites, origenes


def forma(c, p):
    # Recuperar desde el primer bit el término aditivo de peso p.
    while c > 0 and p:
        if c % 2:
            p -= 1
            c -= 3**p
        c //= 2
    return c == p == 0


def palabra(c, p):
    # Reconstrucción por las posiciones impares desde la valoración binaria.
    posiciones = []
    for i in reversed(range(p)):
        if c <= 0:
            return None
        potencia = c & -c
        posiciones.append(potencia.bit_length()-1)
        c -= 3**i*potencia
    if c or posiciones != sorted(set(posiciones)):
        return None
    return posiciones


def coeficientes(t, r):
    # Posiciones crecientes. La última entrada debe ser impar.
    def prefijo(posicion, faltan, a):
        if posicion+faltan == t:
            yield 3**faltan*a+(3**faltan-2**faltan)*(1 << posicion)
        elif faltan == 1:
            yield 3*a+(1 << (t-1))
        else:
            yield from prefijo(posicion+1, faltan-1, 3*a+(1 << posicion))
            yield from prefijo(posicion+1, faltan, a)
    yield from prefijo(0, r, 0)


def adelante(d, w):
    casos = set()
    for t in range(1, d+2):
        for r in range(1, t+1):
            if w > cota(t, r):
                continue
            potencia = 3**r
            for a in coeficientes(t, r):
                c = a-(w << t)
                if c < potencia-2**(r+1):
                    continue
                if forma(c+2*potencia, r+1):
                    casos.add((w, t, r, c, r+1))
                if forma(c-2*(potencia//3), r-1):
                    casos.add((w, t, r, c, r-1))
    return casos


def atras(d, w):
    # Vía independiente. Se anteponen los pasos desde el último impar.
    # Si c/3^r es negativo, mientras no rebase cero la mejor extensión
    # es siempre impar. Se abandonan sólo ramas incapaces de rebasarlo.
    casos = set()

    def recorre(c, r, t):
        if c > 0:
            for C, D in ((c+2*3**r, r+1), (c-2*3**(r-1), r-1)):
                if palabra(C, D) is not None:
                    casos.add((w, t, r, c, D))
        n = d+1-t
        if not n or (c <= 0 and (3**r-c)*2**n >= 3**(r+n)):
            return
        recorre(2*c, r, t+1)
        recorre(2*c+3**r, r+1, t+1)

    recorre(1-2*w, 1, 1)
    return casos


def clase(d, caso):
    w, t, r, c, D = caso
    assert D == r-1
    C = c-2*3**D
    # Se reconstruye k por sus cifras ternarias.
    k = 0
    for e in range(1, r+1):
        m = 3**(e+1)
        k, = [u for u in (k+i*3**(e-1) for i in range(3))
              if (pow(4, u, m)*pow(2, t-d, m)-c-2*3**r) % m == 0]
    j = 2*k-d+t
    l = 2*k-d
    pos = palabra(C, D)
    L = max(t, pos[-1]+1)
    z = (-c*pow(3**r, -1, 2**L)) % 2**L
    b, resto = divmod(3**r*z+c, 2**L)
    assert not resto
    assert directa(3*z+2, L) == (b, D)
    assert directa(z, t-1)[0] % 2 == 1
    assert directa(z, t) == (w+2**(L-t)*b, r)
    h = next(i for i in range(512) if directa(w, i)[0] == 1)
    assert h <= l and 2*directa(w, h)[1]-h == d+2
    assert L <= j and k < 3**r
    assert (pow(2, j, 3**(r+1))-c) % 3**(r+1) == 2*3**r
    print('w,t,r,c,D,L,k,período', *caso, L, k, 3**r)
    return k, 3**r


def verificar(hasta):
    limites, origenes = inicios(hasta)
    print('Cota de w y número de orígenes tras exigir el resto ternario')
    familias = []
    for d, lista in enumerate(origenes):
        casos = set()
        for w in lista:
            a = adelante(d, w)
            assert a == atras(d, w)
            casos.update(a)
        if lista:
            print('d, cota, orígenes, patrones', d, limites[d], len(lista), len(casos))
        if d < 33:
            assert not casos
        else:
            for caso in sorted(casos):
                familias.append(clase(d, caso))
    # La segunda clase de 60975 es parte de la primera.
    assert familias == [(37134949678989, 3**29), (37134949678989, 3**30),
                        (158370636791672, 3**30), (135902422028285, 3**30)]
    assert len({k % 3**29 for k, _ in familias}) == 3
    medida = sum(Fraction(1, p) for _, p in familias[0:1]+familias[2:])
    assert medida == Fraction(5, 3**30)
    print('Densidad en k', medida)
    for d, k in ((32, 573), (33, 608)):
        tope = 3*Fraction(3, 2)**(d+1)*prod(1+3**i for i in range(1, d+2))
        assert 2*3**k <= tope < 2*3**(k+1)
        print('A partir de k', k, 'y hasta d', d, 'sólo cabe el caso proporcional')


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--hasta', type=int, choices=[33], required=True)
    verificar(opciones.parse_args().hasta)
