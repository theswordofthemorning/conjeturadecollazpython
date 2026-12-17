"""Cruces en la rama L. Centros exactos y comprobación independiente en positivos."""
from argparse import ArgumentParser
from fractions import Fraction


def paso(x):
    return x/2 if x.numerator % 2 == 0 else (3*x+1)/2


def firma(x, e, plazo):
    # Coeficiente inicial 3^e. Se suprime el denominador común 2^i en el código.
    valores = []
    for _ in range(plazo+1):
        valores.append((e, x))
        e += x.numerator % 2
        x = paso(x)
    return valores


def clasificar(plazo):
    x = firma(Fraction(-2), 0, plazo)
    y = firma(Fraction(-4, 3), -1, plazo)
    assert all(u != v for u, v in zip(x, y))
    z = Fraction(-17)
    e = -3
    lista = []
    for a in range(99):
        if a >= 6:
            w = firma(z-Fraction(3)**(-e), -e, plazo)
            assert all(u != v for u, v in zip(x, w))
            filas = [i for i in range(plazo+1) if y[i] == w[i]]
            if filas:
                i = filas[0]
                assert filas == list(range(i, plazo+1))
                assert y[i] == (0, 0)
                lista.append((a, i))
                print(f'a={a}, e−3={e}, g={-z}, tras la salida i={i}, desde L en {a+1+i}')
        e += 1-z.numerator % 2
        z = paso(z)
    assert z == -17 and e == 33
    assert lista == [(22, 11), (51, 27), (54, 29)]
    return dict(lista)


def enteros(n, pasos):
    lista = [n]
    for _ in range(pasos):
        n = n//2 if n % 2 == 0 else (3*n+1)//2
        lista.append(n)
    return lista


def comprobar(s, plazo, lista):
    # Imponer 2^s v≡8 módulo 9 y 3^s v≡−1 módulo 2^30.
    modulo = 2**plazo
    v = (-pow(3**s, -1, modulo)) % modulo
    v += modulo*((8*pow(2**s, -1, 9)-v)*pow(modulo, -1, 9) % 9)
    v += 9*modulo*2**(s+plazo+8)
    assert v*2**(s+plazo) > 200*modulo*3**(s+plazo)
    t, resto = divmod(2**s*v-8, 9)
    assert resto == 0 and v % 2
    x = 3**s*v-1
    assert (x+2) % modulo == 0
    u = enteros(9*t+7, s+plazo)
    y = enteros(81*t+64, s+plazo)
    assert u[s] == x and not set(u).intersection(y)
    for a in range(6, s):
        d = s-1-a
        m = 2**(a-6)*3**d*v
        k, l = 64*m-1, 384*m-2
        p, q = [enteros(i, a+plazo) for i in (9*k+7, 81*k+64)]
        r, w = [enteros(i, a+1+plazo) for i in (9*l+7, 81*l+64)]
        assert p[a:] == u[s:] and r[a+1:] == y[s:] and q[a:] == w[a+1:]
        assert not set(p).intersection(q)
        fechas = {(i, j) for i, b in enumerate(r) for j, c in enumerate(w) if b == c}
        previstas = set()
        if a in lista:
            for i in range(lista[a], plazo+1):
                assert r[a+1+i] == w[a+1+i] == (x+2)//2**i
                previstas.add((a+1+i, a+1+i))
        assert fechas == previstas, (s, a)
    print(f's={s}, {s-6} rutas, {sum(a < s for a in lista)} reuniones de L, cero de K')


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('--rachas', nargs='+', type=int, required=True)
    args = opciones.parse_args()
    if min(args.rachas) < 7:
        opciones.error('Cada racha debe tener longitud al menos siete.')
    tabla = clasificar(30)
    for longitud in args.rachas:
        comprobar(longitud, 30, tabla)
