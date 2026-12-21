"""Controles independientes de las dos bases, las alturas y el margen de los cortes."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, groupby, product
from math import factorial, lcm


@lru_cache(maxsize=25000)
def rango(filas):
    if not filas:
        return 0
    t = list(filas)
    fila = 0
    for j in range(len(filas[0])):
        pivote = next((i for i in range(fila, len(t)) if t[i][j]), None)
        if pivote is None:
            continue
        t[fila], t[pivote] = t[pivote], t[fila]
        for i in range(fila+1, len(t)):
            if t[i][j]:
                t[i] = tuple(t[fila][j]*x-t[i][j]*y for x, y in zip(t[i], t[fila]))
        fila += 1
    return fila


def base(v, orden):
    res = []
    for i in orden:
        sub = tuple(v[j] for j in res+[i])
        if rango(sub) == len(res)+1:
            res.append(i)
    return res


def comprobar_bases(longitud, dimension):
    valores = (-1, 0, 1) if dimension == 2 else (0, 1)
    letras = [f for f in product(valores, repeat=dimension) if any(f)]
    n = iguales = dependientes = ceros = 0
    indices = range(longitud)
    for y in product(letras, repeat=longitud):
        z = (y[0],)+tuple(tuple(a-b for a, b in zip(v, u)) for u, v in zip(y, y[1:]))
        iz = base(z, indices)
        de = base(y, reversed(indices))
        d = rango(y)
        assert d == rango(z) == len(iz) == len(de)
        dependientes += int(d < longitud)
        ceros += int(any(not any(f) for f in z))
        for k in range(1, longitud):
            assert sum(j >= k for j in de) == rango(y[k:])
            assert sum(i <= k for i in iz) == rango(y[:k+1])
            a = sum(j >= k for j in de)
            b = 1+sum(i > k for i in iz)
            assert a >= b
            iguales += int(a == b)
        n += 1
    print("bases", dimension, longitud, n, dependientes, ceros, iguales, sep=",")


def trayectoria(x, pasos):
    sitios = [x]
    fechas = [0]
    valoraciones = []
    for _ in range(pasos):
        if x == 1:
            break
        y = 3*x+1
        e = (y & -y).bit_length()-1
        x = y >> e
        assert x % 2 and e >= 1
        sitios.append(x)
        fechas.append(fechas[-1]+e)
        valoraciones.append(e)
    return sitios, fechas, valoraciones


def rachas(v):
    i = 0
    for e, grupo in groupby(v):
        j = i+len(list(grupo))
        yield i, j, e
        i = j


def marca(sitios, fechas, v, eleccion):
    D = lcm(*(abs(2**e-3) for _, _, e in eleccion))
    q = len(v)
    ultimo = 0
    beta = F(0)
    previo = D*3**q*sitios[0]
    nulos = 0
    for i, j, e in eleccion:
        centro = F(1, 2**e-3)
        d = fechas[i]-fechas[ultimo]
        y = D*2**fechas[j]*3**(q-j)*(sitios[j]-centro)
        assert y != 0 and y.denominator == 1 and y % 2**fechas[j] == 0
        assert y == D*2**fechas[i]*3**(q-i)*(sitios[i]-centro)
        z = beta
        for f in v[ultimo:i]:
            z = (3*z+1)/2**f
        a = D*2**d*(z-centro)
        assert a.denominator == 1
        assert y-previo == 2**fechas[ultimo]*3**(q-i)*a
        g = max(F(3**(i-l), 2**(fechas[i]-fechas[l])) for l in range(ultimo, i+1))
        assert g <= F(3, 2)**v[ultimo:i].count(1)
        assert abs(a) <= D*2**d*g*(abs(centro)+abs(beta)+F(d, 2))
        nulos += int(a == 0)
        ultimo, previo, beta = j, y, centro
    A = sum(j-i for i, j, e in eleccion if e == 1)
    P = v.count(1)
    E = sum(e*(j-i) for i, j, e in eleccion if e != 1)
    return nulos, 3**A*2**(E+P) > (sitios[0]+1)*3**P


def control_orbitas(tope, pasos, maximo):
    n = fuera = ceros = partidas = 0
    totales = [0]*(maximo+1)
    for x in range(3, tope+1, 2):
        sitios, fechas, v = trayectoria(x, pasos)
        tramos = list(rachas(v))
        for r in range(1, min(maximo, len(tramos))+1):
            for eleccion in combinations(tramos, r):
                a, b = marca(sitios, fechas, v, eleccion)
                ceros += a
                fuera += b
                n += 1
                totales[r] += 1
        for i, j, e in tramos:
            if j-i > 1:
                par = ((i, i+1, e), (i+1, j, e))
                assert marca(sitios, fechas, v, par)[0] >= 1
                partidas += 1
    assert n and fuera
    print("orbitas", tope, pasos, n, ceros, fuera, *totales[1:], sep=",")
    print("partidas", partidas, sep=",")


def margenes():
    assert 2**15849 < 3**10000 and 3**200 < 2**317
    assert sum(F(694, 1000)**i/factorial(i) for i in range(6)) > 2
    assert F(2000, 512**2*694) > F(109, 10**7) > F(21, 2000000)
    assert F(1415, 1000)**2 > 2
    # Para m >= 100000 y s >= m/100 se tiene 1/s <= 1/1000.
    assert F("0.2075")*F("0.999")-F("1.585")*10/512 >= F("0.175")
    assert F("0.20755")+F("1.585")*10/512 <= F("0.24")
    assert F(6, 5)*F("0.20755") <= F(1, 4)
    assert (F(6, 5)*F("1.585")+F("1.415"))/512 <= F("0.0065")
    assert F("0.825") < F("0.91")**2 and F("0.825")**24 < F("0.01")
    assert F(6, 5)*F("0.99")-F("0.0065")/F("0.09")-F(6, 100000) >= F("1.115")
    assert F("1.585")*26/50000+F("0.01")-F("1.115")*F("0.5849") <= -F("0.641")
    assert F("0.999990")-(1-F(21, 2000000)) == F(1, 2000000)
    print("margenes", "racionales", "correctos", sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ("longitud", "tope", "saltos", "marcas"):
        parser.add_argument("--"+nombre, required=True, type=int)
    op = parser.parse_args()
    assert 1 <= op.longitud <= 6 and op.tope >= 5 and op.saltos > 0 and op.marcas > 0
    margenes()
    for d in (2, 3):
        comprobar_bases(op.longitud, d)
    control_orbitas(op.tope, op.saltos, op.marcas)


if __name__ == "__main__":
    main()
