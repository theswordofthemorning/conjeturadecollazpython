"""Cruces exactos entre tablas. No ejecuta los censos de los que proceden."""
from argparse import ArgumentParser
import csv
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


def filas(archivo):
    with archivo.open() as f:
        return [tuple(map(int, v)) for v in list(csv.reader(f))[1:]]


def decimal(x):
    with localcontext() as c:
        c.prec = 18
        return Decimal(x.numerator)/Decimal(x.denominator)


def precio(evidencia, referencia, gmp):
    v, p, ipp, ant = [Fraction(*map(int, linea.split())) for linea in referencia.read_text().splitlines()]
    assert p-ipp == ant
    tabla = {}
    for nombre in ("inversas", "inversas8192", "inversas8192_mas"):
        for h, d, a, b, c, e in filas(evidencia / (nombre+".csv")):
            assert (h, d, 0) not in tabla
            tabla[h, d, 0] = Fraction(a, b)
            tabla[h, d, 1] = Fraction(c, e)
            assert 0 < tabla[h, d, 1] <= tabla[h, d, 0] <= 1
            if d:
                for i in (0, 1):
                    assert tabla[h, d, i] <= tabla[h, d-1, i]
    assert tabla[8192, 0, 0] == v and tabla[8192, 0, 1] == p
    print("H 8192. Resto del piloto con criba previa", decimal(ant))
    print("D  fracción pendiente  porcentaje eliminado del resto anterior")
    for d in range(1, 7):
        f = tabla[8192, d, 1]
        assert f < ant
        print(d, decimal(f), decimal(100*(1-f/ant)))
    if gmp:
        otro = {}
        for linea in gmp.read_text().splitlines():
            h, d, i, u, v = map(int, linea.split())
            assert (h, d, i) not in otro
            otro[h, d, i] = Fraction(u, v)
        assert otro == {k: f for k, f in tabla.items() if k[0] == 8192}
    for h in (160, 8192):
        grupos = filas(evidencia / f"padres{h}.csv")
        assert sum(r[2] for r in grupos) == 6800 and len(grupos) == 53
        assert len(set(r[:2] for r in grupos)) == 53
        for w, c, n, primero, d0, d1, d2, d3 in grupos:
            assert 0 < d3 <= d2 <= d1 < d0
            if h == 8192 and (w, c) == (11, 11):
                assert n == 160
                for d, f in enumerate((d0, d1, d2, d3)):
                    assert tabla[h, d, 0] == Fraction(f, 1 << (h-16))


def atomo(n, t, h, l, menor):
    x = n
    peso = 0
    for _ in range(t):
        peso += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
        assert x > n
    assert 3**(peso-2) < 2**t < 3**(peso-1)
    g = Fraction(3**(peso-1), 2**t)
    assert Fraction(3, 2)**(h-1) < g < Fraction(3, 2)**h
    assert 2**(l-1) < 3*g < 2**l
    assert x % 3 == 1 and x % 2**l == 0
    assert x//2**l < n < x//2**(l-1)
    u = (x-1)//3
    for _ in range(h):
        assert n < u and u % 3 == 2
        u = (2*u-1)//3
    assert u % 3 == 0 and 0 < u < n < 2*u
    if menor:
        assert u == menor
    return u


def relojes(evidencia):
    seleccion = filas(evidencia/"primero29.csv")
    assert len(seleccion) == 6800
    assert all(a == n % 589824 == primero % 589824 and j3 <= max(16, j) <= d
               for a, primero, n, j3, j, d in seleccion)
    assert min(f[3] for f in seleccion) == 62
    assert all(f[3] > 2*(f[2].bit_length()-1) for f in seleccion)
    print("Padres con un caso después del doble del reloj binario", len(seleccion))
    v = filas(evidencia/"piloto29.csv")
    assert [r[0] for r in v] == list(range(212383, 2**29, 589824))
    print("Piloto con J3 superior al reloj binario", sum(r[1] < r[2] for r in v), "de", len(v))
    datos = filas(evidencia/"atomos29.csv")
    assert [r[0] for r in datos] == list(range(16, 111))
    for t, h, l, j, filtro, cuenta, primero, menor, piloto in datos:
        assert 0 <= cuenta <= filtro <= j
        if cuenta:
            atomo(primero, t, h, l, menor)
        if piloto:
            assert (piloto, piloto.bit_length()-1, t+1, t+1, t+l) in v
            u = atomo(piloto, t, h, l, 0)
            print("Piloto de primera reunión única", piloto, u, t+1, h+1)
    print("Casos en la tabla de primeras reuniones únicas", sum(r[5] for r in datos))
    print("Fechas representadas", sum(r[5] > 0 for r in datos), "de", len(datos))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesitan los controles assert")
    p = ArgumentParser()
    p.add_argument("--evidencia", required=True, type=Path)
    p.add_argument("--referencia", required=True, type=Path)
    p.add_argument("--gmp", type=Path)
    a = p.parse_args()
    precio(a.evidencia, a.referencia, a.gmp)
    relojes(a.evidencia)
