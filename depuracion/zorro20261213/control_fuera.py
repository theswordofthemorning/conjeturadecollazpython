"""Primera salida fuera de S sin la fusión en dos pasos y relojes libres."""
from argparse import ArgumentParser
from fractions import Fraction

from control_marcas import par, unidad, vuelta
from control_orden import paso


def primera():
    for l in range(1, 15):
        cantidad = 0
        sin_tres = []
        for r in range(0, 1 << l, 4):
            v = vuelta(r, l)
            if v is None or v[:2] != (l, True):
                continue
            cantidad += 1
            _, _, p, y = v
            x = next(i for i in range(r, 3 << l, 1 << l) if i % 3 == 2)
            z = y+3**p*(x >> l)
            assert vuelta(x+(3 << l), l) == (l, True, p, z+3**(p+1))
            if (z+1) % 3:
                sin_tres.append((r, x, z, p))
        assert sin_tres == ([(11260, 27644, 11071, 8)] if l == 14 else [])
        if l >= 12:
            print("Plazo, filas de intercambio y salidas sin factor tres",
                  l, cantidad, sin_tres)
    for u in range(4):
        x, y = 27644+49152*u, 11071+19683*u
        assert vuelta(x, 14) == (14, True, 8, y)
        v = par(y)
        assert (v % 4 == 0 and v % 3 != 2) == (u == 3)
        print("Parámetro, x, y, v, marca ternaria", u, x, y, v, unidad(v))


def prefijos():
    # Los sitios son a*y+b. Antes de 14 se calculan desde el primer
    # representante físico y el incremento por una unidad de u.
    izq, der = [], []
    for lista, z, f in ((izq, 27644, 49152), (der, 82934, 147456)):
        for i in range(15):
            a = Fraction(f, 19683)
            lista.append((a, z-a*11071))
            if i < 14:
                assert f % 2 == 0
                f = f*3**(z % 2)//2
                z = paso(z)
    assert izq[-1] == (3, 2) and der[-1] == (1, 0)
    for a, b in izq[:-1]+der[:-1]:
        assert a >= Fraction(4096, 6561) and b >= -5
    for s in range(1, 22):
        izq.append((Fraction(3**(1+s//2), 1 << s), 2-s % 2))
        der.append((Fraction(1, 1 << s), 0))
    iguales = []
    raices = []
    cuenta = 0
    for i, (a, b) in enumerate(izq):
        for j, (c, d) in enumerate(der):
            if min(i, j) >= 14:
                continue
            for f, g in ((a-c, b-d), (3*a-c, 3*b+2-d), (a-3*c, b-3*d-2)):
                cuenta += 1
                if f:
                    raices.append(-g/f)
                elif not g:
                    iguales.append((i, j))
    assert iguales == [(0, 0)]
    assert max(raices) == Fraction(409600, 6487) < 11071
    assert (Fraction(4096, 6561)-9*Fraction(3, 4)**11)*11071 > 13
    print("Comparaciones, identidades y mayor raíz", cuenta, iguales, max(raices))


def orbita(n, h):
    yield n
    for _ in range(h):
        n = paso(n)
        yield n


def verificar(hasta):
    for h in range(hasta+1):
        q = 1 << h
        u = -11071*pow(19683, -1, q) % q
        x, y = 27644+49152*u, 11071+19683*u
        assert y % q == 0
        a = list(orbita(x, 14+h))
        b = list(orbita(3*x+2, 14+h))
        assert (a[14], b[14]) == (3*y+2, y)
        fechas = [(i, j) for i, v in enumerate(a) for j, w in enumerate(b)
                  if v == w or v == 3*w+2 or w == 3*v+2]
        assert fechas == [(0, 0), (14, 14)]
    print("Última profundidad contrastada, x, y", hasta, x, y)
    assert pow(2, 13122, 19683) == 1
    assert [i for i in range(13122) if pow(2, i, 19683) == 11071] == [10242]
    print("Potencias de dos, primer exponente y periodo", 10242, 13122)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 2:
        parser.error('Se necesita al menos el segundo paso')
    primera()
    prefijos()
    verificar(args.hasta)
