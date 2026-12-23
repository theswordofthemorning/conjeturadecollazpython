"""Codex B · R175–198. Control entero de las uniones, el alfabeto y las subidas.

Las filas se contrastan contra pasos individuales de T. En la enumeración
inversa se conserva un cilindro binario por dibujo, suficiente para dar un
testigo, sin suponer que ese cilindro agota las posibilidades del dibujo.
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import runpy

S = runpy.run_path(str(Path(__file__).with_name("CodexBVueltasDeUves.py")))
T, M, W, salida = (S[k] for k in ("T", "M", "W", "salida"))
assert __debug__ and len(W) == 6800

# letra, tipo final, origen, pasos de T, impares, llegada
FILAS = (("A", 2, 2, 2, 1, 2), ("A", 8, 11, 1, 1, 17),
         ("B", 8, 20, 3, 1, 8), ("C", 2, 56, 4, 1, 11),
         ("C", 8, 128, 4, 0, 8), ("D", 2, 26, 2, 1, 20),
         ("D", 8, 17, 1, 1, 26), ("E", 2, 8, 2, 0, 2))
LETRAS = "ABCDE"


def sitio(x):
    return x % 9 in (2, 8)


def lee(x):
    assert sitio(x)
    if x % 9 == 8:
        return "D" if x % 4 else "E"
    return "A" if x % 4 else "B" if x % 8 else "C"


def tipo(a):
    return 2 if a in "ABC" else 8


def orden(a):
    return 3 if a in "BE" else "ACD".index(a)


def U(x):
    assert sitio(x)
    p = 0
    for n in range(1, 5):
        p += x % 2
        x = T(x)
        if sitio(x):
            return x, n, p
    raise AssertionError("Faltó el siguiente sitio")


def camino(x, n):
    t = p = 0
    ruta = [x]
    for _ in range(n):
        x, i, j = U(x)
        ruta.append(x)
        t += i
        p += j
    return "".join(map(lee, ruta)), t, p, ruta


def uniones():
    print("Raíz → los 6800 padres r + 589824 t. Imagen de la primera unión")
    # levanta T(r) a período 3M. La entrada es impar para cada viajero.
    a = {z for z in range(3*M) if sitio(z)}
    b = {r + M*t for r in W if r % 3 for t in range(3)}
    c = {T(r + M*t) % (3*M) for r in W for t in range(2)}
    s = a | b | c
    for z in range(3*M):
        v = sitio(z) or (z % M in W and z % 3 != 0) or (
            z % 9 == 5 and ((2*z-1)//3) % M in W)
        assert (z in s) == v == (z % M in s)
    for h in (a, b-a, c-(a|b), s):
        assert len(h) % 3 == 0
    print("Sitios, adicionales de W, adicionales de T(W), total por período",
          *(len(h)//3 for h in (a, b-a, c-(a|b), s)))
    print("Proporción", Fraction(len(s), 3*M))
    for d, z in ((2, 91), (3, 2)):
        assert z in s and z+M//d not in s
        print("Testigo contra período", M//d, z, z+M//d)
    assert all(4*T(T(r)) == 9*r+5 and lee(T(T(r))) == "D" for r in W)
    print("T² de cada cabecera de padre en D", len(W))


def sellos():
    assert salida(408231)[-1] == 341
    print("Primera unión de 408231", salida(408231))
    for j in range(20):
        m = 10+18*j
        x = (2**m-1)//3
        y = x
        assert x % 9 == 8
        b, c, a = 0, 1, 1
        for i in range(1, 2*m+1):
            if y % 2:
                b, c = 3*b+a, 3*c
            y, a = T(y), 2*a
            g = gcd(abs(a-c), b)
            assert a*y == c*x+b and g == gcd(abs(a-c), abs(y-x))
            assert a <= c or g*g < a
        assert y in (1, 2)
    print("Sin sello en n=1..2m para m=10+18j, j=0..19")


def filas():
    for x in range(1, M+1):
        if not sitio(x):
            continue
        y, n, p = U(x)
        f, = (f for f in FILAS if x % (9*2**f[3]) == f[2])
        a, t, g, L, P, base = f
        assert (lee(x), y % 9, n, p) == (a, t, L, P)
        assert y == base+9*3**P*((x-g)//(9*2**L))
    print("Ocho filas contra T en todos los sitios de 1 a", M)
    for f in FILAS:
        print(*f)


def crece(mapa):
    for a, t, g, L, P, base in FILAS:
        for w, (y, paso) in mapa.items():
            if tipo(w[0]) != t:
                continue
            h, = (k for k in range(3**P) if (y+paso*k-base) % (9*3**P) == 0)
            u = (y+paso*h-base)//(9*3**P)
            assert u >= 0
            yield a+w, (g+9*2**L*u, paso*2**L)


def codigo(w):
    c = LETRAS.index(w[-1])
    for a in w[-2::-1]:
        c = orden(a)+4*c
    return c


def dibujos(n=6):
    print("Enlaces, dibujos, menor y mayor reloj de T")
    mapa = {a: (next(x for x in range(1, 73) if sitio(x) and lee(x) == a), 72)
            for a in LETRAS}
    for d in range(n+1):
        assert sorted(map(codigo, mapa)) == list(range(5*4**d))
        tiempos = set()
        for w, (x, paso) in mapa.items():
            a, L, P, ruta = camino(x, d)
            assert a == w and d <= L <= 4*d and P <= d and paso == 72*2**L
            b, l, p, otra = camino(x+paso, d)
            assert (a, L, P) == (b, l, p) and otra[-1] == ruta[-1]+72*3**P
            tiempos.add(L)
        print(d, len(mapa), min(tiempos), max(tiempos))
        if d == 4:
            alternan = [w for w in mapa if tuple(map(tipo, w)) == (2,8,2,8,2)]
            assert len(alternan) == 108
            relojes = {tuple(U(x)[1:] for x in camino(mapa[w][0], 4)[3][:-1])
                       for w in alternan}
            assert len(relojes) == 36 and sum(w[-1] == "A" for w in alternan) == 36
            assert max(a**3*(4-a)**2 for a in range(5)) == 32
            print("Alternan 2,8,2,8,2, dibujos", len(alternan), "relojes", len(relojes),
                  "frente al máximo de cuatro colores", 32)
        if d < n:
            mapa = dict(crece(mapa))


def regresos():
    patron = {a+"D"+b for a in "AD" for b in ("DA", "DD", "AD")}
    casos = Counter()
    empieza = set()
    for x in range(3, M+1):
        if not sitio(x):
            continue
        w, _, _, ruta = camino(x, 4)
        assert (min(ruta) == x) == (w[:4] in patron)
        if min(ruta) == x:
            empieza.add(w[:4])
        if w[0] != "D":
            continue
        z = x
        for i in range(1, 10001):
            z = U(z)[0]
            if z == 2 or lee(z) == "D":
                break
        else:
            raise AssertionError("Tope agotado antes de regresar a D o llegar a 2")
        if z == 2:
            casos["sin regreso"] += 1
        elif w[1] == "D":
            assert i == 1 and 2*z == 3*x+1 and z > x
            casos["DD"] += 1
        elif w[1:3] == "AD":
            assert i == 2 and 8*z == 9*x+10 and z > x
            casos["DAD"] += 1
        else:
            assert 32*z <= 27*x+58 and z < x
            casos["baja"] += 1
    assert empieza == patron
    print("Cuatro enlaces sin bajar de la salida, x>2", *sorted(empieza))
    print("Desde D hasta D o 2, origen hasta", M, sorted(casos.items()))
    for x, d in ((17, 1), (62, 2), (242, 3)):
        w, _, _, ruta = camino(x, d)
        assert w[0] == w[-1] == "D" and "D" not in w[1:-1]
        if d == 3:
            assert 32*ruta[-1] == 27*x+58
        print(w, *ruta)


if __name__ == "__main__":
    uniones()
    sellos()
    filas()
    dibujos()
    regresos()

