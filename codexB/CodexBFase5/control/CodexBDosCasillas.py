"""Codex B. Dos casillas en W y una reunión anterior a la primera bajada.

Cada casilla se introduce como PADRE BITS TRITOS RESTO del índice t.
--origen 327679 0 0 0 --destino 91 0 0 0 --minimo 200
--columna --destino 2715 3 1 7 --inferior 9/10 --superior 99/100
--leer Y --bits 16 --destino 91 0 0 0 procesa un entero, con j=16+bits.
Todas las comparaciones se hacen con enteros. Los límites de construcción
sólo acotan los recursos del programa, no el enunciado matemático.
"""
import argparse
from fractions import Fraction
from math import gcd
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
G, M, W, T, P = (R[k] for k in ("G", "M", "W", "T", "P"))
DOS_TERCIOS = Fraction(2, 3)
UNO = Fraction(1)


def casilla(padre, bits, tritos, resto):
    if padre not in W or min(bits, tritos, resto) < 0:
        raise ValueError("Se necesitan un padre de W y datos no negativos.")
    if resto >= (1 << bits)*3**tritos:
        raise ValueError("El resto del índice debe estar reducido.")
    return P(padre, resto), 16+bits, 2+tritos


def columna():
    # t = 0 (mod 3^371), 5+9t = 0 (mod 2^373).
    t = 3**371*(-5*pow(3, -373, 1 << 373) % (1 << 373))
    assert (P(327679, t)+1) % (1 << 389) == 0
    return 327679, 373, 371, t


def trazo(y, j):
    w = 0
    tres = 1
    g = y
    for i in range(1, j+1):
        if g & 1:
            tres *= 3
            w += 1
        g = T(g)
        if tres <= (1 << i):
            raise ValueError(f"Falla la pendiente estricta en el paso {i}.")
    return g, w


def giro(s, c):
    # Orden de 2 módulo 3^(c+1) = 2 · 3^c. Se levanta un trito por vez.
    f, b, d = 3*s+1, 1, 2
    m = 3
    for _ in range(c):
        m *= 3
        opciones = [b+d*i for i in range(3) if (pow(2, b+d*i, m)*f+1) % m == 0]
        assert len(opciones) == 1
        b = opciones[0]
        d *= 3
    assert b < d and d == 2*3**c and (pow(2, b, m)*f+1) % m == 0
    return b, d


def exigencia(j, c, inferior, superior, minimo):
    if not DOS_TERCIOS <= inferior < superior <= UNO or minimo < 0:
        raise ValueError("Se exige 2/3 ≤ inferior < superior ≤ 1 y mínimo no negativo.")
    k = 3//(superior-inferior)+1
    return max(c+1, minimo, j+j+k+1)


def acepta(j, w, a, b, inferior, superior):
    if a < 1 or b < 1:
        return False
    m = (superior-inferior)/3
    q = Fraction(3**(w+a-1), 1 << (j+a+b))
    return inferior+m < q < superior-m


def longitudes(j, w, s, c, inferior, superior, minimo, limite):
    """Enumera en orden, sin usar logaritmos, los pares aceptados."""
    a = exigencia(j, c, inferior, superior, minimo)
    b, d = giro(s, c)
    if a+b > limite:
        return
    lo = (2*inferior+superior)/3
    hi = (inferior+2*superior)/3
    num = 3**(w+a-1)
    # Para cada a sólo puede servir b = floor(log2(num))-j-a+1.
    b0 = num.bit_length()-j-a
    b += max(0, (b0-b+d-1)//d)*d
    while a+b <= limite:
        den = 1 << (j+a+b)
        if num*lo.denominator <= den*lo.numerator:
            a += 1
            num *= 3
            continue
        if num*hi.denominator < den*hi.numerator:
            yield a, b
        b += d


def ajuste(origen, destino, a, b):
    r, j, h = casilla(*origen)
    s, k, c = casilla(*destino)
    g, w = trazo(r, j)
    assert a >= c+1 and b >= 1
    m = 1 << (k+a+b)
    d = 3**(a-(c+1)+h+w)
    f, t = divmod((3*s+1)*(1 << b)+1, 3**(c+1))
    assert t == 0 and gcd(m, d) == 1
    # d*u - m*v = 2^a*f - 3^(a-c-1)*(g+1).
    z = (f << a)-3**(a-c-1)*(g+1)
    u = z*pow(d, -1, m) % m
    v, t = divmod(d*u-z, m)
    assert t == 0 and 0 <= v < d
    return u, m, v, d


def val(z):
    if z <= 0:
        raise ValueError("La valoración exige un entero positivo.")
    return (z & -z).bit_length()-1


def lee(y, j, destino, inferior=DOS_TERCIOS, superior=UNO, minimo=0):
    """Devuelve None si esta salida no aplica. No examina otras reglas."""
    if y <= 0 or y % M not in W or j < 16:
        raise ValueError("La entrada ha de ser de W con j ≥ 16.")
    s, k, c = casilla(*destino)
    g, w = trazo(y, j)
    a = val(g+1)
    if a < exigencia(j, c, inferior, superior, minimo):
        return None
    cima = 3**a*((g+1) >> a)-1
    b = val(cima)-1
    if b < 1:
        return None
    x, resto = divmod((cima >> b)-1, 3)
    if resto or x % ((1 << k)*3**c) != s:
        return None
    if not acepta(j, w, a, b, inferior, superior):
        return None
    assert 0 < x < y and inferior*y < x < superior*y
    return a, b, x


def verifica(origen, destino, a, b, inferior, superior, minimo, fila=0, recorrer=True):
    r, j, h = casilla(*origen)
    s, k, c = casilla(*destino)
    u, m, v, d = ajuste(origen, destino, a, b)
    y = r+(1 << j)*3**h*(u+m*fila)
    x = s+(1 << k)*3**c*(v+d*fila)
    assert lee(y, j, destino, inferior, superior, minimo) == (a, b, x)
    # Cambiar el bit a+1 del parámetro conserva a, pero en la cima
    # sólo queda un factor 2. Así se pierde la salida con b positivo.
    otro = y+(1 << (j+a+1))*3**h
    assert lee(otro, j, destino, inferior, superior, minimo) is None
    assert (otro-y) % ((1 << (j+a+1))*3**h) == 0
    if recorrer:
        t = y
        for i in range(1, j+a+b+2):
            if j < i <= j+a:
                assert t % 2 == 1
            elif i > j+a:
                assert t % 2 == 0
            t = T(t)
            assert t > y
            if i == j+a+b:
                assert t == 3*x+1
        assert t == T(x)
    return y, x, u, m, v, d


def ejemplo(origen, destino, inferior, superior, minimo, limite, fila=0,
            mostrar=True, completo=True):
    r, j, h = casilla(*origen)
    s, k, c = casilla(*destino)
    _, w = trazo(r, j)
    ab = next(longitudes(j, w, s, c, inferior, superior, minimo, limite), None)
    if ab is None:
        b, d = giro(s, c)
        raise ValueError(f"No se encontró a+b ≤ {limite}. Las b valen {b} + {d}·n. "
                         "Se puede aumentar --limite o ensanchar el intervalo.")
    a, b = ab
    y, x, u, m, v, d = verifica(origen, destino, a, b, inferior, superior, minimo, fila,
                                 recorrer=(j+a+b <= 50000))
    if mostrar:
        print("Padres", origen[0], "→", destino[0], "j", j, "peso", w,
              "a", a, "b", b, "encuentro", j+a+b+1)
        print("Profundidad en los índices, bits y tritos",
              (j-16+k+a+b, h-2), "→", (k-16, h+w+a-3))
        print("Franja", inferior, "< X/Y <", superior, "copia", fila,
              "bits de Y", y.bit_length(), "bits de X", x.bit_length())
        if completo:
            print("t inicial =", origen[3]+(1 << (j-16))*3**(h-2)*u,
                  "+ 2^"+str(j-16+k+a+b)+" · 3^"+str(h-2)+" · n")
            print("t final =", destino[3]+(1 << (k-16))*3**(c-2)*v,
                  "+ 2^"+str(k-16)+" · 3^"+str(h+w+a-3)+" · n")
            print("Y =", y)
            print("X =", x)
            print("TX =", T(x))
    return a, b


def control():
    cuenta = 0
    for r in (91, 27, 639, 871, 12135, 65535):
        for s in (91, 327679, 2715, 524287, 639):
            origen = (r, 0, 0, 0)
            destino = (s, 0, 0, 0)
            for n in (0, 1, 5):
                ejemplo(origen, destino, DOS_TERCIOS, UNO, 0, 10000, n, False)
                cuenta += 1
    print("Seis pesos y cinco destinos, tres copias por par", cuenta)
    for r in (27, 327679, 524287):
        ejemplo((r, 0, 0, 0), (r, 0, 0, 0), Fraction(99, 100), UNO,
                1000, 100000, completo=False)
    print("Columna del 327679 a 373 bits y 371 tritos")
    for destino in ((91, 0, 0, 0), (2715, 3, 1, 7), (327679, 0, 0, 0)):
        ejemplo(columna(), destino, Fraction(9, 10), Fraction(99, 100),
                0, 100000, completo=False)
    print("Contraste paso a paso en las construcciones hasta 50000 pasos")
    print("Se comprueba el cambio de veredicto al sumar 2^(a+1) al parámetro.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=False)
    g.add_argument("--origen", nargs=4, type=int)
    g.add_argument("--columna", action="store_true")
    g.add_argument("--leer", type=int)
    p.add_argument("--bits", type=int, default=0)
    p.add_argument("--destino", nargs=4, type=int)
    p.add_argument("--inferior", type=Fraction, default=DOS_TERCIOS)
    p.add_argument("--superior", type=Fraction, default=UNO)
    p.add_argument("--minimo", type=int, default=0)
    p.add_argument("--limite", type=int, default=100000)
    p.add_argument("--fila", type=int, default=0)
    p.add_argument("--breve", action="store_true")
    a = p.parse_args()
    if not __debug__:
        p.error("Usar Python con comprobaciones activas.")
    if len(sys.argv) == 1:
        return control()
    if not a.destino or min(a.bits, a.minimo, a.limite, a.fila) < 0:
        p.error("Revisa el destino y los parámetros no negativos.")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        if a.leer is not None:
            print(lee(a.leer, 16+a.bits, a.destino, a.inferior, a.superior, a.minimo))
            return
        if not a.origen and not a.columna:
            p.error("Falta --origen, --columna o --leer.")
        ejemplo(a.origen or columna(), a.destino, a.inferior, a.superior,
                a.minimo, a.limite, a.fila, completo=not a.breve)
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
