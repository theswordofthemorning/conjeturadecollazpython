"""Codex B. R97–98. Primera bajada y cancelación por otra órbita.

--origen R --destino S construye la primera bajada exacta en 298.
--demora D protege 297+D pasos con diez cruces hacia 327679.
--cruces M admite de 1 a 10 con --demora. --fila N selecciona copia.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import runpy
import sys

D = runpy.run_path(str(Path(__file__).with_name("CodexBDiametroProtegido.py")))
R, P, G, M, W = (D[k] for k in ("R", "P", "G", "M", "W"))
ALTO = 327679


def indices(lista, demora=None):
    reserva = R["reserva"](lista[0])
    if demora is None:
        return R["regla"](lista, 3, reserva, sufijo=D["sufijo"], bits_final=12)
    a, d, v, e = R["regla"](lista, 3, reserva, parar=False, sufijo=D["sufijo"])
    g, p = G[lista[-1]]
    b = 1 << (11+demora)
    z = g+3**(2+p)*v
    k = (-3*z-10)*pow(3**(3+p)*e, -1, b) % b
    return a+d*k, d*b, v+e*k, e*b


def directo(x):
    return (3*x+1)//2 if x & 1 else x//2


def prueba(lista, demora, fila=0, mostrar=False):
    a, d, v, e = indices(lista, demora)
    m = len(lista)-1
    bits = 12 if demora is None else 11+demora
    assert d == (1 << (27*m+bits))*27 and e == (1 << bits)*3**(17*m+3)
    assert 0 <= a < d and 0 <= v < e
    y = P(lista[0], a+d*fila)
    x = P(lista[-1], v+e*fila)
    cadena = list(R["cadena"](y))
    assert cadena[-1] == x and [z % M for z in cadena] == lista
    assert all(D["protegido"](z) for z in cadena)
    limite = 297 if demora is None else 27*m+27+demora
    actual, impares = y, 0
    minimo = None
    for i in range(1, limite+1):
        impares += actual & 1
        actual = directo(actual)
        assert actual > y
        if minimo is None or actual < minimo[0]:
            minimo = actual, i
        j, r = divmod(i, 27)
        if r == 0 and j <= m:
            z, t = cadena[j-1:j+1]
            assert actual == 3*t+1 and impares == 17*j+1
            assert 3**17*z < 2**27*t and 10000*actual < 28893*z
            assert z < directo(t) == directo(actual)
    if demora is None:
        assert m == 11 and directo(actual) == directo(x) < y
    else:
        assert m <= 10 and lista[-1] == ALTO
        z = R["traza"](x, 16)[0]
        assert (3*z+10) % (1 << bits) == 0 and z % 8 == 2
        t = R["traza"](x, 19)[0]
        assert (t+1) % (1 << (8+demora)) == 0
        assert actual+1 == ((t+1) >> (8+demora))*3**(8+demora)
    if mostrar:
        print("Partida en", lista[0], "t =", a, "+", d, "· n")
        print("Llegada en", lista[-1], "t =", v, "+", e, "· n")
        print("Copia", fila, "cadena protegida de", m, "cruces")
        for j, t in enumerate(cadena):
            print(j, t, "padre", t % M)
        print("T^28(Y) = T(X1) =", directo(cadena[1]))
        print("Mínimo en fechas 1 a", limite, "en", minimo[1], "valor", minimo[0])
        if demora is None:
            print("Primera bajada en 298 al valor", directo(actual))
        else:
            print("Sin bajada hasta", limite, "inclusive")
    return minimo[1]


def control():
    assert D["entrada"](ALTO) == 4 and D["bloqueo"](ALTO) == 0 and G[ALTO][1] == 16
    assert Fraction(962, 1000) < Fraction(3**17, 2**27)
    assert 3*962**10 > 2*1000**10
    assert 3*9631**11 < 2*10000**11
    print("3 · 962^10 − 2 · 1000^10 =", 3*962**10-2*1000**10)
    print("2 · 10000^11 − 3 · 9631^11 =", 2*10000**11-3*9631**11)
    print("El 327679 recibe de todos y permite todos los destinos.")
    # En los extremos se recorren las 25 combinaciones de niveles.
    tipos = {}
    for r in sorted(W):
        assert D["directo"](r, ALTO) and D["directo"](ALTO, r)
        tipos.setdefault((D["bloqueo"](r), D["entrada"](r)), r)
    assert len(tipos) == 25
    n = 0
    for r in tipos.values():
        for s in tipos.values():
            for fila in (0, 1):
                prueba([r]+[ALTO]*10+[s], None, fila)
                n += 1
    print("Primeras bajadas en 298 comprobadas", n)
    for m in range(1, 11):
        n = 0
        for r in tipos.values():
            for demora in (0, 1, 76, 381):
                prueba([r]+[ALTO]*m, demora, n)
                n += 1
        print("Cruces", m, "casos", n, "sin bajar hasta", 27*m+27+381,
              "con demora 381")
    for demora in (0, 1000, 10000):
        j = prueba([91]+[ALTO]*10, demora)
        print("Diez cruces desde el 91, sin bajar hasta", 297+demora,
              "mínimo del tramo en", j)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--origen", type=int)
    grupo = parser.add_mutually_exclusive_group()
    grupo.add_argument("--destino", type=int)
    grupo.add_argument("--demora", type=int)
    parser.add_argument("--cruces", type=int, choices=range(1, 11))
    parser.add_argument("--fila", type=int, default=0)
    a = parser.parse_args()
    if not __debug__:
        parser.error("Se necesitan las comprobaciones de Python sin -O.")
    if len(sys.argv) == 1:
        return control()
    if a.origen not in W or a.fila < 0:
        parser.error("Se requiere --origen en W y --fila no negativa.")
    if a.demora is not None:
        if a.demora < 0:
            parser.error("--demora debe ser no negativa.")
        lista = [a.origen]+[ALTO]*(a.cruces or 10)
    else:
        if a.destino not in W or a.cruces is not None:
            parser.error("Usa --destino en W o --demora D con --cruces M.")
        lista = [a.origen]+[ALTO]*10+[a.destino]
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    prueba(lista, a.demora, a.fila, True)


if __name__ == "__main__":
    main()
