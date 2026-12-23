"""R56. Cuenta exacta de caminos y viajeros de la red de 14 y 28 pasos.

--unidades N             longitud exacta en unidades de 14 pasos de T
--padre S                sólo caminos que terminan en el padre S
--pesos                  detalla las filas por su total de tritos
Sin argumentos contrasta los coeficientes con el árbol y con R55.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import runpy
import sys

D = runpy.run_path(str(Path(__file__).with_name("CodexBPatrones.py")))
PADRES, EMITE, CLASES, ADMITE, I = (D[k] for k in ("PADRES", "EMITE", "CLASES", "ADMITE", "I"))
COLUMNAS = set(D["U"]["COLUMNA"])
A = (43, 15, 2)
B = (2496, 2420, 1244, 385, 70, 5)
H = (525, 493, 250, 77, 14, 1)
C = {0: (6, 1), 1: (1,), 3: (18, 7, 1), 6: (), 7: (18, 7, 1)}


def valor(v, x):
    t = 0
    for c in reversed(v):
        t = t*x+c
    return t


def polinomios(n, finales):
    """Suma por las cinco clases de origen. Los destinos pueden ser desiguales."""
    u = Counter(r % 9 for r in finales)
    c = tuple(5*sum(u[i]*C[i][k] for i in CLASES if k < len(C[i])) for k in range(3))
    d = tuple(5*(len(finales)*h-(A[k]*sum(u[i] for i in COLUMNAS) if k < 3 else 0))
              for k, h in enumerate(H))
    if n == 0:
        return (len(finales),)
    if n == 1:
        return c

    def junta(a, v, b, w):
        p = [0]*max(len(a)+len(v)-1, len(b)+len(w)-1)
        for g, t in ((a, v), (b, w)):
            for k, e in enumerate(g):
                for j, f in enumerate(t):
                    p[k+j] += e*f
        return tuple(p)

    v, w = c, junta(A, c, d, (1,))
    for _ in range(3, n+1):
        v, w = w, junta(A, w, B, v)
    return w


def avance(n, finales, x):
    """Evaluación escalar por exponenciación de la matriz compañera."""
    if n < 3:
        return valor(polinomios(n, finales), x)
    v, w = (valor(polinomios(k, finales), x) for k in (1, 2))
    a, b, c, d = valor(A, x), valor(B, x), 1, 0
    m = n-2
    while m:
        if m % 2:
            w, v = a*w+b*v, c*w+d*v
        m //= 2
        if m:
            a, b, c, d = a*a+b*c, b*(a+d), c*(a+d), b*c+d*d
    return w


def directo(n, finales, x):
    """Recompone la cuenta en los 6800 orígenes sin usar A, B, C ni H."""
    t = {r: x**(I[r][1]-11) for r in PADRES}
    u, v = Counter(r % 9 for r in finales), Counter()
    for _ in range(n):
        w = Counter()
        total, dos = sum(v.values()), sum(v[j] for j in CLASES if j not in COLUMNAS)
        for r in PADRES:
            w[r % 9] += t[r]*(u[EMITE[r]]+dos if r in EMITE else total)
        u, v = w, u
        assert len(set(u.values())) == 1
    return sum(u.values())


def cuentas(n, finales):
    filas = avance(n, finales, 1)
    h = 23*n//2
    retornos = avance(n, finales, Q(1, 3))*3**(h-9*n)
    assert retornos.denominator == 1
    return filas, retornos.numerator


def muestra(n, finales, pesos):
    filas, llegadas = cuentas(n, finales)
    h = 23*n//2
    print("Unidades", n, "bits", 14*n, "tritos", h, "padres de destino", len(finales))
    print("Orígenes en una vuelta", filas, "fracción en el árbol", Q(filas, 6800*2**(14*n)))
    print("Destinos en una vuelta", llegadas, "fracción en la selección",
          Q(llegadas, len(finales)*3**h))
    if pesos:
        print("Tritos, filas")
        v = polinomios(n, finales)
        assert sum(v) == filas and sum(f*3**(h-9*n-k) for k, f in enumerate(v)) == llegadas
        for k, f in enumerate(v):
            if f:
                print(9*n+k, f)


def control():
    r55 = runpy.run_path(str(Path(__file__).with_name("CodexBMasasDePatrones.py")))
    assert COLUMNAS == {1, 3, 7}
    for i in CLASES:
        rs = [r for r in PADRES if r % 9 == i]
        assert len(rs) == 1360
        assert Counter(I[r][1]-11 for r in rs) == dict(enumerate(H))
        for j in CLASES:
            u = Counter(I[r][1]-11 for r in rs if EMITE.get(r) == j)
            assert u == dict(enumerate(C[j]))
    for k in range(6):
        a = sum(v[k] for v in C.values() if k < len(v))
        assert a == (A[k] if k < 3 else 0) and B[k] == 5*H[k]-3*a
    print("Coeficientes en orden ascendente", A, B, H)
    for n, t in enumerate(r55["N"]):
        z = avance(n, ADMITE, 0)
        assert z == sum(t.values())
        print("Prefijos de R55, unidades", n, "filas de peso once", z)
    for x in (0, 1, Q(1, 3), 7):
        for f in (PADRES, ADMITE, {327679}, {91, 111, 33279, 327679}):
            for n in (0, 1, 2, 3, 6, 11):
                p = polinomios(n, f)
                assert valor(p, x) == avance(n, f, x) == directo(n, f, x)
    print("Coinciden la cuenta por padre, la matricial y el polinomio en los 96 contrastes")
    for n in range(7):
        muestra(n, PADRES, False)
    muestra(3, {327679}, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--unidades", type=int)
    parser.add_argument("--padre", type=int)
    parser.add_argument("--pesos", action="store_true")
    args = parser.parse_args()
    if args.unidades is None:
        if args.padre is not None or args.pesos:
            parser.error("Falta --unidades N")
        control()
        return
    if args.unidades < 0:
        parser.error("Se necesita una longitud no negativa")
    if args.padre is not None and args.padre not in PADRES:
        parser.error("El destino debe ser uno de los 6800 padres")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    muestra(args.unidades, PADRES if args.padre is None else {args.padre}, args.pesos)


if __name__ == "__main__":
    main()
