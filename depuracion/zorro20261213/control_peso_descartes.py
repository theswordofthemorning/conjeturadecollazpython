"""Revisar los descartes mediante dos recurrencias independientes."""
import argparse

from control_demora_diadica import arboles
from control_longitud_prefijos import directo, inverso, umbrales
from control_regreso_total import exigir


def piso(n):
    return 78866*n//125000


def cota(n):
    return (118745*n+124999)//125000+1


def verificar(n):
    q = piso(n)
    base = 12**q*7**(n-q)
    exigir(3**q <= 2**n and 19**n <= 2**cota(n)*base, n)
    for j, (_, holgada, acumulada, _) in enumerate(arboles(n)):
        a = piso(j)
        exigir(holgada*12**a*7**(j-a) <= 19**j, j)
    exigir(acumulada <= (n+1)*2**cota(n), n)
    maximos = umbrales(n)
    bosque = 0
    for t in range(n):
        cuenta = directo(n, t, q, maximos)
        exigir(cuenta == inverso(n, t, q), (n, t))
        exigir(base*cuenta <= (n+1)*12**t*19**(n-t), (n, t))
        bosque += cuenta
    exigir(bosque <= n*(n+1)*2**cota(n), n)
    print("n", n, "piso", q, "cota", cota(n), "acumulada", acumulada, "bosque", bosque)


def margen(h):
    H = h.bit_length()
    E = (8539*h+9999)//10000
    L = 89887*h//100000
    W = (28*(h+1)+24)//25+3
    A = 2101*h//10000-1
    valores = [E-H-cota(L)-1, 28*h//25+E-2*L-2, E+A-2*(H+1)-cota(W)-1,
               A-2*H-5, 2*h-W]
    if h >= 2**22:
        exigir(min(valores) >= 0 and H*2**22 <= 23*h, (h, valores))
    print("h", h, "H", H, "E", E, "L", L, "W", W, "A", A, "márgenes", *valores)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arboles", type=int, nargs="+", required=True)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.arboles) < 0 or min(args.anchos) < 1:
        parser.error("Se requieren profundidades no negativas y anchos positivos")
    for n in args.arboles:
        verificar(n)
    for h in args.anchos:
        margen(h)


if __name__ == "__main__":
    main()
