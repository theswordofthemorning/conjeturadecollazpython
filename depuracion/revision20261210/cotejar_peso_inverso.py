"""Segundo recuento del peso inverso por profundidad y longitud física."""
import argparse
from collections import Counter
from fractions import Fraction

from cotejar_referencia_positiva import mayorante_raiz, paso


def por_longitudes(raiz, tramos, presupuesto):
    finales = Counter()
    colas = Counter()
    pendientes = [(raiz, tramos, presupuesto, 0)]
    while pendientes:
        x, faltan, libres, largo = pendientes.pop()
        if faltan == 0:
            finales[largo] += 1
            continue
        if x%3 == 0:
            continue
        y = x
        extras = 0
        while True:
            y *= 2
            largo += 1
            if y%3 != 1:
                continue
            if extras > libres:
                colas[largo, faltan-1] += 1
                break
            pendientes.append(((y-1)//3, faltan-1, libres-extras, largo))
            extras += 1
    total = sum(Fraction(n*9**tramos, 4**largo) for largo, n in finales.items())
    for (largo, restantes), n in colas.items():
        peso = Fraction(n*9**(tramos-restantes), 4**largo)
        total += peso*Fraction(16, 15)*Fraction(12, 5)**restantes
    return total


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--casos", required=True, nargs="+", help="Pares referencia:fecha")
    p.add_argument("--digitos-ternarios", type=int, required=True)
    p.add_argument("--pares-extra", type=int, required=True)
    args = p.parse_args()
    if args.digitos_ternarios < 1 or args.pares_extra < 0:
        p.error("Se requiere v≥1 y presupuesto≥0.")
    for caso in args.casos:
        m, j = map(int, caso.split(":"))
        if m < 1 or j < 1:
            p.error("Se requieren referencias y fechas positivas.")
        x = m
        s = 0
        for _ in range(j-1):
            s += x%2
            x = paso(x)
        r = s+args.digitos_ternarios
        peso = por_longitudes(x, r, args.pares_extra)
        assert peso == mayorante_raiz(x%3**r, r, args.pares_extra)
        print(f"Referencia {m}, sitio {x}, {r} tramos, ambos pesos racionales coinciden.")
