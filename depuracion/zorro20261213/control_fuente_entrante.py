"""Cotejo de la fuente de 3p por ramas, código y clases ternarias."""
import argparse
from collections import Counter
from fractions import Fraction

from control_derechas import elegido
from control_fibra_total import indice
from control_primer_codigo import marca
from control_regreso_total import exigir, factor, hojas, paso

PERIODO = 3**8


def clases(p):
    a, u = factor(4*p+1, 3)
    Q = 2**(a+2)*u
    sirve = (a >= 6 or (a == 5 and Q % 3 == 1) or
             Q % 27 == 7 or (a > 0 and Q % 27 == 17))
    return a, Q, sirve


def controlar(p):
    a, Q, sirve = clases(p)
    origenes = hojas(48*p+11)
    exigir(origenes == {2*Q-1}, p)
    s, = origenes
    v = marca(s)
    exigir(elegido(v) and (v < 2*p+1) == sirve, (p, a, Q))
    y = 9*indice(v)+2
    for i in range(a+1):
        exigir(hojas(y) == origenes, (p, i))
        y = paso(y)
    borde = hojas(54*p+13)
    exigir(borde <= hojas(81*p+20) and hojas(y) == borde | origenes, p)
    return a, v, sirve


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--periodos", required=True, type=int)
    args = p.parse_args()
    if args.periodos < 1:
        p.error("se requiere al menos un periodo")
    patron = set()
    filas = Counter()
    resumen = Counter()
    for p in range(PERIODO*args.periodos):
        a, v, sirve = controlar(p)
        if p < PERIODO and sirve:
            patron.add(p)
            filas[min(6, a)] += 1
        exigir(sirve == (p % PERIODO in patron), p)
        if elegido(2*p+1):
            resumen["elegidos"] += 1
            if sirve:
                resumen["derecha" if v % 2 else "izquierda"] += 1
                resumen["cubiertos"] += 1
    total = (Fraction(1, 27)+sum(Fraction(2, 3**(a+3)) for a in range(1, 5))
             +Fraction(2, 3**6)+Fraction(1, 3**8))
    exigir(total == Fraction(len(patron), PERIODO), filas)
    if args.periodos % 8 == 0:
        exigir(Fraction(resumen["cubiertos"], resumen["elegidos"]) == total, resumen)
    print("índices cotejados", PERIODO*args.periodos)
    print("clases por mínimo de a y 6", sorted(filas.items()))
    print("fracción", total)
    print("entre elegidos", sorted(resumen.items()))


if __name__ == "__main__":
    main()
