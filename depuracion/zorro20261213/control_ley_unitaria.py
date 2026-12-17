"""Palabras de rachas por congruencias y por recorrido de terminales."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product

from control_flechas_unitarias import siguiente
from control_regreso_total import exigir, hojas


def terminal(s):
    return s > 1 and hojas(s) == {s}


def anterior(s):
    if s % 18 != 13:
        return None
    t, = hojas(16*(s//18)+11)
    destino, r = siguiente(t)
    exigir(t < s == destino, (s, t))
    return t, r


def coincide(s, izquierda, centro, derecha):
    if not terminal(s):
        return False
    t = s
    for r in izquierda:
        dato = anterior(t)
        if dato is None or dato[1] != r:
            return False
        t = dato[0]
    t = s
    for r in (centro,) + derecha:
        if not terminal(t):
            return False
        t, k = siguiente(t)
        if r != k:
            return False
    return True


def clases(izquierda, centro, derecha):
    palabra = (centro,) + derecha
    r = palabra[-1]
    m = 2**(r+2)
    u = 3*2**r*pow(3**r, -1, m) % m
    for r in reversed(palabra[:-1]):
        m *= 2**(r+1)
        u = 2**r*(2*u-1)*pow(3**r, -1, m) % m
    n = 3
    ramas = (1, 2)
    for r in reversed(izquierda):
        n *= 3**r
        ramas = tuple((3**r*v+2**r)*pow(2**(r+1), -1, n) % n for v in ramas)
    residuos = {u + m*((v-u)*pow(m, -1, n) % n) for v in ramas}
    exigir(len(residuos) == 2, (izquierda, centro, derecha))
    return m*n, residuos


def palabras(racha, radio, periodo):
    exponentes = range(2, racha+1)
    prob_centro = 1-Fraction(1, 2**(racha-1))
    prob_izq = (1-Fraction(1, 3**(racha-1)))/6
    prob_der = prob_centro/4
    total = completos = enteros = 0
    for b, j in product(range(radio+1), repeat=2):
        suma = Fraction(0)
        for p in product(exponentes, repeat=1+b+j):
            i, r, d = p[:b], p[b], p[b+1:]
            m, residuos = clases(i, r, d)
            suma += Fraction(24, m)
            total += 1
            for x in residuos:
                for y in (x, x+m):
                    exigir(coincide(y-1, i, r, d), (p, b, y))
            if m <= periodo:
                # X=s+1. Un terminal mayor que 1 exige X múltiplo de 4.
                directos = {x % m for x in range(4, m+1, 4)
                            if coincide(x-1, i, r, d)}
                exigir(directos == residuos, (p, b, m, directos, residuos))
                completos += 1
                enteros += m
        exigir(suma == prob_centro*prob_izq**b*prob_der**j, (b, j, suma))
        print("b", b, "j", j, "masa truncada", suma,
              "límite", Fraction(1, 6**b*4**j))
    print("palabras", total, "períodos completos", completos,
          "suma de períodos", enteros)


def medir(hasta, radio):
    histograma = Counter()
    for s in range(3, hasta+1, 4):
        if not terminal(s):
            continue
        t, b = s, 0
        while (dato := anterior(t)) is not None:
            t = dato[0]
            b += 1
        t, j = s, 0
        # El censo del futuro sólo requiere los primeros radio pasos.
        while j < radio:
            t, _ = siguiente(t)
            if not terminal(t):
                break
            j += 1
        histograma[b, j] += 1
    print("2 ≤ s ≤", hasta, "terminales", histograma.total(),
          "máximo hacia atrás", max(b for b, _ in histograma))
    print("filas B≥b, columnas J≥j, ambos de 0 a", radio)
    for b in range(radio+1):
        print(*(sum(n for (x, y), n in histograma.items() if x >= b and y >= j)
                for j in range(radio+1)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--racha", type=int, required=True)
    parser.add_argument("--radio", type=int, required=True)
    parser.add_argument("--periodo", type=int, required=True)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.racha < 2 or args.radio < 0 or args.periodo < 48 or args.hasta < 3:
        parser.error("Se requiere racha ≥ 2, radio ≥ 0, periodo ≥ 48, hasta ≥ 3")
    palabras(args.racha, args.radio, args.periodo)
    medir(args.hasta, args.radio)


if __name__ == "__main__":
    main()
