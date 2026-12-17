"""Contraste entre fechas de T, hojas por descenso y flechas de coste uno."""
import argparse
from collections import Counter

from control_regreso_total import exigir, hojas, paso
from reloj_terminales import extremo


def siguiente(s):
    t, r = s, 0
    while t % 2:
        t = paso(t)
        r += 1
    return paso(t), r


def revisar(hasta):
    imagen = {}
    votos = Counter()
    terminales = {s for s in range(2, hasta+1) if hojas(s) == {s}}
    for s in sorted(terminales):
        t, r = siguiente(s)
        exigir(r >= 2 and t % 18 == 13, (s, t, r))
        n = t//18
        exigir(hojas(16*n+11) == {s}, (s, n))
        e, coste = extremo(t, True)
        exigir((coste == 0) == (hojas(t) == {t}), (s, t, e, coste))
        if coste == 0:
            exigir(e == t and 9*s+5 <= 8*t and t not in imagen, (s, t, e))
            imagen[t] = s
        votos[s % 18 == 13, coste == 0] += 1
    exigir({t for t in imagen if t <= hasta} == {s for s in terminales if s % 18 == 13},
           hasta)
    print("2 ≤ s ≤", hasta, "terminales", len(terminales))
    for (entra, sale), cuenta in sorted(votos.items()):
        print("entra", int(entra), "sale", int(sale), "cantidad", cuenta)


def familias(largo, muestras):
    flechas = 0
    for k in range(largo+1):
        for m in range(muestras):
            s = 48*8**k*(6*m+1)-5
            exigir(s % 18 != 13, (k, m))
            for i in range(k+1):
                exigir(hojas(s) == {s}, (k, m, i, s))
                t, r = siguiente(s)
                exigir(r == 2 and 8*t == 9*s+5, (s, t, r))
                exigir((hojas(t) == {t}) == (i < k), (k, m, i, t))
                if i < k:
                    exigir(t == 48*8**(k-i-1)*9**(i+1)*(6*m+1)-5, (k, m, i))
                    flechas += 1
                s = t
    print("0 ≤ k ≤", largo, "0 ≤ m <", muestras,
          "cadenas", (largo+1)*muestras, "flechas", flechas)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--largo", type=int, required=True)
    parser.add_argument("--muestras", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 2 or args.largo < 0 or args.muestras < 1:
        parser.error("Se requiere hasta ≥ 2, largo ≥ 0 y muestras ≥ 1")
    revisar(args.hasta)
    familias(args.largo, args.muestras)


if __name__ == "__main__":
    main()
