"""Comparación con la unión literal de las huellas de todos los anteriores."""
import argparse
from collections import Counter
from pathlib import Path

from control_quince_doble import exigir, huella, valores
from control_ventanas import anterior
from ventanas_huella import candidatos, origen, semillas


def comparar(ejecutable, maximo, plazo):
    cantidades = Counter()
    for H in range(plazo+1):
        previas = set()
        for k in range(maximo+1):
            x, y = valores(k)
            p = huella(x, H) | huella(y, H)
            s = semillas(p)
            if k and (min(s)-1)*2**H > 3**H*H:
                r = candidatos(k, H, s, Counter())
                _, a = origen(k, H, r)
                _, _, b = anterior(ejecutable, k, H, r)
                coincide = not previas.isdisjoint(p)
                exigir(bool(a) == bool(b) == coincide, (k, H, a, b, coincide))
                cantidades["apoyo" if coincide else "doble"] += 1
                cantidades["plazo_cero"] += int(H == 0)
            elif k:
                cantidades["sin_hipotesis"] += 1
            previas.update(p)
    print("Bordes", maximo, plazo, dict(cantidades))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ejecutable", type=Path)
    parser.add_argument("maximo", type=int)
    parser.add_argument("plazo", type=int)
    args = parser.parse_args()
    comparar(args.ejecutable.resolve(), args.maximo, args.plazo)
