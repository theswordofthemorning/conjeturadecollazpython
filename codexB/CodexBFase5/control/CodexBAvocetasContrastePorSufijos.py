"""Control por sufijos afines de T.

La fase de la visita final determina los sufijos de la guía. Se generan
los dos sumandos afines y las potencias de tres completas sin mantener
la diferencia corregida. Las listas se comparan exactamente con el CSV.
"""

import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def recorrer(altura, pasos):
    if altura < 1 or pasos < 1:
        raise ValueError((altura, pasos))

    @lru_cache(maxsize=None)
    def hijos(i, p, c, a, b):
        # Si la fase final es beta, entonces la fase i pasos atrás es
        # beta*2**i / p, donde p es la mayor potencia de tres <= beta*2**i.
        corte = Fraction(3*p, 2**(i+1))
        vecinos = []
        if a < corte:
            vecinos.append((p, 2*c, a, min(b, corte)))
        if corte < b:
            vecinos.append((3*p, 2*c+p, max(a, corte), b))
        return vecinos

    profundidades = [[0]*(pasos+1) for _ in range(altura+1)]
    citas = [[] for _ in range(altura+1)]
    limite = 3**altura
    indices = {3**i: i for i in range(altura+1)}

    # Tras i pasos de sufijo T^i(z)=(p*z+c)/2**i y T^i(y)=(r*y+e)/2**i.
    # Al anteponer el bit t el segundo numerador se vuelve
    # (r*3**t)*y + (2*e+r*t). Lo mismo para la guía en la función hijos.
    pila = [(0, 1, 0, 1, 0, Fraction(1), Fraction(3), 0)]
    while pila:
        i, p, c, r, e, a, b, pico = pila.pop()
        for u, v, l, f in hijos(i, p, c, a, b):
            for x, y in ((r, 2*e), (3*r, 2*e+r)):
                if x > u or u > limite*x or v <= y or (v-y) % x:
                    continue
                if i >= pasos:
                    raise ArithmeticError(("quedó un sufijo", i+1))
                k = max(pico, indices[u//x])
                profundidades[k][i+1] += 1
                if x == u:
                    inferior = l*2**(i+1)/u
                    superior = min(f*2**(i+1)/u, Fraction(3, 2))
                    if inferior < superior:
                        citas[k].append((i+1, (v-y)//u, inferior, superior))
                pila.append((i+1, u, v, x, y, l, f, k))

    for h in range(altura+1):
        if h:
            for i, cantidad in enumerate(profundidades[h-1]):
                profundidades[h][i] += cantidad
            citas[h].extend(citas[h-1])
        valores = profundidades[h]
        fondo = max((i for i in range(pasos+1) if valores[i]), default=0)
        campos = [h, sum(valores), fondo, max(valores), len(citas[h]),
                  " ".join(f"{j}@{i} [{l},{f})" for i, j, l, f in sorted(citas[h]))]
        yield list(map(str, campos))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exceso", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--censo", type=Path, required=True)
    args = parser.parse_args()
    with args.censo.open(encoding="utf-8", newline="") as archivo:
        registros = list(csv.reader(archivo))
    if registros[0] != ["exceso", "estados_sin_raiz", "nivel_maximo", "ancho_maximo",
                        "encuentros", "distancia_fecha_fase"]:
        raise ValueError(registros[0])
    for fila, medida in zip(registros[1:], recorrer(args.exceso, args.pasos), strict=True):
        if fila != medida:
            raise ArithmeticError((fila, medida))
        print("Exceso", fila[0], "verificado,", fila[1], "sufijos")


if __name__ == "__main__":
    main()
