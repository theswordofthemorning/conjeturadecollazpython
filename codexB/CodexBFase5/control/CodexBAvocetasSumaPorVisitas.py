"""Recorrido directo de todas las fases con cotas enteras dirigidas.

La fase en i es 2**i / 3**ceil(i*log_3(2)). La suma S_H incluye
las fechas 0 a H-1. Se localiza el último H en que 3*(S_H-1) queda por debajo de 8*j.
"""

import argparse
import csv
from pathlib import Path


def medir(distancias, decimales, pasos):
    if not distancias or min(distancias) < 1 or decimales < 1 or pasos < 1:
        raise ValueError((distancias, decimales, pasos))
    escala = 10**decimales
    a = b = escala
    s = t = impares = 0
    pendientes = sorted(set(distancias), reverse=True)
    tope = (8*pendientes[-1]+3)*escala
    for i in range(pasos):
        # [a,b] acota la fase en i, [s,t] la suma hasta antes de i.
        while 3*(t+b) >= tope:
            if 3*t >= tope or 3*(s+a) < tope:
                raise ArithmeticError(("corte indeciso", i, decimales))
            j = pendientes.pop()
            yield j, i, impares, decimales, a, b, s, t, tope-3*t, 3*(s+a)-tope
            if not pendientes:
                return
            tope = (8*pendientes[-1]+3)*escala
        s += a
        t += b
        a *= 2
        b *= 2
        if a > escala:
            impares += 1
            a //= 3
            b = (b+2)//3
        elif b > escala:
            raise ArithmeticError(("paridad indecisa", i+1, decimales))
    raise ArithmeticError(("horizonte insuficiente", pendientes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--distancias", type=int, nargs="+", required=True)
    parser.add_argument("--decimales", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--salida", type=Path, required=True)
    args = parser.parse_args()
    registros = list(medir(args.distancias, args.decimales, args.pasos))
    with args.salida.open("w", encoding="utf-8", newline="") as archivo:
        tabla = csv.writer(archivo, lineterminator="\n")
        tabla.writerow(("distancia", "H", "peso_H", "decimales", "fase_inf", "fase_sup",
                        "suma_inf", "suma_sup", "margen_H", "exceso_H_mas_1"))
        tabla.writerows(registros)


if __name__ == "__main__":
    main()
