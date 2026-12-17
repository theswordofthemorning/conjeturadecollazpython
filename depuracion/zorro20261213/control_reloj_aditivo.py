"""Contrastar la desigualdad cuadrática por órbitas y por momentos de palabras."""
import argparse
from collections import defaultdict
from fractions import Fraction

from control_regreso_total import exigir, paso


def directa(i, t):
    # Cuatro sumas por número final de impares y conteo de cruces del umbral.
    totales = defaultdict(lambda: [0]*5)
    for x in range(2**i):
        y = x
        r = grandes = chicos = 0
        for j in range(i):
            if 2**j >= t*3**r:
                grandes += 1
            else:
                chicos += 2**j
            if y % 2:
                chicos *= 3
                r += 1
            y = paso(y)
        b = t*3**r
        supera = int(2**i*y >= 3**r*x+b)
        exigir(supera*b*b <= grandes*b*b+chicos**2, (x, i, t))
        fila = totales[r]
        for s, dato in enumerate((1, grandes, chicos, chicos**2, supera)):
            fila[s] += dato
    return totales


def extender(filas, i, t):
    # El numerador corto se expresa sobre el denominador común 3^r.
    sucesores = defaultdict(lambda: [0]*4)
    for r, (n, grandes, suma, cuadrado) in filas.items():
        if 2**i >= t*3**r:
            grandes += n
        else:
            cuadrado += 2*2**i*suma+n*4**i
            suma += n*2**i
        for bit in (0, 1):
            fila = sucesores[r+bit]
            fila[0] += n
            fila[1] += grandes
            fila[2] += suma*3**bit
            fila[3] += cuadrado*9**bit
    return sucesores


def revisar(h, t, directo, ganancias):
    filas = {0: [1, 0, 0, 0]}
    masas = {g: [Fraction(0), Fraction(0), Fraction(0)] for g in ganancias}
    for i in range(h+1):
        if i <= directo:
            prueba = directa(i, t)
            exigir(filas == {r: v[:4] for r, v in prueba.items()}, (i, t))
        exigir(sum(v[0] for v in filas.values()) == 2**i, (i, t))
        for r, (n, grandes, _, cuadrado) in filas.items():
            b = t*3**r
            cota = min(Fraction(n), grandes+Fraction(cuadrado, b*b))
            for g in ganancias:
                if 3**r < g*2**i:
                    continue
                if i <= directo:
                    masas[g][0] += Fraction(prueba[r][4], 2**i)
                masas[g][1] += cota/2**i
                masas[g][2] += i*i*cota/2**i
        filas = extender(filas, i, t)
    for g, (exacta, total, momento) in masas.items():
        exigir(exacta <= total, (g, t))
        print(g, t, exacta, int(g*t*total*10**6), int(g*t*momento*10**6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ancho", type=int, required=True)
    parser.add_argument("--directo", type=int, required=True)
    parser.add_argument("--umbrales", type=int, nargs="+", required=True)
    parser.add_argument("--ganancias", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if not 0 <= args.directo <= args.ancho or min(args.umbrales+args.ganancias) < 1:
        parser.error("Se requieren anchos ordenados y ganancias y umbrales positivos")
    print("g t masa_directa_hasta", args.directo, "y hasta", args.ancho,
          "cotas de masa y momento bruto por g·t·10^6 truncadas")
    for t in args.umbrales:
        revisar(args.ancho, t, args.directo, args.ganancias)


if __name__ == "__main__":
    main()
