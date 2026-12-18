"""Imponer la clase de aislamiento o reservar más fechas al código propio."""
import argparse
from io import StringIO
from pathlib import Path

from control_aislamiento_quinto import exponente
from control_regreso_total import exigir
from control_seis_quintos import ensayo


def comprobar(h, c, semilla, intentos, archivo):
    for E, H in ((h//600, 6*h//5+c), (0, 29*h//24+c)):
        M = 3**exponente(E) if E else 1
        t = (M-1).bit_length()
        filas = StringIO()
        print('plazos', h, E, H, t, flush=True)
        ensayo(h, H-6*h//5, semilla, intentos, filas, M, 0, t, ajuste=True)
        for linea in filas.getvalue().splitlines():
            p = int(linea.split()[-1], 16)
            x = 81*p+20
            exigir(p % M == 0 and (x+1) % 2**(E+2) == 0, h)
            r = ((x+1) & -(x+1)).bit_length()-1
            exigir(((x+1) >> r)*pow(3, r, 4) % 4 == 3, (E, r))
            print(linea, file=archivo, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    parser.add_argument('--adicional', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    parser.add_argument('--origenes', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.adicional >= 0 and min(args.alturas) >= 600 and args.intentos > 0, args)
    with args.origenes.open('w') as archivo:
        for h in args.alturas:
            comprobar(h, args.adicional, args.semilla, args.intentos, archivo)
