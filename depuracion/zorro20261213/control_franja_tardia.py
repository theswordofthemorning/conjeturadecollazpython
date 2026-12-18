"""Contraste de clases de entrada y aislamiento con el mismo plazo largo."""
import argparse
from io import StringIO
from pathlib import Path

from control_derechas import elegido
from control_regreso_total import exigir, paso
from control_seis_quintos import ensayo


def controlar(h, c, H, semilla, intentos, archivo):
    M = 3**(3*H+18)
    for e, modulo, residuo in [(1, 27, 12), (2, 81, 8), (3, 243, 164), (0, M, 0)]:
        coste = (modulo**(1 if e else 2)-1).bit_length()
        filas = StringIO()
        print("clase", h, c, H, e, modulo, residuo, coste, flush=True)
        ensayo(h, c, semilla, intentos, filas, modulo, residuo, coste)
        for linea in filas.getvalue().splitlines():
            p = int(linea.split()[-1], 16)
            exigir(p % modulo == residuo, e)
            x = 81*p+20
            if e:
                if e == 1:
                    q = (16*p-3)//27
                elif e == 2:
                    q = (32*p-13)//81
                else:
                    q = 43+64*((p-164)//243)
                exigir(q < p and elegido(2*q+1), e)
                y = 81*q+20
                for _ in range(e):
                    y = paso(y)
                exigir(y == 72*p+17, e)
                exigir((3*y+1)//4 == (2*x-1)//3, e)
                exigir(p % 27 != 12 or e == 1, e)
                exigir(p % 81 not in (8, 14) or e <= 2, e)
            else:
                exigir(M*(2**(h+1)-p) <= p, H)
                exigir((x+1) % 2**(H+2) == 0, H)
            print(linea, file=archivo, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--altura', type=int, required=True)
    parser.add_argument('--adicional', type=int, required=True)
    parser.add_argument('--aislar', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    parser.add_argument('--origenes', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.aislar >= 0 and args.adicional >= 0, args)
    with args.origenes.open('w') as archivo:
        controlar(args.altura, args.adicional, args.aislar, args.semilla, args.intentos, archivo)
