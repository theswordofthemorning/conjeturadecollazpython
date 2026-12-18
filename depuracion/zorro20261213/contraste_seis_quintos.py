"""Leer índices explícitos por el reloj de pares, sin la construcción modular."""
import argparse
from pathlib import Path

from control_primer_codigo import marca
from control_regreso_total import exigir
from reloj_terminales import recorrido


def leer(archivo):
    vistos = set()
    for fila in archivo.read_text().splitlines():
        a, b, i, j, d, valor = fila.split()
        h, c, extra = int(a), int(b), int(d)
        p = int(valor, 16)
        exigir(p not in vistos and p.bit_length() == h+1 and p % 8 == 3, (h, c))
        vistos.add(p)
        x = 81*p+20
        H = 6*h//5+c
        cuentas = []
        for t in sorted({6*h//5, H, H+extra}):
            lista, _, _ = recorrido(x, t)
            exigir(lista[0] == 54*p+13 and min(map(marca, lista)) == 2*p+1, (h, c, t))
            cuentas.append((t, len(lista)))
        print('pares', h, c, i, j, cuentas, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--origenes', type=Path, required=True)
    leer(parser.parse_args().origenes)
