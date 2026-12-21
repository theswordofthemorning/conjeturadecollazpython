"""Compara dos copias y sus salidas con el mismo t, T incluso tras 1."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from escena import prefijo


def comprobar(cantidad):
    unos = [0]*3
    for t in range(cantidad):
        n = 212383+589824*t
        mayor = prefijo(n, 17)
        menor = prefijo(n-1, 17)
        q = 175+486*t
        assert mayor[3]+5 == 4096*q
        assert menor[7]+1 == 256*3*q
        assert q%2 == 1
        assert mayor[15] == 6561*q-5
        assert menor[15] == 19683*q-1
        assert menor[15] == 3*mayor[15]+14
        assert menor[16] == 3*mayor[16]+7
        if mayor[16]%2:
            assert menor[17] == mayor[17]+3
        else:
            assert menor[17] == 9*mayor[17]+11
        unos[0] += mayor[16]%2
        unos[1] += menor[16]%2
        unos[2] += mayor[17] == menor[17]
    print("pares", cantidad, "t inicial 0")
    print("dos salidas en 15 y cociente triple", cantidad)
    print("impares en 16, por orden n y n-1", *unos[:2])
    print("diferencia 3 en 17", unos[0], "otra pendiente", unos[1])
    print("coincidencias en 17", unos[2])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cantidad", type=int, required=True)
    op = p.parse_args()
    if op.cantidad < 1:
        p.error("La cantidad debe ser positiva")
    comprobar(op.cantidad)
