"""Una entrada por padre en la familia de reserva. Atajo T paso a paso."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def pasos(x, corte):
    t = z = 0
    inicial = x
    baja = None
    while x != 1:
        if t == corte:
            cuenta = z
        z += x & 1
        x = (3*x+1) >> 1 if x & 1 else x >> 1
        t += 1
        if x < inicial and baja is None:
            baja = (t, z)
    assert baja is not None and baja[0] > corte
    return cuenta, *baja, t, z


def resolver(tabla, n, b):
    print("padre,peso16,v,bits,bajada,peso_bajada,uno,peso_uno")
    for fila in tabla:
        r, t, a, y, w = map(int, fila.values())
        v = -(y+1)*pow(3, -w-b, 2**n) % (2**n)
        x = a+(3**b*v << 16)
        assert x % 589824 == r and x == r+589824*(t+3**(b-2)*v)
        cuenta, *tiempos = pasos(x, 16+n)
        assert cuenta == w+n
        print(r, w, v, x.bit_length(), *tiempos, sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--bits", type=int, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    op = parser.parse_args()
    assert op.bits > 0 and op.reserva >= 2
    with op.tabla.open(encoding="utf-8") as f:
        resolver(DictReader(f), op.bits, op.reserva)


if __name__ == "__main__":
    main()
