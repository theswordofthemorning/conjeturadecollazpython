"""Tabla de redondeos para la recursión de ganancias inversas."""
from argparse import ArgumentParser


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ("tritos", "corte", "unidad", "pares"):
        parser.add_argument("--"+nombre, type=int, required=True)
    op = parser.parse_args()
    assert 3 <= op.tritos <= 10 and 1 < op.pares <= op.corte <= 1024
    assert 1 <= op.unidad <= 10**13
    print(op.tritos, op.corte, op.unidad, op.pares)
    for d in range(op.corte, -1, -1):
        p = d+1
        while 3**(p-1) > 2**d:
            p -= 1
        assert 3**p > 2**d >= 3**(p-1)
        print(d, p)
        for j in range(-1, p+1):
            a = op.unidad*4**d*9
            b = 9**(j+1)
            print(min(a//b, op.unidad*3**op.tritos),
                  min(-(-a//b), op.unidad*3**op.tritos))


if __name__ == "__main__":
    main()
