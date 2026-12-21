"""Impares del mapa 3m-1 con menos de E divisiones pares hasta el primer 1."""
from argparse import ArgumentParser


def hijos(r, e, j, limite):
    yield r, e, j
    if r % 3 == 0:
        return
    inicio = 2 if r == 1 else int(r % 3 == 2)
    for k in range(inicio, limite-e, 2):
        m = (2**(k+1)*r+1)//3
        assert m > 1 and m % 2 and 3*m-1 == 2**(k+1)*r
        yield from hijos(m, e+k, j+1, limite)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pares", type=int, required=True)
    op = parser.parse_args()
    assert 1 <= op.pares <= 26
    print("m,e,j")
    anterior = 0
    for m, e, j in sorted(hijos(1, 0, 0, op.pares)):
        assert anterior < m <= 2**e and e < op.pares and j <= 3*e
        print(m, e, j, sep=",")
        anterior = m


if __name__ == "__main__":
    main()
