"""Cotejo de las bandas para los últimos enteros por encima del representante."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def mirar(a, destino, peso):
    ultimo = (65536*(destino+1)-1)//3**peso
    assert 2 < a < destino and a <= ultimo and peso >= 11
    pasos = cima = 0
    impactos = []
    for z in range(a, ultimo+1):
        x = z
        n = 0
        while x > 1:
            pasos += 1
            cima = max(cima, x)
            if x >= destino:
                h = 0
                c = destino+1
                while c <= x:
                    h += 1
                    c *= 3
                if c-x <= 2**h:
                    impactos.append((z, n, h))
            x = x//2 if x % 2 == 0 else (3*x+1)//2
            n += 1
    assert impactos == [(a, 16, 0)]
    return ultimo-a, pasos, cima


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    op = parser.parse_args()
    print("padre,representante,exceso,pasos,cima")
    with op.tabla.open(encoding="utf-8") as tabla:
        for fila in DictReader(tabla):
            r, t, a, x, w = map(int, fila.values())
            assert a == r+589824*t
            print(r, a, *mirar(a, x, w), sep=",")


if __name__ == "__main__":
    main()
