"""Levantar el primer x de cada casilla y preparar el control por avance."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def paso(x):
    return ((3*x+1) if x % 2 else x)//2


def entrada(fila, rutas):
    m, bits, r = (int(fila[k]) for k in ("m", "bits", "r"))
    d = 197+rutas[m]
    assert bits < 2**(388-d) and bits.bit_count() == 49
    aux = m
    for j in range(388-d, 388):
        bits += (aux % 2) << j
        aux = (aux//2 if aux % 2 == 0 else (3*aux-1)//2)
    assert aux == 2 and bits.bit_count() == 246
    x, v, cambio = 0, 0, 1
    for i in range(388):
        b = (bits >> i) % 2
        if b != v % 2:
            x += 2**i
            v += cambio
        v = paso(v)
        cambio *= 3**b
    assert x % 65536 == r % 65536
    x += 2**388*((r-x)*pow(2**388, -1, 9) % 9)
    assert x % 589824 == r
    v = x
    for _ in range(388):
        v = paso(v)
        assert v > x
    assert v+2 < 4*x and (v+2) % 3**197 == 0
    return x, v, r


def preparar(datos, rutas):
    for fila in datos:
        x, v, r = entrada(fila, rutas)
        print(r)
        for d in range(375, 403):
            for w in range(238, min(248, d-137)+1):
                gana = 3**w * 2**388 >= 3**246 * 2**d
                if w < 248 and not gana:
                    continue
                n = (v+2)*2**d
                tope = (n-1)//3**w
                tope -= 1-tope % 2
                assert tope > 0 and (tope+2)*3**w >= n > tope*3**w
                l = 2**(d-w-137)+2**(d+1)*3**246//(2**388*3**w)+3
                inicio = 0
                if (d, w) == (388, 246):
                    inicio = max(0, tope-x+1)
                    inicio += inicio % 2
                z = 0 if gana else tope-(x-r)//9*2**(d-388)
                a = tope % 2**120
                print(d, w, int(gana), l, inicio, z, a >> 64, a % 2**64)
        print(0)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--marcas", type=Path, required=True)
    p.add_argument("--casillas", type=Path, required=True)
    op = p.parse_args()
    with op.marcas.open() as f:
        rutas = {int(i["m"]): int(i["pares"]) for i in DictReader(f)}
    with op.casillas.open() as f:
        preparar(DictReader(f), rutas)


if __name__ == "__main__":
    main()
