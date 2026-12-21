"""Mismos intervalos mediante productos enteros y barrido de extremos."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import reader
from pathlib import Path


def superior(u, d):
    q, resto = divmod(u, d)
    return q + int(resto != 0)


def formar(entradas, premios, B, num, den, detalle):
    cortes = defaultdict(Counter)
    print("padre,corte,colax10a15")
    q = 3**B << 16
    primero = 0
    while (1 << primero) < q:
        primero += 1
    assert len(entradas) == len(premios) == 6800
    for (r, t), (a, Y, R, P, S) in zip(entradas, premios):
        assert a == r+589824*t
        x = a
        base = 1
        for _ in range(16):
            if x & 1:
                base *= 3
                x = 3*x+1
            x //= 2
        assert x == Y
        L = primero
        while True:
            coste = (3*P*R+(Y+1)*(S*R+(L+1)*P)) << 16
            u = (coste*q << L)+4*base*P*R*q*q
            d = 3*base*P*R << (2*L)
            if u*den < d*num:
                print(r, L, superior(u*10**15, d), sep=",")
                break
            minimo = 3*P*R*Y-(Y+1)*(S*R+L*P)
            inicio = max(a, superior(minimo << (L+16), 3*base*P*R*q))
            fin = superior((Y+1) << (L+16), base*q)
            print(L, inicio, fin, r, file=detalle)
            if inicio < fin:
                cortes[L][inicio] += 1
                cortes[L][fin] -= 1
            L += 1
    return cortes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--costes", type=Path, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    parser.add_argument("--tolerancia", required=True)
    parser.add_argument("--salida", type=Path, required=True)
    parser.add_argument("--detalle", type=Path, required=True)
    op = parser.parse_args()
    num, den = map(int, op.tolerancia.split("/"))
    assert 0 < num < den and op.reserva >= 2
    with op.tabla.open(encoding="utf-8") as f:
        entradas = [list(map(int, fila[:2])) for fila in list(reader(f))[1:]]
    with op.costes.open(encoding="utf-8") as f:
        premios = [list(map(int, fila)) for fila in list(reader(f))[1:]]
    with op.detalle.open("w", encoding="utf-8") as datos:
        cortes = formar(entradas, premios, op.reserva, num, den, datos)
    with op.salida.open("w", encoding="utf-8") as datos:
        for L in sorted(cortes):
            k = 0
            for x, d in sorted(cortes[L].items()):
                if k == 0:
                    primero = x
                k += d
                assert k >= 0
                if k == 0:
                    print(L, primero, x, file=datos)
            assert k == 0


if __name__ == "__main__":
    main()
