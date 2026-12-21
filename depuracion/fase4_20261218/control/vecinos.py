"""Confluencia del piloto con n−1 en el mismo tiempo. Sigue tras visitar 1."""
from argparse import ArgumentParser
from collections import Counter


def pasar(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def tanda(bits):
    cuenta, nuevas, reloj = Counter(), Counter(), {}
    casi = Counter()
    for t in range(1 << bits):
        n = 212383+589824*t
        x, y = n, n-1
        b, c, bajo = 0, 0, False
        for j in range(1, 17+bits):
            b += x%2
            c += y%2
            x, y = pasar(x), pasar(y)
            bajo |= x < n
            if j == 16:
                assert y == 3*x+7 and b == 11 and c == 12
            if x == y:
                if b != c:
                    casi[j] += 1
                    continue
                assert 16 < j
                cuenta[j] += 1
                nuevas[j] += not bajo
                if j not in reloj or not bajo and reloj[j][-1]:
                    reloj[j] = t, b, x, bajo
                break
    print("bits", bits, "unidades", 1 << bits, "mismo reloj y peso", sum(cuenta.values()),
          "sin bajar hasta el enlace", sum(nuevas.values()))
    for j in sorted(cuenta):
        print("J", j, cuenta[j], "sin bajar", nuevas[j], "ejemplo t, peso, sitio, bajó", *reloj[j])
    print("igualdades de distinto peso por fecha", sorted(casi.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    op = p.parse_args()
    if op.bits < 1:
        p.error("Elegir precisión positiva")
    tanda(op.bits)
