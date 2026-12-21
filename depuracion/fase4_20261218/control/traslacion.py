"""Árbol de t de menor a mayor bit. Sólo marca encuentros de igual pendiente."""
from argparse import ArgumentParser
from collections import Counter


def avanzar(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def tabla(bits):
    cuenta = Counter()
    primero = {}
    espera = [(0, 0, 574085, 1594323, 1722262, 4782969)]
    while espera:
        i, t, x, a, y, b = espera.pop()
        if x == y and a == b:
            assert i >= 3
            cuenta[t%8, i] += 2**(bits-i)
            primero.setdefault((t%8, i), (t, x))
        elif i < bits:
            for z in (1, 0):
                u = x+a*z
                v = y+b*z
                espera.append((i+1, t+(z << i), avanzar(u), a*(1+2*(u%2)),
                               avanzar(v), b*(1+2*(v%2))))
    print("bits", bits, "total", 2**bits, "encuentros", sum(cuenta.values()))
    for r in range(8):
        fechas = [k for k in range(3, bits+1) if cuenta[r, k]]
        print("t % 8", r, "enlaces", sum(cuenta[r, k] for k in fechas),
              "de", 2**(bits-3), "primeras", fechas[:3],
              "ejemplo", primero[r, fechas[0]] if fechas else "-")
    for i in range(3, bits+1):
        print("j", 16+i, "por resto", *(cuenta[t, i] for t in range(8)))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    op = p.parse_args()
    if op.bits < 3:
        p.error("Hacen falta tres bits para separar las filas")
    tabla(op.bits)
