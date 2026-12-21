"""Control del recuento con dos ciclos, dos fugas y una rama que pierde.

Modelo artificial. El reloj inverso permite cualquier longitud hasta d,
incluida la vacía, para no exigir que el mapa sea sobreyectivo.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import prod


def paso(x):
    destinos = [0, 2, 1, 4, 5, 3, 7, 3, 10, 12]
    factores = [0, F(4, 3), 1, F(7, 6), 1, F(9, 8), 2, 2, F(5, 4), F(7, 5)]
    if x < 10:
        return destinos[x], F(factores[x])
    return x+2, F((x+2)**2, x*(x+4))


def producto(d):
    # El arco que comienza en 9 gana al que comienza en 8.
    ciclos = F(4, 3)*F(21, 16)
    pares = F(7, 5)*F(14, 12)*F(2*d+12, 2*d+14)
    impares = F(13, 11)*F(2*d+13, 2*d+15)
    return ciclos*pares*impares


def ejecutar():
    p = ArgumentParser()
    p.add_argument("--horizonte", type=int, required=True)
    a = p.parse_args()
    assert a.horizonte >= 192
    limite = 4*a.horizonte+13
    bordes = [F(1, 10), F(2, 13), F(1, 5), F(1, 2)]
    destinos = [paso(x) for x in range(1, limite+1)]
    fila = [F(1)]*(limite+1)
    previos = [0]*len(bordes)
    meta = F(4, 3)*F(21, 16)*F(49, 30)*F(13, 11)
    print("d,producto,limite,incremento_1_10,incremento_2_13,incremento_1_5,incremento_1_2")
    for d in range(a.horizonte+1):
        nueva = [F(1)]*(limite+1)
        for x, (y, g) in enumerate(destinos, 1):
            if y <= limite:
                nueva[y] = max(nueva[y], fila[x]*g)
        v = prod(nueva[y]/fila[y] for y in range(1, 4*d+14))
        if d >= 6:
            assert v == producto(d) < meta
        cantidades = [sum(z*(1-t) > 1 for z in nueva) for t in bordes]
        cambios = [x-y for x, y in zip(cantidades, previos)]
        if d >= 96:
            # Para x=17 se exige 17+2*(d+1)>340. El salto se da en 161.
            assert cambios == [2+int(d == 161), 1, 1, 0]
        if d < 8 or d in (160, 161, 162) or d & (d-1) == 0 or d == a.horizonte:
            print(d, v, meta, *cambios, sep=",")
        fila, previos = nueva, cantidades


if __name__ == "__main__":
    ejecutar()
