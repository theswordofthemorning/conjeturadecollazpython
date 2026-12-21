"""Acoplamiento simultáneo del peso y del numerador. Verificación por dos vías."""
from argparse import ArgumentParser


def rama(n, k):
    y = n
    w = 0
    for _ in range(k):
        w += y%2
        y = y//2 if y%2 == 0 else (3*y+1)//2
    return w, y


def letras(r, a, k):
    # Coeficientes del mapa afín para la variable z+a. El término libre
    # se actualiza por composición, sin usar el valor de la imagen final.
    w = mascara = 0
    constante = a
    for i in range(k):
        bit = ((constante+3**w*r) >> i) & 1
        if bit:
            constante = 3*constante+(1<<i)
            w += 1
            mascara += 1<<i
    return w, constante, mascara


def comprobar(k, a, b):
    assert 1 <= k <= 24 and 0 <= a < b
    largo = 1<<k
    vistos = [bytearray(largo), bytearray(largo)]
    distinto = otro = 0
    for r in range(largo):
        pares = []
        for m, u in enumerate((a,b)):
            w, y = rama(r+u, k)
            v, c, letras_u = letras(r, u, k)
            assert (v, c) == (w, largo*y-3**w*r)
            assert vistos[m][letras_u] == 0
            vistos[m][letras_u] = 1
            pares.append((w, y))
        distinto += pares[0] != pares[1]
        otro += pares[0][1] == pares[1][1] and pares[0][0] != pares[1][0]
    return largo-distinto, otro, largo


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pasos", type=int, nargs="+", required=True)
    p.add_argument("--inicio", type=int, required=True)
    p.add_argument("--traslaciones", type=int, nargs="+", required=True)
    op = p.parse_args()
    print("k,a,b,fusion_de_mapas,solo_igual_valor,total")
    for b in op.traslaciones:
        for k in op.pasos:
            print(k, op.inicio, b, *comprobar(k, op.inicio, b), sep=",")
