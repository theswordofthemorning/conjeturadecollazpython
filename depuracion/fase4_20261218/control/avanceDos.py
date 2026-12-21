"""Segundo control por avance desde todos los impares que pueden competir."""
from argparse import ArgumentParser


def buscar(impares, exceso):
    mejor = {}
    # Los pasos impares de F nunca reducen. Al llegar a 2 con e pasos
    # pares se partió a lo sumo de 2^(e+1).
    for m in range(3, 2**(exceso+1), 2):
        x, e, k = m, 0, 0
        while x != 2 and e <= exceso and k <= impares:
            if x % 2:
                x = (3*x-1)//2
                k += 1
            else:
                x //= 2
                e += 1
        if x == 2 and e <= exceso and k <= impares:
            if k not in mejor or mejor[k][0] > e:
                mejor[k] = e, m, 1
            elif mejor[k][0] == e:
                mejor[k] = e, mejor[k][1], mejor[k][2]+1
    assert set(mejor) == set(range(1, impares+1))
    for k in sorted(mejor):
        e, m, n = mejor[k]
        yield k, k+e, m, n


def paso(x):
    return x//2 if not x % 2 else (3*x+1)//2


def iterar(x, longitud):
    bits = []
    for _ in range(longitud):
        bits.append(x % 2)
        x = paso(x)
    return x, bits


def evaluar(k, d, m):
    numerador = 3**k
    a = 0
    while numerador.bit_length() <= d+a:
        numerador *= 3
        a += 1
    assert 2**(d+a) <= numerador < 3*2**(d+a-1)
    final, camino = iterar(-m, d)
    assert final == -2 and sum(camino) == k
    palabra = a*[1]+camino+[0]
    z = 0
    for i, b in enumerate(palabra):
        if iterar(z, i)[0] % 2 != b:
            z += 2**i
    for q in (0, 1, 7, 2**79+3):
        v, bits = iterar(z+2**len(palabra)*q, len(palabra))
        assert bits == palabra and (v+1) % 3**k == 0
        y = v
        for _ in range(k):
            assert y % 3 == 2
            y = (2*y-1)//3
        assert iterar(y, k) == (v, [1]*k)
        if q == 0:
            salida = a, z, 2*v, y
        else:
            assert 2*v == salida[2]+2*3**(k+a)*q
            assert y == salida[3]+2**k*3**a*q
    return salida


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--impares", type=int, required=True)
    p.add_argument("--exceso", type=int, required=True)
    op = p.parse_args()
    assert 1 <= op.impares <= 22 and 1 <= op.exceso <= 22
    print("k,d,m,empates,a,Z,V,y")
    for k, d, m, n in buscar(op.impares, op.exceso):
        print(k, d, m, n, *evaluar(k, d, m), sep=",")


if __name__ == "__main__":
    main()
