"""Todas las palabras binarias de longitudes 1 a tope con algún paso impar."""
from argparse import ArgumentParser
from math import gcd


def explorar(tope):
    print("k,expansivas,intermedias,lentas,lentas_con_raiz_mayor_que_1,raices_enteras_3,raices_enteras_5")
    p3 = [3**e for e in range(tope+1)]
    p5 = [5**e for e in range(tope+1)]
    filas = [[0]*6 for _ in range(tope+1)]

    def seguir(k, w, a, b):
        if w:
            d = (1 << k) - p3[w]
            e = (1 << k) - p5[w]
            assert d and e and a>0 and b>0
            fila = filas[k]
            fila[0 if d<0 else 1 if e<0 else 2] += 1
            if e>0:
                assert d//gcd(d,a)>1
                fila[3] += (a>d)
                fila[5] += (b%e == 0)
            if d>0 and a%d == 0:
                fila[4] += 1
                assert (1 << k) <= 4**w < 5**w
                x = a//d
                assert x in (1,2)
        if k < tope:
            seguir(k+1, w, a, b)
            seguir(k+1, w+1, 3*a+(1 << k), 5*b+(1 << k))
    seguir(0, 0, 0, 0)
    for k in range(1, tope+1):
        assert sum(filas[k][:3]) == 2**k-1
        print(k, *filas[k], sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tope", required=True, type=int)
    op = p.parse_args()
    if op.tope <= 0:
        p.error("Se necesita un tope positivo")
    explorar(op.tope)
