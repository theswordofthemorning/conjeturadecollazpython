"""Cotejo de la sustitución de bits en dos progresiones de pendiente impar."""
from argparse import ArgumentParser
from itertools import accumulate


def bits(x, n):
    palabra = []
    for _ in range(n):
        palabra.append(x % 2)
        x = (3*x+1)//2 if x % 2 else x//2
    return tuple(palabra)


def acumulada(palabra):
    return tuple(accumulate(palabra, initial=0))


def injertar(x, y, g):
    traza = [g+u-v for u, v in zip(acumulada(x), acumulada(y))]
    if 0 not in traza:
        return None
    final = traza.index(0)
    mayor = max(traza[:final+1])
    inicio = traza.index(mayor)
    return x[:inicio]+y[inicio:final]+x[final:]


def reconstruir(z, g, peso, permutacion):
    # Se recupera el original sin guardar los cortes ni el visitante.
    objetivo = sum(z)-peso
    salida = ()
    h = g
    dentro = False
    for i, b in enumerate(z):
        if h == 0:
            return salida+z[i:]
        if h == objetivo:
            dentro = True
        a = b ^ (permutacion[salida] if dentro else 0)
        h += a-(a ^ permutacion[salida])
        salida += (a,)
    assert h == 0
    return salida


def calcular(n, a, p, b, q, g):
    arbol = {}
    parejas = {}
    for t in range(1 << n):
        x = bits(a+p*t, n)
        y = bits(b+q*t, n)
        for i in range(n):
            condicion = x[i] ^ y[i]
            assert arbol.setdefault(x[:i], condicion) == condicion
        parejas[x] = y
    assert len(parejas) == len(set(parejas.values())) == 1 << n
    assert len(arbol) == (1 << n)-1
    filas = [[0, set()] for _ in range(n+1)]
    for x, y in parejas.items():
        sx = acumulada(x)
        if any(7863*h <= 4961*i for i, h in enumerate(sx) if i):
            continue
        w = sx[-1]
        filas[w][0] += 1
        z = injertar(x, y, g)
        if z is None:
            continue
        assert sum(z) >= w+g
        assert all(t >= s for s, t in zip(sx, acumulada(z)))
        assert reconstruir(z, g, w, arbol) == x
        assert z not in filas[w][1]
        filas[w][1].add(z)
    for w, (nuevas, imagen) in enumerate(filas):
        if nuevas:
            tope = sum(u for u, _ in filas[w+g:])
            assert len(imagen) <= tope
            print(n, a, p, b, q, g, w, nuevas, len(imagen), tope, sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--longitudes", required=True, type=int, nargs="+")
    op = parser.parse_args()
    print("bits,x,p,y,q,g,peso,admitidas,empates,cota")
    for n in op.longitudes:
        for datos in [(1, 1, 2, 1, 1), (3, 3, 1, 1, 1),
                      (432, 81, 61, 9, 2), (233, 2187, 2, 81, 3),
                      (63, 189, 241, 35, 2)]:
            calcular(n, *datos)


if __name__ == "__main__":
    main()
