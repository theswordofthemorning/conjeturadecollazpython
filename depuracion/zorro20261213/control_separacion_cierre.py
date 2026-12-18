"""Contrastar por enteros la separación de intervalos con un mismo inicio."""
import argparse
from collections import defaultdict
from fractions import Fraction

from control_regreso_total import exigir, paso


def distancia(x, m):
    y = x % m
    return min(y, m-y)


def minimo(a, m, limite):
    # Mínimo de la distancia de v*a a mZ, 1 ≤ v ≤ limite.
    x, y, u, v = m, a % m, 0, 1
    while y and v <= limite:
        q, r = divmod(x, y)
        x, y, u, v = y, r, v, u+q*v
    return y if v <= limite else x


def probar_minimo():
    for m in range(2, 71):
        for a in range(m):
            mejor = m
            for v in range(1, m+1):
                mejor = min(mejor, distancia(a*v, m))
                exigir(minimo(a, m, v) == mejor, (a, m, v))
    print("distancias hasta módulo 70 verificadas")


def mascara(c):
    largo = c-12
    grupos = defaultdict(list)
    for codigo in range(2**largo):
        b = w = 0
        for i in range(largo):
            if (codigo >> i) & 1:
                w += 1
                b = 3*b+2**i
        if b <= 2**c and (2*w-largo)**2 <= 4*largo:
            grupos[w].append(b)
    w = max(grupos, key=lambda j: len(grupos[j]))
    lista = grupos[w]
    exigir(len(set(lista)) == len(lista) and 36*largo*len(lista)**2 >= 4**largo, c)
    return w, lista


def buscar(c, k, w, d):
    m, D = 2**(k+c+4), 2**(c+4)
    z = pow(3**w*d, -1, m)
    for j in range(7*k//10+1):
        gap = minimo(z, m, 2**c)
        # Si algún v ≤ U cumple ||v*x|| ≤ 1/(8U), la fracción
        # correspondiente es la más cercana con denominador ≤ U,
        # pues una distinta se separa de ella al menos 1/(v*U).
        x = Fraction(z, m)
        mejor = x.limit_denominator(2**c)
        exigir((gap*D <= 2*m) == (abs(x-mejor)*mejor.denominator*D <= 2), (c, j))
        if c <= 16 and (j == 0 or gap*D > 2*m):
            exigir(gap == min(distancia(z*v, m) for v in range(1, 2**c+1)), (c, j, gap))
        if gap*D > 2*m:
            return w+j
        z = (2*z*pow(3, -1, m)) % m
    raise ArithmeticError((c, k, d))


def bloques(c, k, w, lista, inicio, d, s, j):
    m, r = 2**(k+c+4), 4*k//5
    resto = m//2**r
    n = 2**(k-r)
    l = c-12
    vp = pow(d, -1, 2**r)
    u = pow(d*3**j, -1, resto)
    posiciones = []
    for punto in lista:
        # s-w impares, palabra variable, j-s impares y los pares restantes.
        b = 3**w*(3**(s-w)-2**(s-w))+2**(s-w)*punto
        b = 3**(j-s)*b+2**(s-w+l)*(3**(j-s)-2**(j-s))
        a = (-pow(3**j, -1, 2**r)*b-inicio)*vp % 2**r
        x = inicio+d*a
        y = (3**j*x+b)//2**r
        exigir(2**r*y == 3**j*x+b, (s, j, punto))
        # Otra lectura por paridades ordinarias desde el origen real.
        peso = 0
        for _ in range(r):
            peso += x % 2
            x = paso(x)
        exigir(x == y and peso == j, (c, k, punto, a, x, y, peso))
        posiciones.append(u*y % resto)
    posiciones.sort()
    dist = min(b-a for a, b in zip(posiciones, posiciones[1:]+[posiciones[0]+resto]))
    exigir(dist >= n, (c, k, s, j, dist, n))
    return dist//n


def medir(c):
    k = 20*(c+2)
    w, lista = mascara(c)
    m = 2**(k+c+4)
    for nombre, d in [('unidad', 1), ('negativo', m-1), ('potencia', pow(3, 7*k//10, m)),
                      ('inversa', pow(3, -3*k//5, m)), ('mixto', 2**(k//3)+27)]:
        s = buscar(c, k, w, d)
        menor = min(bloques(c, k, w, lista, b, d, s, s+j)
                    for j in (0, k//20-1) for b in (1, 81*2**k+20))
        print(c, k, nombre, w, len(lista), s, menor, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--excesos', nargs='+', type=int, required=True)
    args = parser.parse_args()
    exigir(min(args.excesos) >= 13, args)
    probar_minimo()
    for c in args.excesos:
        medir(c)
