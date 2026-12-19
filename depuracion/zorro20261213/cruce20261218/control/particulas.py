"""Controles finitos del lector común, la espera y los bloques por capas."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def exigir(condicion, dato):
    if not condicion:
        raise ArithmeticError(dato)


def dos(x):
    return (abs(x) & -abs(x)).bit_length()-1 if x else 0


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def levanta(p, u):
    a, b = p
    return 3**a*u+b


def hijo(p, bit):
    y = levanta(p, bit)
    return p[0]+y % 2, T(y)


def mide(p, r, k):
    x = levanta(p, r)
    y = levanta(p, r+2**k)
    a = p[0]
    for _ in range(k):
        a += x % 2
        x = T(x)
        y = T(y)
    exigir(y-x == 3**a, (p, r, k))
    return a, x


def niveles(p, q):
    (i, x), (j, y) = sorted((p, q))
    k = j-i
    return k, y-3**k*x


def credito(k, z):
    if k == 0:
        return 0
    e = dos(3**k-1)
    return e+1 if z % 2**e == 0 else dos(z)


def localiza(i, p, q):
    k, z = niveles(p, q)
    precio = 4+dos(i)
    if i == k:
        return precio-credito(k, z)
    return 2*(precio+1)*max(0, k-i)


def hueco(a, z):
    if z % 8:
        return dos(z)
    return 4 if a % 16 == 9 else (3 if z % 16 else 5)


def cuatro(a, z):
    """Expandir por multiplicidades los nodos que aún tienen desplazamiento par."""
    vivos = Counter({z: 1})
    suma = 0
    for nivel in range(5):
        siguen = Counter()
        for u, peso in vivos.items():
            if u % 2:
                valor = hueco(a, (u-a)//2) + hueco(9*a, (3*u+1)//2)
                suma += valor*peso*2**(4-nivel)
            elif nivel == 4:
                suma += 10*peso
            else:
                siguen[u//2] += peso
                siguen[(3*u+1-3*a)//2] += peso
        vivos = siguen
    return suma


def tabla():
    maximo = 0
    repeticiones = 0
    for a in range(1, 1024, 8):
        for z in range(1, 1024, 2):
            total = cuatro(a, (z-3*a)//2) + cuatro(9*a, (3*z+1)//2)
            exigir(total <= 150, (a, z, total))
            if total > maximo:
                maximo = total
                repeticiones = 0
            repeticiones += total == maximo
    print("Cuatro esperas, casillas, máximo y multiplicidad", 128*512, maximo, repeticiones)


def reserva(n):
    # Suma de v2(j) al descontar la primera unidad en los pares ≤ i.
    # La fórmula de Legendre da v2(factorial(i//2)).
    return sum(2*i+2-4*(i//2-(i//2).bit_count()) for i in range(n))


@lru_cache(None)
def precios(k, z):
    h = credito(k, z)
    j = k//2
    if k % 2 == 0:
        return 32*(2+h+reserva(j)-max(0, dos(j)-1)), 3
    return 2+32*h+16*(reserva(j)+reserva(j+1))+cuatro(3**(k-1), z), 4-2*h


def area(p, q, r):
    a = q[0]-p[0]
    b = r[0]-q[0]
    e = precios(*niveles(p, q))[0] + precios(*niveles(q, r))[0]
    return 564*a*b+3*e+94*precios(*niveles(p, r))[1]


def deriva(n, ancho):
    estados = list(product(range(n+1), range(ancho)))
    pares = estrictas = empates = 0
    for p, q in combinations(estados, 2):
        g = q[0]-p[0]
        pares += 1
        for i in range(1, n+2):
            antes = localiza(i, p, q)+int(i == g)
            despues = sum(localiza(i, hijo(p, b), hijo(q, b)) for b in (0, 1))
            exigir(2*antes <= despues, (p, q, i))
    for p, q, r in combinations(estados, 3):
        a = area(p, q, r)
        exigir(a >= 0, (p, q, r))
        siguientes = []
        for b in (0, 1):
            hijos = [hijo(w, b) for w in (p, q, r)]
            if p[0] < q[0] < r[0]:
                siguientes.append(area(*hijos))
            else:
                siguientes.append(area(*sorted(hijos)))
        if p[0] < q[0] < r[0]:
            exigir(sum(siguientes)+8 <= 2*a, (p, q, r))
            estrictas += 1
        else:
            exigir(max(siguientes) <= a+6100*(r[0]-p[0]+1), (p, q, r))
            empates += 1
    print("Pares, ternas en orden estricto, ternas con empates", pares, estrictas, empates)


def palabras(n, tope):
    iniciales = list(product(range(n+1), range(2**n)))
    control = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (3, 10)]
    puntos = list(dict.fromkeys(iniciales+control))
    ternas = [(0, 1, 2), (0, 1, 3), (0, 4, 5)]
    pares = list(combinations(range(len(control)), 2))
    vivos = {0: {p: p for p in puntos}}
    print("k,periodo,vecinos_mas_1,abanico_mas_1,abanico_mas_2,par01,terna012,terna013,terna045")
    for k in range(tope+1):
        c = Counter()
        for r, sitio in vivos.items():
            for p in puntos:
                exigir(mide(p, r, k) == sitio[p], (p, r, k))
            a = {sitio[p] for p in iniciales}
            v = {sitio[0, i] for i in range(2**n)}
            if k == n:
                exigir({p[0] for p in v} == set(range(n+1)), (k, n, r))
            c["v"] += len(v) > 1
            c["a"] += len(a) > 1
            c["t"] += len(a) > 2
            for t in ternas:
                c[t] += len({sitio[control[i]] for i in t}) == 3
            for i, j in pares:
                c[i, j] += sitio[control[i]] != sitio[control[j]]
        total = 2**k
        for i, j in pares:
            g = max(1, abs(control[i][0]-control[j][0]))
            exigir(c[i, j]**2*(g*g+3*k) >= (g*total)**2, (i, j, k))
        exigir(c["v"]**2*(n*n+3*max(k-n, 0)) >= (n*total)**2, (n, k))
        print(k, total, c["v"], c["a"], c["t"], c[0, 1], *(c[t] for t in ternas), sep=",")
        if k < tope:
            vivos = {r+b*total: {p: hijo(v, b) for p, v in sitio.items()}
                     for r, sitio in vivos.items() for b in (0, 1)}


def capas(hasta, largo):
    revisados = salidas = 0
    for d in range(hasta+1):
        for l in range(1, largo+1):
            bordes = set()
            for a in range(d+1):
                for b, bit in product(range(l*3**a), (0, 1)):
                    revisados += 1
                    i, j = hijo((a, b), bit)
                    if i <= d and j < l*3**i:
                        continue
                    exigir(i == d+1 and j % 3 == 2, (d, l, a, b, bit))
                    bordes.add(j//3)
                    salidas += 1
            esperados = {j for j in range(l*3**d) if 2*j+1 < (l+1)*3**d}
            exigir(bordes == esperados, (d, l))
    print("Hijos de bloques, salidas hacia la capa superior", revisados, salidas)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--niveles", type=int, required=True)
    p.add_argument("--ancho", type=int, required=True)
    p.add_argument("--vecinos-bits", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    op = p.parse_args()
    if min(op.niveles, op.ancho, op.vecinos_bits, op.hasta) < 1:
        p.error("Los parámetros deben ser positivos")
    tabla()
    deriva(op.niveles, op.ancho)
    capas(op.niveles, op.ancho)
    palabras(op.vecinos_bits, op.hasta)
