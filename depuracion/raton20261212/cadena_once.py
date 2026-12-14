"""Cadena de 65 pasos. Comprobación independiente por órbitas y congruencias."""

import argparse

A = 28466676220907949017
B = 38603880161019993
P = 2**65
Q = 3**35
D = P-Q
C = Q*A-P*B


def camino(x, pasos):
    valores = [x]
    for _ in range(pasos):
        x = (3*x+1)//2 if x & 1 else x//2
        valores.append(x)
    return valores


def columna(x):
    return [(9**j*(4*x+1)-1)//4 for j in range(8)]


def altura(k):
    n = D*k+C
    return ((n & -n).bit_length()-1)//65


def indices(k):
    lista = [k]
    while k % P == A:
        r = B+Q*(k//P)
        assert 737*(15*r+11) < 15*k+11 < 738*(15*r+11)
        k = r
        lista.append(k)
    return lista


def clase(d):
    # Residuo positivo mínimo obtenido directamente de Dk+C.
    modulo = P**d
    k = (-C*pow(D, -1, modulo)) % modulo
    assert altura(k) >= d and altura(k+modulo) >= d
    assert altura(k-1) == altura(k+1) == 0
    vueltas = indices(k)
    assert len(vueltas) >= d+1
    return k, vueltas[d]


def construir(d, q):
    k, u = clase(d)
    # Fijar los bits del último par para una espera adicional de q pasos.
    l, resto = divmod(q-3, 2)
    modulo = 2**q
    unidad = (1 if resto else 3)*pow(3**l, -1, 16 if resto else 8)
    v = ((4**l*unidad+1-(15*u+10))*pow(15*Q**d, -1, modulo)) % modulo
    return k+P**d*v


def verificar(d, q, limite):
    k = construir(d, q)
    serie = indices(k)
    assert len(serie)-1 == altura(k) == d
    for i, r in enumerate(serie[:-1]):
        x, y = 15*r+11, 15*serie[i+1]+11
        mitad = camino(15*(r//2)+11, 64)
        assert mitad[-1] == y and sum(m % 2 for m in mitad[:-1]) == 35
        for j, n in enumerate(columna(x)+[x-1]):
            rama = camino(n, 65)
            assert rama[-1] == y-int(j == 0)
            assert sum(m % 2 for m in rama[:-1]) == (35-2*j if j < 8 else 35)
    z = 15*serie[-1]+10
    izq, der = camino(z, q), camino(z+1, q)
    final = izq[-1]
    assert final == der[-1] > 2 and izq[-2] != der[-2]
    # Intersección de rutas iniciales, incluso para relojes distintos.
    h = 65*d+q
    x = 15*k+11
    origen = camino(x, h)
    assert origen[-1] == final
    anteriores = set(origen[:-1])
    for n in columna(x)[1:]:
        ruta = camino(n, h)
        assert ruta[-1] == final and final not in ruta[:-1]
        assert anteriores.isdisjoint(ruta)
    n = final
    for pasos in range(limite+1):
        if n == 1:
            return k.bit_length(), final.bit_length(), pasos
        n = (n >> 1) if not (n & 1) else (3*n+1) >> 1
    raise ValueError(f"Falta verificar la cola para d={d}, q={q}")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--tramos", nargs="+", required=True, type=int)
    opciones.add_argument("--colas", nargs="+", required=True, type=int)
    opciones.add_argument("--limite", required=True, type=int)
    args = opciones.parse_args()
    if min(args.tramos) < 1 or min(args.colas) < 3 or args.limite < 0:
        opciones.error("Se requieren d≥1, q≥3 y límite no negativo")
    assert 0 < A < P and D % 2 and C > 0
    assert altura(0) == altura(A-1) == altura(A+1) == 0
    print("D", D, "C", C, "primer k para dos tramos", clase(2)[0])
    print("tramos, cola, primer encuentro, bits de k, bits de M, pasos de M a 1")
    for d in args.tramos:
        for q in args.colas:
            print(d, q, 65*d+q, *verificar(d, q, args.limite))
