"""Términos desde −1 y pesos máximos, por avance y por congruencias."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import comb


def maximos(k):
    tabla = {-1: 0}
    paso = 1
    for _ in range(k):
        nueva = tabla.copy()
        for v, a in tabla.items():
            w = 3*v + paso
            nueva[w] = max(nueva.get(w, -1), a+1)
        tabla = nueva
        paso *= 2
    return tabla


def criticos(k, r):
    # Elegir por la trayectoria real de cada clase, recuperar e y C.
    for semilla in range(2**k):
        valor = semilla
        potencia = 1
        for j in range(1, k+1):
            if valor % 2:
                potencia *= 3
                valor = 3*valor + 1
            valor //= 2
            if potencia < 2**j or potencia > 3**r:
                break
        else:
            if potencia == 3**r:
                yield 2**k*valor - potencia*(semilla+1)


@lru_cache(None)
def inversa(v, d):
    # Recuperar un término posible en d pasos desde su objetivo.
    if d == 0:
        return 0 if v == -1 else -1
    inicio = inversa(v, d-1)
    if (v-2**(d-1)) % 3 == 0:
        anterior = (v-2**(d-1)) // 3
        peso = inversa(anterior, d-1)
        if peso >= 0:
            inicio = max(inicio, peso+1)
    return inicio


def aditivos(y, d, limite):
    # y es una raíz entera legal. La palabra se lee del blanco al origen.
    pila = [(y, 0, 0, 1, 0, 0)]
    n = 0
    cantidades = {}
    while pila:
        z, l, a, g, suma, e = pila.pop()
        if a == d:
            assert Fraction(y, g)-z == Fraction(e, 3**a)
            assert suma == 3*g*Fraction(e, 3**a)
            assert 0 <= e < 3**a * 2**l
            cantidades.setdefault(l, set())
            assert z not in cantidades[l]
            cantidades[l].add(z)
            n += 1
            continue
        if l < limite:
            pila.append((2*z, l+1, a, Fraction(g, 2), suma, 2*e))
        if z % 3 == 2:
            gg = Fraction(3*g, 2)
            pila.append(((2*z-1)//3, l, a+1, gg, suma+gg, 2*e+3**a))
    for l, valores in cantidades.items():
        assert len(valores) <= 2**l
    return n


def recuento(k):
    r = 0
    while 3**r < 2**k:
        r += 1
    tabla = maximos(k)
    cambios = 0
    origen = set()
    elegidos = set()
    for v in criticos(k, r):
        assert v not in origen and v % 3 != 0
        origen.add(v)
        c = (v * (-1)**k) % 3
        lado = 3*v + c*2**k
        assert lado % 3 != 0
        assert inversa(v, k) == tabla[v]
        assert inversa(lado, k) == tabla.get(lado, -1)
        b = max(tabla[v], tabla.get(lado, -1)-1)
        assert b >= r
        elegido = v if b == tabla[v] else lado
        if elegido != v:
            cambios += 1
        assert tabla[elegido] == b + (elegido != v)
        elegidos.add(elegido)
    assert len(origen) <= 3*len(elegidos)
    inversa.cache_clear()
    return k, r, len(tabla), len(origen), cambios, len(elegidos)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--desde", required=True, type=int)
    p.add_argument("--hasta", required=True, type=int)
    p.add_argument("--pares", required=True, type=int)
    p.add_argument("--impares", required=True, type=int)
    args = p.parse_args()
    assert 1 <= args.desde <= args.hasta
    assert args.pares >= 0 and args.impares >= 1
    print("k peso términos puentes relevos palabras_distintas")
    for k in range(args.desde, args.hasta+1):
        print(*recuento(k))
    print("Raíces ternarias palabras detenidas")
    for r in range(1, args.impares+1):
        cantidad = sum(aditivos(y, r, args.pares) for y in range(1, 3**r+1))
        # Cada palabra hasta su último impar tiene un único resto.
        assert cantidad == comb(r+args.pares, r)
        print(3**r, cantidad)
