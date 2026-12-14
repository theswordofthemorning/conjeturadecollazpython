"""Mínimo e para algún índice de cada fila con racha inicial de u≥3e impares."""

import argparse
from collections import Counter
from functools import lru_cache

from divisiones_filas import avanzar, fila, indice, inverso


def referencias(maximo):
    # Invertir F desde 1. El lazo 1 -> 1 no altera los orígenes.
    niveles = [{1}]
    for b in range(1, maximo+1):
        nuevos = set()
        for m in niveles[-1]:
            valor = 2*m
            nuevos.add(valor)
            while valor % 3 == 1:
                valor = (2*valor+1)//3
                nuevos.add(valor)
        assert nuevos == {B+1 for B in inverso(b, 0, 0)}
        niveles.append(nuevos)
    return niveles


def entradas(p, q, z, niveles):
    for b in range(z+1):
        for m in sorted(niveles[b]):
            for d in range(2*(z-b)+1):
                delta = d+z-b
                if 3**d > 2**delta:
                    break
                if (2**delta*(p+m)-3**d*(p+1)) % q == 0:
                    yield b, m, d


@lru_cache(None)
def colas(i, j, H):
    # Con i≥j, Y+1 = 3^(i−j)(X+1)−H. Con j>i se permutan los sitios.
    if min(i, j) < 0:
        return None
    if i < j or (i == j and H < 0):
        par = colas(j, i, -H)
        return par[::-1] if par else None
    g = i-j
    if H >= 2**i or -H > 3**g*(2**j-1):
        return None
    if H == 0 and g == 0:
        return "E"*i, "E"*j
    for a, b, h in ramas(g, H):
        par = colas(i-(a == "E"), j-(b == "E"), h)
        if par:
            return a+par[0], b+par[1]
    return None


def ramas(g, H):
    if H % 2:
        cambios = [("E", "O", (H-1)//2 if g else 3*(H-1)//2),
                   ("O", "E", (3*H+3**(g+1))//2)]
    else:
        cambios = [("E", "E", (H+3**g-1)//2)]
        if H:
            cambios.append(("O", "O", 3*H//2))
    return cambios


def por_bits(z, limite):
    # Inversión de criterio por clases binarias del parámetro común.
    # En cada nodo los sitios son y+r*v y x+s*v, con r,s impares.
    def buscar(y, x, r, s, i, j):
        if min(i, j) < 0:
            return False
        if 3**i*(x+1) > 3**j*(y+2**i) or 3**j*(y+1) > 3**i*(x+2**j):
            return False
        if y == x and r == s:
            return True
        for bit in (0, 1):
            Y, X = y+bit*r, x+bit*s
            a, b = Y % 2, X % 2
            if a and b and (Y+1)*s == (X+1)*r:
                continue
            if buscar((Y*(1+2*a)+a)//2, (X*(1+2*b)+b)//2,
                      r*(1+2*a), s*(1+2*b), i-1+a, j-1+b):
                return True
        return False

    return buscar(3**z-1, 0, 3**z, 1, limite, limite-z)


def pasos(cadena):
    return tuple(int(c == "O") for c in cadena)


def cola_minima(z, limite):
    for e in range(z, limite+1):
        par = colas(e, e-z, 0)
        assert bool(par) == por_bits(z, e)
        if par:
            w, v = par
            K = len(w)
            assert K == len(v) and w.count("E") == e and v.count("E") == e-z
            assert w[0] == v[0] == "E" and 3**z < 2**e
            c = indice(-1, 3**z, pasos(w))
            assert c % 2
            for D in (c, c+2**K):
                y, a = avanzar(3**z*D-1, K)
                x, b = avanzar(D-1, K)
                assert y == x and a == pasos(w) and b == pasos(v)
            return e, c, K, w, v
    return None


def construir(r, u, z, entrada, cola, parametro):
    p, q = fila(r)
    b, m, d = entrada
    delta = d+z-b
    e, c, K, w, v = cola
    assert u >= 3*e
    # CRT en n, con P+1=2^u n y D=3^(u-z)n.
    resto = (p+1)*pow(2, -u, q) % q
    n = resto + q*((c*pow(3, z-u, 2**K)-resto)*pow(q, -1, 2**K) % 2**K)
    n += q*2**K*parametro
    P = 2**u*n-1
    A = 3**d*2**(u-delta)*n-m
    k, rk = divmod(P-p, q)
    l, rl = divmod(A-p, q)
    assert n % 2 and rk == rl == 0 and 0 <= l < k
    y, a = avanzar(r+96*k, 5+u+K)
    x, a2 = avanzar(r+96*l, 5+u-delta+K)
    assert y == x and a[5:] == (1,)*u+pasos(w) and a2[-K:] == pasos(v)
    assert sum(a[5:])-sum(a2[5:]) == d and a2[5:-K].count(0) == b
    return k, l, y


@lru_cache(None)
def comprimidos(i, j, H):
    """Cuenta rutas que llegan, suprimiendo los bucles OO en H=0."""
    if colas(i, j, H) is None:
        return 0, ()
    if i < j or (i == j and H < 0):
        return comprimidos(j, i, -H)
    if i == j and H == 0:
        assert i == 0
        return 1, ()
    cantidad = 0
    bucles = []
    for a, b, h in ramas(i-j, H):
        n, sitios = comprimidos(i-(a == "E"), j-(b == "E"), h)
        cantidad += n
        if n:
            if H == 0:
                bucles.append(0)
            bucles.extend(t+1 for t in sitios)
    return cantidad, tuple(bucles)


def veintisiete():
    niveles = referencias(11)
    candidatos = []
    for z in range(1, 12):
        if colas(18, 18-z, 0):
            candidatos.extend((z, *opcion) for opcion in entradas(71, 243, z, niveles))
    assert candidatos == [(9, 6, 64, 1)]
    assert comprimidos(18, 9, 0) == (1, (0, 19))
    w, v = colas(18, 9, 0)
    assert w[19:] == "EO" and v[19:] == "EE"
    assert indice(-1, 3**9, pasos(w[:19])) == 518351
    ensayos = 0
    for a in range(26):
        for resto in (1, 3):
            modulo = 2**(a+2)
            t = (2**a*resto-175142)*pow(3, -11, modulo) % modulo
            D = 518351+2**19*t
            L = 175142+3**11*t
            Y, mayor = avanzar(3**9*D-1, 19)
            X, menor = avanzar(D-1, 19)
            assert (Y+1, X+1) == (L, 3*L)
            assert (mayor, menor) == (pasos(w[:19]), pasos(v[:19]))
            hay = 3**a*resto % 4 == 3
            assert (avanzar(Y, a+2)[0] == avanzar(X, a+2)[0]) == hay
            for u in (54, 55, 127):
                modulo_n = 2**(21+a)
                r = 72*pow(2, -u, 243) % 243
                n = r+243*((D*pow(3, 9-u, modulo_n)-r)*pow(243, -1, modulo_n) % modulo_n)
                k = (2**u*n-72)//243
                l = (3*k-8)//16
                assert 0 <= l < k and 16*l+8 == 3*k
                y, w1 = avanzar(27+96*k, 5+u+21+a)
                x, v1 = avanzar(27+96*l, 5+u+17+a)
                assert (x == y) == hay
                if hay:
                    assert w1[5:].count(0) == 18 and v1[5:].count(0) == 15
                    assert sum(w1[5:])-sum(v1[5:]) == 1
                ensayos += 1
    print("Fila 27, e=18: (z,b,m,d) único", candidatos[0])
    print("Una ruta comprimida, bucles en 0 y 19,", ensayos, "pruebas de ambos desenlaces.")


def comprobar(limite):
    assert 2 <= limite <= 21
    maximo = 0
    while 3**(maximo+1) < 2**limite:
        maximo += 1
    niveles = referencias(maximo)
    pendientes = set(range(1, 97))
    soluciones = {}
    print("z  e  c  K  palabra mayor / visitante, para D ≡ c mod 2^K")
    for z in range(1, maximo+1):
        resultado = cola_minima(z, limite)
        if not resultado:
            print(z, "sin cola hasta", limite)
            continue
        e, c, K, w, v = resultado
        print(z, e, c, K, w, v)
        for r in range(1, 97):
            entrada = next(entradas(*fila(r), z, niveles), None)
            if entrada is not None and (r in pendientes or e < soluciones[r][0]):
                soluciones[r] = e, z, entrada, resultado
                pendientes.discard(r)
    print("Cuenta por e:", sorted(Counter(v[0] for v in soluciones.values()).items()))
    print(" r   e   z   b    m   d  delta   k, l, reunión para u=3e y parámetro 0")
    for r, (e, z, entrada, cola) in sorted(soluciones.items()):
        b, m, d = entrada
        k, l, y = construir(r, 3*e, z, entrada, cola, 0)
        print(f"{r:2} {e:3} {z:3} {b:3} {m:4} {d:3} {d+z-b:5}  {k} {l} {y}")
        for u in (3*e, 3*e+1, 137, 512):
            for parametro in (0, 1, 19):
                construir(r, u, z, entrada, cola, parametro)
    if limite == 21:
        assert not pendientes
        veintisiete()
        assert soluciones[27][:3] == (18, 9, (6, 64, 1))
        assert soluciones[27][3][1:3] == (2091215, 21)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("maximo_pares", type=int, choices=range(2, 22))
    comprobar(opciones.parse_args().maximo_pares)
