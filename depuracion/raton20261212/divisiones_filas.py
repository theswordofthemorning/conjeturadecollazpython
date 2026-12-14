"""Encuentros internos con s ≤ t. Cuenta salidas pares a partir del quinto sitio."""

import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache


def avanzar(x, pasos):
    palabra = []
    for _ in range(pasos):
        bit = x % 2
        palabra.append(bit)
        x = ((1+2*bit)*x+bit)//2
    return x, tuple(palabra)


def fila(r):
    p, palabra = avanzar(r, 5)
    return p, 3**(1+sum(palabra))


def opciones(e):
    for f in range(e):
        for d in range(2*(e-f)):
            if 3**d < 2**(d+e-f):
                yield f, d


def correccion(lista):
    return sum(2**i*Fraction(2, 3)**a for i, a in enumerate(lista))


def inverso(e, f, d):
    # Cada arista añade una columna de posiciones por la izquierda.
    L, M = 3**d, 2**(d+e-f)
    fin = (e, f, 0)
    pendientes = deque([fin])
    caminos = {fin: ((), ())}
    while pendientes:
        actual = pendientes.popleft()
        I, J, R = actual
        if R % 3:
            continue
        a, b = caminos[actual]
        for i in range(I+1):
            for j in range(J+1):
                anterior = (i, j, 2*(R//3)+L*(2**I-2**i)-M*(2**J-2**j))
                if anterior not in caminos:
                    caminos[anterior] = ((0,)*(I-i)+tuple(u+1 for u in a),
                                         (0,)*(J-j)+tuple(v+1 for v in b))
                    pendientes.append(anterior)
    salida = {R: par for (i, j, R), par in caminos.items() if i == j == 0}
    for A, (a, b) in salida.items():
        assert A == L*correccion(a)-M*correccion(b)
    return salida


def directo(e, f, d):
    # Exploración independiente desde todos los enteros del intervalo inicial.
    L, M = 3**d, 2**(d+e-f)

    @lru_cache(None)
    def llega(i, j, R):
        if R < -M*(2**f-2**j) or R > L*(2**e-2**i):
            return False
        if i == e and j == f:
            return R == 0
        for I in range(i, e+1):
            for J in range(j, f+1):
                if i == I and j == J and R == 0:
                    continue
                z = R-L*(2**I-2**i)+M*(2**J-2**j)
                if z % 2 == 0 and llega(I, J, 3*z//2):
                    return True
        return False

    salida = {A for A in range(-M*(2**f-1), L*(2**e-1)+1) if llega(0, 0, A)}
    llega.cache_clear()
    return salida


def palabra(lista, impares):
    patron = [1]*(impares+len(lista))
    for i, h in enumerate(lista):
        patron[i+h] = 0
    return tuple(patron)


def indice(p, q, patron):
    k = 0
    for i, bit in enumerate(patron):
        if avanzar(p+q*k, i)[0] % 2 != bit:
            k += 2**i
    return k


def certificado(r, f, d, A, a, b):
    e = len(a)
    L, M = 3**d, 2**(d+e-f)
    p, q = fila(r)
    t = max(a[-1], d+(b[-1] if b else 0))
    mayor, menor = palabra(a, t), palabra(b, t-d)
    i, j = len(mayor), len(menor)
    k = indice(p, q, mayor)
    while True:
        P = p+q*k
        origen, residuo = divmod(L*(P+1)+A, M)
        assert not residuo and (origen-1-p) % q == 0
        l = (origen-1-p)//q
        if 0 <= l < k:
            break
        k += 2**i
    h, u = 2**i, L*2**j
    assert 0 < u < h
    for z in (0, 1, 13, 2**60+5):
        x = r+96*(k+h*z)
        y = r+96*(l+u*z)
        blanco, w = avanzar(x, 5+i)
        visita, v = avanzar(y, 5+j)
        assert y < x and blanco == visita and w[5:] == mayor and v[5:] == menor
    return k, l, i, j, h, u


def clasificar(limite):
    datos = {r: fila(r) for r in range(1, 97)}
    minimos = {}
    for e in range(1, limite+1):
        pendientes = set(datos)-set(minimos)
        assert all(2**e <= datos[r][1] for r in pendientes)
        cuenta = total = 0
        for f, d in opciones(e):
            posibles = inverso(e, f, d)
            assert set(posibles) == directo(e, f, d)
            cuenta += 1
            total += len(posibles)
            for r in sorted(pendientes):
                p, q = datos[r]
                for A, (a, b) in sorted(posibles.items()):
                    if (A-(2**(d+e-f)-3**d)*(p+1)) % q == 0:
                        minimos.setdefault(r, []).append((e, f, d, A, a, b))
        print(f"e={e}, {cuenta} pares (E,d), {total} ternas (E,d,A) por ambos sentidos")
        if len(minimos) == 96:
            break
    return minimos


def comprobar(limite):
    assert 1 <= limite <= 4
    minimos = clasificar(limite)
    cuenta = Counter(lista[0][0] for lista in minimos.values())
    if limite == 4:
        assert cuenta == {1: 14, 2: 56, 3: 25, 4: 1}
        assert minimos[49][0][0] == 4
    if limite >= 2:
        assert minimos[27] == [(2, 0, 2, 18, (1, 1), ())]
    print("Mínimos por e:", sorted(cuenta.items()))
    print("Relojes posteriores a T^5. Índices k+h·z y l+u·z. Un ejemplo por fila.")
    print(" r   p   q  e E d     A     k     l    i   j      h      u")
    for r, lista in sorted(minimos.items()):
        e, f, d, A, a, b = lista[0]
        k, l, i, j, h, u = certificado(r, f, d, A, a, b)
        p, q = fila(r)
        print(f"{r:2} {p:3} {q:3}  {e} {f} {d} {A:5} {k:5} {l:5} {i:4} {j:3} {h:6} {u:6}")


if __name__ == "__main__":
    opciones_cli = argparse.ArgumentParser(description=__doc__)
    opciones_cli.add_argument("maximo_pares", type=int, choices=range(1, 5))
    comprobar(opciones_cli.parse_args().maximo_pares)
