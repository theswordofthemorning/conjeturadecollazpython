"""Bloques de siete cimas y control directo de la desigualdad de desfase."""

import argparse
from fractions import Fraction


def iterar(x, pasos):
    for _ in range(pasos):
        x = (x//2 if x % 2 == 0 else (3*x+1)//2)
    return x


def camino(x, limite):
    # El mapa clásico es un control por separado de una salida O del atajo.
    visitas = {}
    impares = 0
    minimo = None
    for i in range(limite+1):
        if x in visitas:
            break
        visitas[x] = i, impares, minimo
        minimo = min(minimo, x) if minimo is not None else x
        if x % 2:
            x = 3*x+1
            impares += 1
        x //= 2
    return visitas


def aplicar(x, pasos):
    impares = 0
    for _ in range(pasos):
        bit = x % 2
        impares += bit
        x = (x*(1+2*bit)+bit)//2
    return x, impares


def bloques():
    for r, h in [(1161934272546705, 51), (10167968363022992782821, 77)]:
        y, a = aplicar(r-1, h)
        for i in range(7):
            for t in (0, 1, 7, 2**72+3):
                x = 9**i*(r+2**h*t)-1
                assert aplicar(x, h) == (y+3**a*t, a-2*i)
                assert iterar(x, h) == y+3**a*t
        print(f"r={r} mod 2^{h}, sitio {y}+3^{a}·t, impares {a}−2j")
    for r, h in ((185, 8), (237, 9)):
        for t in range(32):
            w = r+2**h*t
            y, a = aplicar(w-1, h)
            assert aplicar(3*w-1, h) == (y, a-1)
    # Búsqueda de los dos puentes sin tabla precalculada.
    esperas = []
    for w in range(1, 512, 4):
        for i in range(64):
            if w % 256 == 185 or w == 237:
                esperas.append(i)
                break
            w = w*3**14 % 512
    assert len(esperas) == 128 and max(esperas) == 63
    print("128 clases de w, máximo de 63 saltos para alcanzar 185 o 237.")


def levantar(w, r, h):
    assert w % 8 == r % 8 and w % 2 == 1 and h >= 3
    i = 0
    for k in range(3, h):
        modulo = 2**(k+1)
        if (pow(9, i, modulo)*w-r) % modulo:
            i += 2**(k-3)
        assert (pow(9, i, modulo)*w-r) % modulo == 0
    return i


def cota(r):
    dos = 2**r
    tres = 1
    while tres < dos:
        tres *= 3
    if tres == dos:
        return Fraction(3, 2)
    return max(Fraction(tres, tres-dos), Fraction(dos, dos-tres//3))


def constantes(maximo):
    referencia = Fraction()
    tabla = [1]
    for r in range(maximo+1):
        dos = 2**r
        while tabla[-1] <= dos:
            tabla.append(3*tabla[-1])
        # Comparación con todos los exponentes hasta sobrepasar 2^r.
        dato = max(Fraction(max(tres, dos), abs(tres-dos))
                   for tres in tabla if tres != dos)
        assert dato == cota(r) and dato <= dos+1
        if dato > referencia:
            referencia = dato
            print(f"r={r:3}  piso(10^6 K)={int(10**6*dato)}")


def controlar(x, y, d, i, j, a, b, m):
    # Se usa el mínimo de las entradas, sin incluir el sitio de llegada.
    M = 4*m+2
    A, B = 2**j*3**a, 2**i*3**(b+2*d)
    assert M*B <= M*A+i*B and M*A <= M*B+j*A
    if A != B:
        assert M <= max(i, j)*cota(abs(i-j))
        assert M <= max(i, j)*(2**abs(i-j)+1)
    else:
        assert i == j and a == b+2*d
    assert iterar(x, i) == iterar(y, j)
    return i == j, A == B


def cotejar(limite, plazo):
    casos = sincronos = equilibrados = sin_cita = 0
    print("Desde 89, d, candidato, i, j, sitio, llegada a 1 del candidato")
    for x in range(2, limite+1, 3):
        w = 4*x+1
        r, h = ((1161934272546705, 51) if w % 8 == 1 else (10167968363022992782821, 77))
        assert levantar(w, r, h) < 2**(h-3)
        a = camino(x, plazo)
        y = x
        for d in range(1, 8):
            y = 9*y+2
            assert 4*y+1 == 9**d*w
            b = camino(y, plazo)
            comun = next((z for z in a if z in b), None)
            if comun is None:
                sin_cita += 1
                continue
            i, s, u = a[comun]
            j, t, v = b[comun]
            minimo = min(z for z in (u, v) if z is not None)
            mismo, balance = controlar(x, y, d, i, j, s, t, minimo)
            casos += 1
            sincronos += mismo
            equilibrados += balance
            if x == 89:
                assert iterar(89, 170) == 2 and iterar(y, 170) == 1
                print(d, y, i, j, comun, b[1][0])
                if d == 7:
                    assert (i, j, comun) == (0, 149, 89)
    print(f"x≤{limite}, plazo por reloj {plazo}, {casos} primeras citas, {sin_cita} sin cita a plazo.")
    print(f"{sincronos} citas a igual tiempo, de ellas {equilibrados} equilibradas.")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("limite", type=int)
    opciones.add_argument("plazo", type=int)
    opciones.add_argument("desfase", type=int)
    args = opciones.parse_args()
    assert args.limite >= 89 and args.plazo >= 170 and 0 <= args.desfase <= 1200
    bloques()
    constantes(args.desfase)
    cotejar(args.limite, args.plazo)
