"""Contraste con T sobre enteros con signo para el corte de las ramas de Q."""

import argparse
from control_rama_veinte import paso, iterar, rama


B = 76734682


def perfilar(a, pasos):
    impares = 0
    maximo = abs(a)
    for _ in range(pasos):
        impares += a % 2
        a = paso(a)
        maximo = max(maximo, abs(a))
    return a, impares, maximo


def altura(x):
    v = 4*x+1
    a = 0
    while v % 3 == 0:
        v //= 3
        a += 1
    return a


def inicio(t):
    return 2**126*243*t-B


def control(t):
    x = inicio(t)
    assert x > 0 and x % 81 == 20 and altura(x) == 4
    assert iterar(x, 126) == 3**68*t-1
    for d in range(1, 8):
        assert iterar(rama(x, d), 126) == 3**75*t-1
    if t % 4 == 1:
        y = (3**68*t-1)//4
        assert altura(y) >= 68
        assert iterar(x, 128) == y
        for d in range(1, 8):
            assert iterar(rama(x, d), 128) == rama(y, 4)


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--parametros", nargs="+", type=int, required=True)
    lector.add_argument("--raices", type=int, required=True)
    lector.add_argument("--pares", type=int, required=True)
    opciones = lector.parse_args()
    if min(opciones.parametros) <= 0 or min(opciones.raices, opciones.pares) < 1:
        lector.error("Los límites y parámetros deben ser positivos")
    print("d, inicio negativo, posición en 126, impares, impares+2d, máximo absoluto")
    for d in range(8):
        y = rama(-B, d)
        z, s, m = perfilar(y, 126)
        assert z == -1 and s+2*d == (63 if d == 0 else 70)
        print(d, y, z, s, s+2*d, m)
    for t in opciones.parametros:
        control(t)
    print("Parámetros de ambos lados y superficie", *opciones.parametros)
    print("t=0 queda fuera, inicio", inicio(0))
    assert inicio(0) < 0
    assert altura(rama(20, 31)) == 66 and altura(rama(20, 32)) == 68
    assert altura(rama(425, 31)) == 67 and altura(rama(425, 32)) == 69
    raices = 0
    for k in range(opciones.raices):
        w, j = k, 0
        while w % 9 == 2:
            w //= 9
            j += 1
        x = rama(w, 2)
        assert rama(x, j) == 81*k+20
        assert altura(x) in (4, 5)
        if j:
            continue
        raices += 1
        for i in (0, 1, 30, 31, 32, 33, 90):
            y = rama(x, i)
            assert altura(y) == altura(x)+2*i
            assert (altura(y) < 68) == (i < 32)
            if i >= 32:
                t, r = divmod(4*y+1, 3**68)
                assert r == 0 and t % 4 == 1
                control(t)
    print("Índices descompuestos", opciones.raices, "raíces", raices)
    for i in range(36):
        assert iterar(rama(20, i), 530) in (1, 2)
    for i in range(opciones.pares):
        t = 9**i
        control(t)
        x = inicio(t)
        assert iterar(x, 128) == rama(20, 32+i)
        for d in range(1, 8):
            assert iterar(rama(x, d), 128) == rama(20, 36+i)
    print("36 casos iniciales y", opciones.pares, "pares de índices n+32 y n+36")


if __name__ == "__main__":
    main()
