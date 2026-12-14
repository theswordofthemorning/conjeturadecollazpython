"""Visitas periódicas a las dos clases de salida en cada rama de P."""

import argparse
from control_salida_indice import TESTIGOS
from dirigir_siete import iterar
from retirar_fases import candidato


def visita(u, objetivo, h):
    modulo = 1 << h
    actual = u % modulo
    assert actual % 8 == objetivo % 8
    potencia = 9
    i = 0
    for j in range(3, h):
        if (actual ^ objetivo) & (1 << j):
            actual = actual*potencia % modulo
            i += 1 << (j - 3)
        potencia = potencia*potencia % modulo
    assert actual == objetivo and i < 1 << (h - 3)
    return i


def controlar(k, copias):
    u, x = 36*k + 27, 27*k + 20
    assert 3*u == 4*x + 1
    c = 3 if u % 8 == 7 else 5
    g, h, objetivo = TESTIGOS[c]
    d = g//2
    assert 3**g*u == 4*candidato(x, d) + 1
    assert iterar(u - 1, 2)[0] == x
    i = visita(u, objetivo, h)
    periodo = 1 << (h - 3)
    modulo = 1 << h
    assert pow(9, periodo//2, modulo) != 1 == pow(9, periodo, modulo)
    for j in copias:
        assert pow(9, i + j*periodo, modulo)*u % modulo == objetivo
        v = objetivo + j*modulo
        a, p = iterar(v - 1, h)
        b, q = iterar(3**g*v - 1, h)
        assert a == b and p == q + g
        # Comprobar por separado la entrada a P con un representante de la clase.
        w = v + ((27 - v)//4*pow(modulo//4, -1, 9) % 9)*modulo
        assert w % 36 == 27 and w % modulo == objetivo
        y = (3*w - 1)//4
        assert y % 27 == 20 and candidato(y, d) == (3**g*w - 1)//4
        assert iterar(y, h - 2)[0] == iterar(candidato(y, d), h - 2)[0]
    print(k, u % 8, g, d, i, h - 3)


def principal():
    parser = argparse.ArgumentParser()
    parser.add_argument("--filas", nargs="+", type=int, required=True)
    parser.add_argument("--copias", nargs="+", type=int, required=True)
    args = parser.parse_args()
    assert min(args.filas + args.copias) >= 0
    print("k, U mod 8, g, d, primera visita al residuo, log2 del período")
    for k in args.filas:
        controlar(k, args.copias)


if __name__ == "__main__":
    principal()
