"""Transferencias de altura en P y un segundo prefijo dentro de la franja."""

import argparse
from control_veinte import CICLOS, FORMAS, FASES_P, altura, par
from retirar_fases import avanzar, candidato, posicion

FILAS = (
    (4894, 43, 1, 36, 1, 1),
    (16180, 32, 1, 36, 1, 1),
    (628, 46, 7, 34, 3, 2),
    (88, 50, 61, 37, 11, 7),
)
H = 3*2**54+4894
FACTOR = 27*2**78+3


def nucleo(b, t):
    return (27*t << 54)-b


def comprobar(potencias, copias):
    for b, p, h, q, f, g in FILAS:
        total = 0
        for a in potencias:
            for v in copias:
                t = (2*v+1) << a
                while t % (1 << f) == 0:
                    s = t >> f
                    siguiente = 3**g*s
                    assert altura(siguiente) == altura(t)-f
                    x, y = nucleo(b, t), nucleo(b, siguiente)
                    assert x % 27 == y % 27 == 20
                    visita = 3**(q+g)*s-h
                    assert par(x, 54+f) == (3**(p+f)*s-1, visita)
                    assert par(y, 54) == (3**(p+g)*s-1, visita)
                    t = siguiente
                    total += 1
                assert altura(nucleo(b, t)+b) == 54+a % f
        print("b, alturas, transferencias", b, (54, 53+f), total)
    for b in FORMAS:
        for h in FORMAS:
            if b == h:
                continue
            i = posicion(b, h)
            z = pow(9, i, 2**56)*(4*b-1)-(4*h-1)
            assert 0 < i < 2**48 and 51 <= altura(z) < 56
            print("b, h, índice, valuación", b, h, i, altura(z))


def prefijo(x, a):
    for _ in range(a+1):
        yield x
        x = avanzar(x, 1)


def larga(vueltas):
    tope = 0
    for d in range(8):
        camino = list(prefijo(candidato(-H, d), 474))
        assert camino[441] == camino[474]
        assert -camino[441] in CICLOS[1 if d else 2]
        tope = max(tope, -min(camino))
        print("d, iterado 441, máximo absoluto", d, camino[441], -min(camino))
    assert tope < 2**78 <= FACTOR and FACTOR % 2 == 1
    for n in vueltas:
        a = 54+6*n
        t, resto = divmod((FACTOR << (6*n))-3, 27)
        x = (FACTOR << a)-H
        assert resto == 0 and t % 2 == 1 and x == nucleo(4894, t)
        assert altura(x+H) == a and altura(x+4894) == 54 and x % 27 == 20
        assert all(altura(x+h) < 68 for h in FASES_P)
        assert all(altura(x+b) < 54+f for b, _, _, _, f, _ in FILAS)
        vistos = set(prefijo(x, a))
        for d in range(1, 8):
            assert vistos.isdisjoint(prefijo(candidato(x, d), a))
        print("n, A, candidatos sin reunión hasta A", n, a, 7)


def main():
    p = argparse.ArgumentParser()
    for campo in ("potencias", "copias", "vueltas"):
        p.add_argument("--"+campo, nargs="+", type=int, required=True)
    args = p.parse_args()
    if min(args.potencias+args.copias) < 0 or min(args.vueltas) < 1:
        p.error("Se piden potencias y copias no negativas y vueltas positivas.")
    comprobar(args.potencias, args.copias)
    larga(args.vueltas)


if __name__ == "__main__":
    main()
