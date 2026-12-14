"""Comprobación modular de las dos progresiones con el mismo t impar."""

import argparse
from dirigir_siete import iterar
from retirar_fases import candidato
from control_separacion import explorar


def cociente(s, t, k):
    divisor = 1 << (s + 3)
    a = pow(9, (1 << s)*t, divisor << k)
    q, resto = divmod(a - 1, divisor)
    assert resto == 0
    return q


def fase(t, k):
    assert 3 <= k <= 817 and t % 2 == 1 and t > 0
    modulo = 1 << k
    q = cociente(815, t, k)
    w = cociente(1, t, k)
    for s in range(1, 815):
        w = (w + (w*w << (s + 2))) % modulo
    assert w == q and q % 8 == 5*t % 8
    assert q == cociente(817, t, k)
    return 3**453*q % modulo


def elegir(t, k, desde, blancos):
    base = fase(t, k)
    a = desde
    if base*pow(3, a, 8)%8 not in (w % 8 for w in blancos):
        a += 1
    r = a
    w, = [w for w in blancos if w % 8 == base*pow(3, a, 8)%8]
    for i in range(3, k):
        modulo = 1 << (i + 1)
        if (base*pow(3, r, modulo) - w) % modulo:
            r += 1 << (i - 2)
        assert (base*pow(3, r, modulo) - w) % modulo == 0
    assert desde <= r < desde + (1 << (k - 2))
    return r, w


def control(t, k, copias, rapido):
    modulo = 1 << k
    inicio, blancos = (0, (458195247513, 836353260175)) if rapido else (
        k - 3, (modulo - 3, modulo - 5))
    r, w = elegir(t, k, inicio, blancos)
    q = cociente(817, t, k)
    for j in copias:
        i = r + (j << (k - 2))
        z = pow(3, 426 + i, modulo)*27*9**12*q % modulo
        assert z == w
        for n in [z, z + modulo]:
            a, p = iterar(2 + n, k)
            if rapido:
                b, u = iterar(1 + 3**20*n, k)
                assert a == b and p == u + 20
            else:
                for g in [20, 9, 63, 25, 36]:
                    b, u = iterar(1 + 3**g*n, k)
                    assert a != b or p != u + g
    return r, w


def principal():
    parser = argparse.ArgumentParser()
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    parser.add_argument("--margenes", nargs="+", type=int, required=True)
    parser.add_argument("--copias", nargs="+", type=int, required=True)
    args = parser.parse_args()
    y = (27*9**12 << 54) - 16180
    a, p = iterar(y, 872)
    assert (a, p) == (2, 426)
    diferencias = []
    for d in range(1, 8):
        b, q = iterar(candidato(y, d), 872)
        assert b == 1
        diferencias.append(q + 2*d - p)
    assert diferencias == [20, 20, 9, 9, 63, 25, 36]
    assert explorar(39, 2, 1, 0, 20) is None
    print("Diferencias en m=872", diferencias)
    print("Copias del período", args.copias)
    for t in args.factores:
        r, w = control(t, 40, args.copias, True)
        print("Óptimo d=1, t, r, s, z mod 2^40", t, r, 815 + 2*r, w)
        for k in args.margenes:
            i, z = control(t, k, args.copias, False)
            if t == 1 and k <= 64:
                print("Demora de los siete, k, r, s, z mod 2^k", k, i, 815 + 2*i, z - (1 << k))
    print("Márgenes comprobados para cada factor", args.margenes)


if __name__ == "__main__":
    principal()
