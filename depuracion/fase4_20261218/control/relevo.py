"""Tras nueve vueltas, ensayar el relevo por a+1 y el de las Tres Cimas."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cinco import avanzar


def orden(a):
    return ((a+1) & -(a+1)).bit_length()-1


def gana(a):
    s = orden(a)
    return (pow(3, s, 4)*((a+1) >> s))%4 == 1


def cimas(k, u, a, n):
    v = 9**(k-1)*u
    assert v%64 == 1 and 9*v == 4*a+5
    if v%128 == 1:
        m = 2**(2*k+1)*u-1
        assert 0 < m < n and avanzar(m, 2*k+1+7) == avanzar(a, 5)
        return
    q = 27*(v//128)+14
    for m, j in [(8**(k-1)*u-7, 3*(k-1)), (2**(2*k-1)*u-1, 2*k-1)]:
        assert 0 < m < n
        l = orden(q-1)+2
        if avanzar(m, j+7+l) == avanzar(a, 5+l):
            return
    raise AssertionError("Falta el menor prometido por las Tres Cimas")


def probar(padres, vueltas, casos):
    lista = [int(x.split()[0]) for x in padres.read_text().splitlines()]
    grupo = [r for r in lista if r%65536 == 15775]
    assert len(grupo) == 5
    for r in grupo:
        cuenta, mayor = Counter(), Counter()
        x = avanzar(r, 16)
        for k in vueltas:
            M = 8**(k+2)
            t0 = ((M//4-9*x-50)*pow(3**15, -1, M))%M
            for i in range(casos):
                n = r+589824*(t0+i*M)
                p = avanzar(n, 19)
                u = (p+5)//(2*8**k)
                assert p+5 == 2*8**k*u and u%4 == 1
                a = (9**k*u-5)//4
                assert 4*a+5 == 9**k*u and a > n
                m = 4**k*u-1
                assert 0 < m < n and avanzar(m, 2*k+2) == a+1
                s, j = orden(a), 22+3*k
                b, c = avanzar(n, j), avanzar(n-1, j)
                assert b == 3*a+2 and c == 9*a+8
                if gana(a):
                    tipo = "derecha"
                    assert avanzar(b, s+2) == avanzar(c, s+2)
                else:
                    assert avanzar(b, s+2) == avanzar(a, s+2)
                    if a%4 == 2 and gana(a//4):
                        tipo = "vecino"
                        l = orden(a//4)+4
                        assert avanzar(a, l) == avanzar(a+1, l)
                    elif a%16 == 1:
                        tipo = "cimas"
                        cimas(k, u, a, n)
                    else:
                        tipo = "pendiente"
                cuenta[tipo] += 1
                mayor[tipo] = max(mayor[tipo], s)
        print("padre", r, "pares", sum(cuenta.values()), sorted(cuenta.items()),
              "s máximos", sorted(mayor.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--vueltas", type=int, nargs="+", required=True)
    p.add_argument("--casos", type=int, required=True)
    op = p.parse_args()
    if min(op.vueltas) < 9 or op.casos < 1:
        p.error("Se necesita k≥9 y una muestra positiva")
    probar(op.padres, op.vueltas, op.casos)
