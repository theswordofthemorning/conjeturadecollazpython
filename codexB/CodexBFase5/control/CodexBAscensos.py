"""R157–161 · Tres relojes, una V y dos padres.

Sin opciones reproduce el control. Con --racha n, dos viajeros con las
subidas iniciales 22 y 21 y al menos n impares a partir de la visita a U.
--exponente j usa el mayor 2^(22+18j)-1. --tope limita el seguimiento.
"""
import argparse
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
T, M, W = R["T"], R["M"], R["W"]
assert __debug__


def control(x, tope):
    y = x//2
    assert x % M == 65535 and y % M == 327679
    assert x//M % 73 == 7 and y//M % 73 == 3
    assert x % M in W and y % M in W
    m = ((x+1) & -(x+1)).bit_length()-1
    c = (x+1) >> m
    assert m >= 22 and m % 2 == 0 and c % 4 == 1
    filas = []
    for a, n in ((x, m), (y, m-1)):
        t = [a]
        while len(t) <= max(n+2, tope):
            t.append(T(t[-1]))
            if t[-1] == 1:
                break
        assert next(i for i in range(len(t)-1) if t[i+1] <= t[i]) == n
        assert t[n]+1 == c*3**n
        assert sum(v % 2 for v in t[:n+2]) == m
        filas.append(t)
    a, b = filas
    assert a[m+2] == b[m+1] == (c*3**m-1)//4
    assert set(a[:m+2]).isdisjoint(b[:m+1])
    assert a[m+2] not in b[:m+1] and b[m+1] not in a[:m+2]
    assert all(p == q for p, q in zip(a[m+2:], b[m+1:]))
    def relojes(t):
        return (next((i for i, v in enumerate(t) if v < t[0]), None),
                len(t)-1 if t[-1] == 1 else None)
    sx, ax = relojes(a)
    sy, ay = relojes(b)
    if sy is not None and sy < len(a):
        assert sx is not None and sx <= sy
    if ax is not None and ay is not None:
        assert ax == ay+1
    return x, y, x//M, y//M, m, m-1, m+2, m+1, a[m+2], sx, sy, ax, ay


def demora(n, tope):
    v = 3644282605621
    # n=0 pide par. Para n>0 se piden al menos n pasos impares.
    s = ((-1 if n else 0)-v)*pow(3**22*657, -1, 2**max(n, 1)) % 2**max(n, 1)
    c = 951337+657*8192*s
    x = 4194304*c-1
    u = v+3**22*657*s
    assert 3**22*c == 8192*u+1 and x//2 < u < x-1
    assert (u+1) % 2**n == 0
    fila = control(x, max(35+n, tope))
    assert fila[9] == 35
    if n:
        assert fila[10] is None or fila[10] > 34+n
    else:
        assert fila[10] == 35
    return fila


def main():
    p = argparse.ArgumentParser(description=__doc__)
    tipo = p.add_mutually_exclusive_group()
    tipo.add_argument("--racha", type=int)
    tipo.add_argument("--exponente", type=int)
    p.add_argument("--tope", type=int, default=2000)
    a = p.parse_args()
    if any(n is not None and n < 0 for n in (a.racha, a.exponente, a.tope)):
        p.error("Los argumentos deben ser no negativos")
    print("tipo índice X Y t_X t_Y asc_X asc_Y cita_X cita_Y punto baja_X baja_Y uno_X uno_Y")
    if a.racha is None:
        for j in (range(4) if a.exponente is None else [a.exponente]):
            print("potencia", j, *control(2**(22+18*j)-1, a.tope))
    if a.exponente is None:
        for n in ([0, 1, 3, 8, 16, 32, 64, 100] if a.racha is None else [a.racha]):
            print("demora", n, *demora(n, a.tope))


if __name__ == "__main__":
    main()
