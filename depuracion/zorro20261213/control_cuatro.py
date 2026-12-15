"""Primeros plazos de retorno y fusión que pueden exigir cuatro pasos."""
from argparse import ArgumentParser

from control_franjas import arista
from control_picos import piso
from control_reinicios import paso


RETORNO = 34127930262655062652073585892285435
FUSION = 40563962315142332239667407808052404066081787


def inversas(x):
    yield 2*x
    if x % 3 == 2:
        yield (2*x-1)//3


def umbral(t):
    # Cada inversión impar consume una cifra ternaria. Quedan suficientes
    # cifras para invertir cualquier palabra de hasta tres pasos.
    capa = [(t, 0)]
    minimo = 8
    for j in range(1, 4):
        nueva = []
        for x, p in capa:
            nueva.append((2*x, p))
            if x % 3 == 2:
                nueva.append(((2*x-1)//3, p+1))
        minimo = max(minimo, max(3**p << (3-j) for _, p in nueva))
        capa = nueva
    return minimo


def filtro(hasta):
    # Sobreconjunto. Se omiten todas las visitas hasta 21 y sólo se usa
    # una condición necesaria de altura en las siguientes fechas.
    piso(hasta)
    base = 3*1989627
    cotas = [umbral(t) for t in range(27)]
    assert set(cotas) == {8, 9, 12, 18, 27}
    estados = {(2, 4, 14, 17, False)}
    primero = None
    for i in range(22, hasta+1):
        nuevos = set()
        for z, c, p, t, retorno in estados:
            for a in (0, 1):
                j, d = arista(z, c, a)
                if not 0 <= j <= 4 or d >= 29:
                    continue
                s = p+a
                if 3**s < 1 << i or 2*3**(s+(j == 0)) > 17 << i:
                    continue
                if (j, d) == (1, 0):
                    return primero, i
                assert d > 0
                r = (14*(3**a*t+a)) % 27
                vuelta = retorno or (j, d) == (1, 1)
                if vuelta and primero is None:
                    primero = i
                if not vuelta and 8*3**s*(base+1)**i < (cotas[r]*base**i << i):
                    continue
                nuevos.add((j, d, s, r, vuelta))
        estados = nuevos
    return primero, None


def comprobar(semilla, h, t):
    n = semilla+(27*t << h)
    x, y = n, n+1
    p = q = 0
    visitas = []
    vueltas = []
    for i in range(h+1):
        assert n <= x and 2*max(x, y) <= 17*n
        assert (x == y) == (i == 145)
        if p == q and y == x+1 and i:
            vueltas.append(i)
        if not vueltas:
            capa = [x]
            for j in range(1, 5):
                capa = [u for v in capa for u in inversas(v)]
                for u in capa:
                    if 0 < u < n:
                        z = u
                        for _ in range(j):
                            z = paso(z)
                        assert z == x
                        visitas.append((i, j))
        if i == 145:
            assert p == q == 92
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert vueltas == ([114] if h == 114 else [140])
    assert visitas == [(85, 4), (104, 4)]
    print("Plazo, parámetro, retornos, visitas hasta cuatro pasos", h, t, vueltas, visitas)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 21:
        parser.error("El filtro arranca en el paso 21")
    plazos = filtro(args.hasta)
    assert plazos == tuple(h if args.hasta >= h else None for h in (114, 145))
    print("Primer retorno y primera fusión no excluidos", plazos)
    for semilla, h in ((RETORNO, 114), (FUSION, 145)):
        for t in (0, 1, 2**80):
            comprobar(semilla, h, t)
