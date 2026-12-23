"""Relevos exactos en los 6800 padres. Sólo enteros. No genera estadísticas.

Ejemplos
    python3 -IB control/CodexBRelevos.py 87377889166 --todos
    python3 -IB control/CodexBRelevos.py 513801205 --todos
    python3 -IB control/CodexBRelevos.py 1 --brazo Y
"""
import argparse
from pathlib import Path

RAIZ = Path(__file__).resolve().parents[3]
FUENTE = RAIZ / "depuracion/zorro20261213/padres_tres_20261215.txt"
M = 589824
W = frozenset(int(linea.split()[0]) for linea in FUENTE.read_text().splitlines())
assert len(W) == 6800 and all(0 < r < M and r % 4 == 3 for r in W)


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def traza(x, k):
    p = 0
    for _ in range(k):
        p += x % 2
        x = T(x)
    return x, p


def P(r, t):
    return r+M*t


def ficha(x):
    t, r = divmod(x, M)
    assert x > 0 and r in W
    return f"{x} = P_{r}({t})"


G = {r: traza(r, 16) for r in W}
PESOS = tuple(sorted({p for _, p in G.values()}))
ESCALAS = tuple((p, 3**(p+2)) for p in PESOS)
POR_SALIDA = {(p, g): r for r, (g, p) in G.items()}
assert len(POR_SALIDA) == len(G)
assert all(0 < g < 3**(p+2) and g % 3 for g, p in G.values())
EXCEPCION, PASO = 87377889166, 3**24


def X(n):
    return P(92923, 4926944 + (2**16)*(3**5)*n)


def Y(n):
    return P(524059, 3363460544 + (2**27)*(3**4)*n)


def Z(n):
    return EXCEPCION + PASO*n


def anterior(v, ligeros=False):
    """Invierte T^16 dentro de W. La unicidad se demuestra en Lean."""
    for p, m in ESCALAS:
        if ligeros and p > 12:
            break
        t, g = divmod(v, m)
        r = POR_SALIDA.get((p, g))
        if r is not None:
            return P(r, t)
    return None


def niveles(z, tope):
    """Cada nivel incluye todos los orígenes posibles a su distancia.
    Se puede acabar en un múltiplo de tres, nunca continuar desde él
    hasta una salida a 16 ni hasta un viajero con fecha positiva.
    """
    capa = [z]
    for i in range(tope+1):
        if not capa:
            return
        yield i, capa
        if i == tope:
            return
        otra = []
        for v in capa:
            if not v % 3:
                continue
            otra.append(2*v)
            if v % 3 == 2:
                otra.append((2*v-1)//3)
        capa = otra


def entradas(z, desde=0, hasta=45, ligeros=False):
    """Pares (fecha, viajero) en orden de fecha. Tramos cerrados."""
    if z <= 0 or not 0 <= desde <= hasta:
        raise ValueError("Punto o fechas inválidos")
    if desde < 16:
        for i, capa in niveles(z, min(15, hasta)):
            if i >= desde:
                for x in capa:
                    if x % M in W and (not ligeros or G[x % M][1] <= 12):
                        yield i, x
    if hasta < 16 or z % 3 == 0:
        return
    for k, capa in niveles(z, hasta-16):
        if k+16 >= desde:
            for y in capa:
                if y % 3:
                    x = anterior(y, ligeros)
                    if x is not None:
                        yield k+16, x


def respaldo(z, brazo="X"):
    """Para todo z positivo no múltiplo de tres, w respalda z → T(z).
    La misma elección sirve a todos los orígenes que pasen por z.
    """
    if z <= 0 or z % 3 == 0:
        raise ValueError("El respaldo universal pide z positivo no múltiplo de tres")
    n, r = divmod(z, PASO)
    if r == EXCEPCION and brazo != "ligero":
        j, w = (32, X(n)) if brazo == "X" else (43, Y(n))
    else:
        j, w = next(entradas(z, 16, 45 if brazo == "ligero" else 44, True))
    assert traza(w, j)[0] == z and traza(w, j+1)[0] == T(z)
    return j, w


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("z", type=int)
    p.add_argument("--brazo", choices=("X", "Y", "ligero"), default="X")
    p.add_argument("--todos", action="store_true", help="todas las entradas en la banda elegida")
    p.add_argument("--desde", type=int, default=16)
    p.add_argument("--hasta", type=int, default=44)
    args = p.parse_args()
    if args.z < 1 or not 0 <= args.desde <= args.hasta <= 46:
        p.error("z positivo y 0 ≤ desde ≤ hasta ≤ 46")
    if args.todos:
        n = 0
        for j, w in entradas(args.z, args.desde, args.hasta):
            assert traza(w, j)[0] == args.z
            print(f"fecha {j:2d}   {ficha(w)}   peso a 16 = {G[w % M][1]}")
            n += 1
        print("Entradas en la banda", n)
    if args.z % 3:
        j, w = respaldo(args.z, args.brazo)
        print("Relevo", ficha(w))
        print(f"fecha {j}   {args.z}")
        print(f"fecha {j+1}   {T(args.z)}")
    else:
        print("Múltiplo de tres fuera de la garantía de relevo.")


if __name__ == "__main__":
    main()
