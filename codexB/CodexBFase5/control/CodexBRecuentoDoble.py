"""R64. Control independiente de los dos filtros.
Se invierte cada destino de fecha 16 según los árboles de R63 y se
cuentan intersecciones en el índice del viajero, sin usar sellos.
La otra implementación se lee sólo al final para comparar.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import runpy

C = Path(__file__).resolve().parent
F = runpy.run_path(str(C/"CodexBGeneraCita.py"))
O = runpy.run_path(str(C/"CodexBMasasDePatrones.py"))
PADRES = F["PADRES"]
assert PADRES == O["PADRES"]
G = {r: F["traza"](r, 16) for r in PADRES}
P = [3**h for h in range(80)]
S = 1 << 16
T = 1 << 14


def entradas16():
    d = defaultdict(set)
    for j in range(11):
        lector = F["arbol"](j)
        for s, (g, p) in G.items():
            datos = F["hojas"](lector, g)
            if datos is None:
                continue
            r, w = datos
            x = r+(9 << j)*(g//P[2+w])
            assert F["traza"](x, j) == (g, w) and s < x
            d[j, r].add((p-w, (x//9) % P[p-w]))
    return d


DATOS = entradas16()


@lru_cache(None)
def seleccion(r):
    """En esta versión no se reagrupan tres hijos en su padre."""
    z = set()
    for j in range(11):
        z.update(DATOS[j, r % (9 << j)])
    return frozenset((h, v) for h, v in z if not any(
        (i, v % P[i]) in z for i in range(h)))


def tipo(r):
    n = r % (9 << 10)
    return n


def toca(mask, m, k):
    k %= P[m]
    if any((i, k % P[i]) in mask for i in range(min(14, m)+1)):
        return Q(1)
    if m >= 14:
        return Q(0)
    return sum((Q(1, P[i-m]) for i, v in mask if i > m and v % P[m] == k), Q(0))


@lru_cache(None)
def preparadas(t):
    i = t % 9
    cortas = {}
    for s in O["CORTO"][i]:
        e = O["U"]["corta"](s, t)
        cortas[e.h, e.v] = s, e
    assert all(h >= 9 for h, _ in cortas)
    filas = [(h, v, s, e, None) for (h, v), (s, e) in cortas.items()]
    for s in O["LARGO"][i]:
        e = O["U"]["R"]["enlace"](s, t)
        dentro = [cortas[h, e.v % P[h]] for h in (9, 10, 11) if (h, e.v % P[h]) in cortas]
        assert len(dentro) <= 1
        filas.append((e.h, e.v, s, e, dentro[0] if dentro else None))
    return filas


def competencias():
    z = defaultdict(set)
    for i in O["CLASES"]:
        r = O["B"]["PRIMERO"][i]
        for h, v, _, _, dentro in preparadas(r):
            if dentro:
                s, f = dentro
                u = f.u+T*((v-f.v)//P[f.h])
                z[s].add(toca(seleccion(tipo(s)), h-f.h, s//9+S*u))
    assert all(len(f) == 1 and f <= {0, 1} for f in z.values())
    return {s: next(iter(f)) for s, f in z.items()}


J = competencias()


@lru_cache(None)
def directas(i, mask):
    r = O["B"]["PRIMERO"][i]
    g = Q(0)
    for h, v, _, _, dentro in preparadas(r):
        if not dentro:
            g += toca(mask, h, r//9+S*v)/P[h]
    return g


def exceso(t, z, mask):
    """La proyección en el opuesto es z + 4*3^8 por el índice del rival.
    Se abre la primera pieza de cada llegada al rival. En cada caso
    quedan fijados todos los tritos observados por la ventana de 16.
    """
    f = Q(0)
    for h, v, s, e, dentro in preparadas(t):
        assert h+8 >= 14
        if not toca(mask, h+8, z+4*P[8]*v):
            continue
        corta = h <= 11
        if dentro and t % 9 == 0:
            continue
        g = 1 if G[s][1] > 11 else 1-O["libre"](s % 9, 3 if corta else 2)
        f += Q(g, P[h])
    assert 0 <= f <= 1-O["libre"](t % 9, 4)
    return f


def opuestas():
    datos = defaultdict(Q)
    for a, ts in O["CRUCES"].items():
        mask = seleccion(tipo(a))
        c, d = {5147: (27, 35), 28415: (81, 77), 31847: (27, 31)}[a % 65536]
        for t in ts:
            g, p = G[t]
            z, e = divmod(4*g-d-c*(a % 9), 9*c)
            assert not e
            m = p-G[a][1]+10
            u = toca(mask, m, z)
            if m == 8 and u:
                u = 1-O["libre"](t % 9, 4) if u == 1 else exceso(t, z, mask)
            datos[a] += Q(1360, T*T*P[m])*u
    return datos


A = opuestas()


@lru_cache(None)
def masa(mask):
    return Q(sum(P[14-h] for h, _ in mask), P[14])


def cuenta(r):
    mask = seleccion(tipo(r))
    adicional = masa(mask)
    entrada = directas(r % 9, mask)
    camino = O["caminos"](r, O["N"])*(adicional-entrada)
    salida = (Q(1360, T) if r in O["EMITE"] else Q(0))-O["caminos"](r, O["S"])
    comp = J.get(r, 0)*O["J"][r]*salida
    i = sum(O["cuenta"](r))
    comun = entrada+camino+comp+A[r]
    return i, adicional, entrada, camino, comp, A[r], comun, adicional-comun, i-comun, i+adicional-comun


def main():
    if not __debug__:
        raise ValueError("Se necesitan las comprobaciones de Python")
    tabla = {r: cuenta(r) for r in PADRES}
    datos = tuple(sum(x)/len(tabla) for x in zip(*tabla.values()))
    U = runpy.run_path(str(C/"CodexBUnionDeFiltros.py"))
    for r in PADRES:
        assert tabla[r] == U["cuenta"](r), (r, tabla[r], U["cuenta"](r))
    for r in sorted(set(map(tipo, PADRES))):
        mask = seleccion(r)
        canonica = U["mascara"](U["tipo"](r))
        assert masa(mask) == masa(canonica)
        assert all(toca(canonica, h, v) == 1 for h, v in mask)
    print("Dos lecturas coinciden en las diez columnas para", len(tabla), "padres")
    print("Mismas subfamilias bajo", len(set(map(tipo, PADRES))), "prefijos")
    print("Patrones de fecha 16", len({seleccion(tipo(r)) for r in PADRES}))
    print("Proporciones de la unión", len({v[-1] for v in tabla.values()}))
    for t, m in zip(U["CAMPOS"], datos):
        print(t, m)


if __name__ == "__main__":
    main()
