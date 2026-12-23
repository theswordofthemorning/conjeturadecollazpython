"""R64. Veinte patrones de mínimos en la ventana de 16.
Las máscaras se expresan en (x-i)/9 para i=x%9. --padre R imprime
la masa y el período. --indice T recupera los testigos de ese viajero.
--tabla da todas las subfamilias descartadas en el índice de R.
"""
import argparse
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name("CodexBRedDieciseis.py")))
G, M, PADRES, traza, candidatas = (R[n] for n in ("G", "M", "PADRES", "traza", "candidatas"))
TOPE = {0: 6, 1: 4, 3: 4, 6: 9, 7: 2}
POT = [3**i for i in range(80)]


def pct(f):
    with localcontext() as q:
        q.prec = 34
        return f"{100*Decimal(f.numerator)/Decimal(f.denominator):.16f}"


def racha(x):
    return ((x+1) & -(x+1)).bit_length()-1


def tipo(x):
    return x % 9, min(racha(x), TOPE[x % 9])


REP = {}
PREFIJOS = defaultdict(list)
CUENTA = Counter()
for padre in PADRES:
    REP.setdefault(tipo(padre), padre)
    PREFIJOS[padre % (9 << 10)].append(padre)
    CUENTA[tipo(padre)] += 1


def disjuntas(pares):
    """Retira las inclusiones y sustituye tres restos hermanos por el común."""
    capas = [set() for _ in range(17)]
    for h, v in sorted(pares):
        if not any(v % POT[j] in capas[j] for j in range(h)):
            capas[h].add(v)
    for h in range(16, 0, -1):
        d = POT[h-1]
        unir = {v for v in capas[h] if v < d and v+d in capas[h] and v+2*d in capas[h]}
        capas[h-1].update(unir)
        for v in unir:
            capas[h].difference_update((v, v+d, v+2*d))
    return frozenset((h, v) for h, s in enumerate(capas) for v in s)


def calcular(r):
    """Resuelve en t la igualdad T^j(P_r(t)) = T^16(P_s(u))."""
    datos = []
    for j in range(11):
        z, w, _ = traza(r, j)
        q = POT[w+2]
        for s, (g, p) in candidatas(w, z % q):
            h = p-w
            assert 4 <= h <= 16 and 2**(16-j) < POT[h]
            t = (g-z)//q*pow(2, j-16, POT[h]) % POT[h]
            # Pasa del índice t a la coordenada común (x-i)/9.
            datos.append((h, (r//9+(t << 16)) % POT[h]))
    return disjuntas(datos)


@lru_cache(None)
def mascara(a):
    return calcular(REP[a])


def cubre(datos, z):
    return any((h, z % POT[h]) in datos for h in range(17))


def tritos(datos):
    return max((h for h, _ in datos), default=0)


def masa(datos):
    return F(sum(POT[16-h] for h, _ in datos), POT[16])


def filas(r):
    for h, v in sorted(mascara(tipo(r))):
        yield h, (v-r//9)*pow(2, -16, POT[h]) % POT[h]


def contraste(r):
    """En el último trito tiene que diferir algún par de índices."""
    datos = mascara(tipo(r))
    h = tritos(datos)
    if not h:
        return None
    for j, v in filas(r):
        if j == h:
            for w in (v+POT[h-1], v+2*POT[h-1]):
                a, b = r+M*v, r+M*w
                if cubre(datos, b//9):
                    continue
                assert R["vecinos"](a) and not R["vecinos"](b)
                return v, w
    raise AssertionError("No se detectó la última cifra")


def verifica():
    assert len(PREFIJOS) == 230 and len(REP) == 20
    for rs in PREFIJOS.values():
        a = tipo(rs[0])
        assert all(tipo(r) == a for r in rs)
        assert calcular(rs[0]) == mascara(a)
    assert len({masa(mascara(a)) for a in REP}) == len(REP)
    print("Padres", len(PADRES), "prefijos", len(PREFIJOS), "modelos", len(REP))
    print("Clase, racha truncada, padres, ejemplo, tritos, partes, numerador, denominador, porcentaje, contraste")
    t = F(0)
    for a, r in sorted(REP.items()):
        d = mascara(a)
        m = masa(d)
        t += CUENTA[a]*m
        h = tritos(d)
        assert (m*POT[h]).denominator == 1
        print(*a, CUENTA[a], r, h, len(d), m*POT[h], POT[h], pct(m), contraste(r))
    t /= len(PADRES)
    print("Proporción en el árbol completo", t, "porcentaje", pct(t))
    for r in PADRES:
        if G[r][1] == 16:
            print("Peso 16", r, "tipo", tipo(r), "porcentaje", pct(masa(mascara(tipo(r)))))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padre", type=int)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--indice", type=int)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    o = p.parse_args()
    if not __debug__:
        p.error("Se requieren las comprobaciones de Python")
    r = o.padre
    if r is None and o.indice is None and not o.tabla:
        verifica()
    elif r not in G or (o.indice is not None and o.indice < 0):
        p.error("Se necesita un padre y, si se usa, un índice natural")
    elif o.tabla:
        print("padre,tritos,resto,paso")
        for h, v in filas(r):
            print(r, h, v, POT[h], sep=",")
    else:
        d = mascara(tipo(r))
        print("Padre", r, "tipo", tipo(r), "modelo", REP[tipo(r)])
        print("Período mínimo", POT[tritos(d)], "porcentaje de descartes", pct(masa(d)))
        if o.indice is not None:
            x = r + M*o.indice
            assert bool(R["vecinos"](x)) == cubre(d, x//9)
            R["muestra"](x, False)


if __name__ == "__main__":
    main()
