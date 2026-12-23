"""R55. Proporción exacta de descartes en la red de 14 y 28.

--padre R da la cuenta en un período mínimo.
--tabla produce un CSV para los 6800 padres.
Sin opciones se imprimen los datos de las recurrencias y los 39 representantes.
Las cantidades se calculan con enteros y fracciones, la última columna es decimal.
"""
import argparse
from collections import Counter
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import runpy
import sys

B = runpy.run_path(str(Path(__file__).with_name("CodexBPatrones.py")))
C, U, I, PADRES, EMITE, CLASES, AJUSTE, MODELO, MODELOS, GRUPOS, ADMITE = (
    B[n] for n in ("C", "U", "I", "PADRES", "EMITE", "CLASES", "AJUSTE",
                   "MODELO", "MODELOS", "GRUPOS", "ADMITE"))
CORTE, PERIODO, CRUCES = (C[n] for n in ("corte", "periodo", "CRUCES"))
COLUMNAS = set(U["COLUMNA"])
LARGO = {i: tuple(r for r in PADRES if i not in COLUMNAS or r not in EMITE) for i in CLASES}
CORTO = B["CORTOS"]
ANTERIORES = {t for ts in CRUCES.values() for t in ts}
CABECERAS = len(PADRES)//len(CLASES)
DOS, TRES = 2**14, 3**9


def p(r):
    return I[r][1]


def porcentaje(d):
    with localcontext() as c:
        c.prec = 35
        return f"{Decimal(d.numerator)*100/Decimal(d.denominator):.16f}"


def masa(r, pasos):
    return Q(1, 3**(p(r)+(7 if pasos == 28 else -2)))


def entradas():
    """Un destino por clase. Las colisiones se calculan en el índice del destino."""
    i0, doble, j = {}, {}, Counter()
    for i in CLASES:
        s = B["PRIMERO"][i]
        cortas = {}
        for r in CORTO[i]:
            g = U["corta"](r, s)
            assert g.h == p(r)-2 and g.h in (9, 10, 11)
            assert (g.h, g.v) not in cortas
            cortas[g.h, g.v] = r
        juntas = {}
        for t in LARGO[i]:
            e = U["R"]["enlace"](t, s)
            assert e.h == p(t)+7
            choques = [cortas[h, e.v % 3**h] for h in (9, 10, 11)
                       if (h, e.v % 3**h) in cortas]
            if choques:
                r, = choques
                juntas[t] = r
                j[r] += Q(1, 3**(e.h-(p(r)-2)))
                assert ((i == 0 and p(r) == 12 and p(t) >= 12)
                        or (i in COLUMNAS and p(r) == 11))
        doble[i] = sum((masa(t, 28) for t in juntas), Q(0))
        i0[i] = (sum(masa(t, 28) for t in LARGO[i])
                 + sum(masa(t, 14) for t in CORTO[i]) - doble[i])
    # Intersección con una entrada al propio origen corto.
    assert set(j) == B["ESPECIALES"] | set(C["CUATRO"])
    assert len(ANTERIORES) == sum(map(len, CRUCES.values())) == 720
    j[33279] -= sum(masa(t, 28) for t in ANTERIORES)
    assert all(0 < f < 1 for f in j.values())
    return i0, doble, j


I0, DOBLE, J = entradas()


@lru_cache(None)
def libre(i, n):
    """Todas las llegadas hasta aquí usan peso once y no pasan de n unidades."""
    f = 1-I0[i]
    if n >= 1:
        f += sum(masa(t, 14)*libre(t % 9, n-1) for t in CORTO[i] if p(t) == 11)
        if i in COLUMNAS:
            f -= DOBLE[i]
    if n >= 2:
        f += sum(masa(t, 28)*libre(t % 9, n-2) for t in LARGO[i] if p(t) == 11)
    assert 0 <= f <= 1
    return f


def opuestas():
    a0 = Counter()
    for a, ts in CRUCES.items():
        assert a not in EMITE and p(a) >= 13
        for t in ts:
            h = p(t)-p(a)+10
            assert 8 <= h <= 11 and (h == 8) == (t in ADMITE)
            f = 1-libre(t % 9, 4) if h == 8 else 1
            a0[a] += Q(CABECERAS, DOS**2 * 3**h)*f
    return a0


def prefijos():
    """Se cuentan palabras abiertas por etiqueta inicial, sin recorrerlas."""
    assert not (ANTERIORES & EMITE.keys())
    assert 33279 not in ADMITE and p(33279) == 12
    todos = [Counter({r: 1 for r in ADMITE})]
    cortos = [Counter()]
    for n in range(1, 5):
        primero14, total = Counter(), Counter()
        u = {i: sum(todos[n-1][s] for s in PADRES if s % 9 == i) for i in CLASES}
        v = {i: sum(todos[n-2][s] for s in PADRES if s % 9 == i) if n >= 2 else 0
             for i in CLASES}
        for r in PADRES:
            if p(r) != 11:
                continue
            if r in EMITE:
                primero14[r] = u[EMITE[r]]
            total[r] = primero14[r] + sum(v[i] for i in CLASES
                                          if r not in EMITE or i not in COLUMNAS)
        todos.append(total)
        cortos.append(primero14)
    return todos, cortos


A = opuestas()
N, S = prefijos()


def caminos(r, tabla):
    return sum(Q(CABECERAS * tabla[n][r], DOS**(n+3)) for n in range(5))


@lru_cache(None)
def cuenta(r):
    """Partición disjunta por entrada, camino, competencia y rama opuesta."""
    previo = I0[r % 9]
    c = caminos(r, N)
    cs = caminos(r, S)
    salida = Q(CABECERAS, DOS) if r in EMITE else Q(0)
    assert c >= cs and salida >= cs
    partes = (previo, (1-previo)*c, (salida-cs)*J[r], A[r])
    assert all((f*PERIODO(r)).denominator == 1 for f in partes)
    assert 0 < sum(partes) < 1
    return partes


def promedio():
    return tuple(sum(v)/len(PADRES) for v in zip(*(cuenta(r) for r in PADRES)))


def fila(r):
    d = PERIODO(r)
    n = [int(d*f) for f in cuenta(r)]
    return (r, MODELO[r], *CORTE(r), d, *n, sum(n), d-sum(n))


def muestra(r):
    x = fila(r)
    print("Padre", r, "modelo", MODELO[r], "bits", x[2], "tritos", x[3])
    print("Período", x[4], "índices")
    for nombre, n in zip(("Entrada", "Camino", "Competencia", "Opuesta",
                          "Total descartado", "Mínimos de la red"), x[5:]):
        print(nombre, n, "proporción", Q(n, x[4]), "porcentaje", porcentaje(Q(n, x[4])))


def verifica():
    assert len(PADRES) == 6800 and CABECERAS == 1360
    print("Clase, entradas de 14 y de 28 indivisibles, intersección y unión")
    for i in CLASES:
        print(i, len(CORTO[i]), len(LARGO[i]), DOBLE[i], I0[i])
    print("Competencia a la salida sin entrada al viajero, condicionada a que sale en 14")
    for r, j in sorted(J.items()):
        print(r, j)
    print("Unidades, prefijos, de ellos con primera pieza de 14, suma de las cinco fracciones libres")
    for n in range(5):
        print(n, sum(N[n].values()), sum(S[n].values()), sum(libre(i, n) for i in CLASES))
    print("Modelo, padres, proporción de descartes y porcentaje")
    for r in MODELOS:
        g = GRUPOS[B["grupo"](r)]
        assert all(cuenta(s) == cuenta(r) for s in g)
        m = sum(cuenta(r))
        print(r, len(g), m, porcentaje(m))
    m = promedio()
    print("Proporciones distintas", len({sum(cuenta(r)) for r in PADRES}))
    for t, d in zip(("Entrada", "Camino", "Competencia", "Opuesta", "Total", "Mínimos"),
                    (*m, sum(m), 1-sum(m))):
        print(t, d, porcentaje(d))
    print("Porcentaje de descartes explicado por entrada", porcentaje(m[0]/sum(m)))
    for t, f in (("Menor", min), ("Mayor", max)):
        d = f(sum(cuenta(r)) for r in MODELOS)
        print(t, "porcentaje de descartes", porcentaje(d), "en los modelos",
              [r for r in MODELOS if sum(cuenta(r)) == d])


def main():
    p0 = argparse.ArgumentParser(description=__doc__)
    g = p0.add_mutually_exclusive_group()
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--padre", type=int)
    a = p0.parse_args()
    if not __debug__:
        p0.error("Ejecutar sin -O para conservar las comprobaciones")
    if a.tabla:
        salida = csv.writer(sys.stdout, lineterminator="\n")
        salida.writerow(("padre", "modelo", "bits", "tritos", "periodo", "entrada",
                         "camino", "competencia", "opuesta", "descartados", "minimos"))
        salida.writerows(fila(r) for r in PADRES)
    elif a.padre is None:
        verifica()
    elif a.padre in I:
        muestra(a.padre)
    else:
        p0.error("Padre desconocido")


if __name__ == "__main__":
    main()
