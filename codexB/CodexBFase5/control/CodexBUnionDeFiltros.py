"""R64. Intersección y unión exactas de dos motivos para descartar.

Se pregunta si el punto no es mínimo en alguna de las dos redes por
separado. No se cuenta la clausura de su unión. --padre R da el cambio
de índice para trasladar la decisión conjunta. --tabla lo da en CSV.
"""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE/"CodexBVeintePatrones.py"))
O = runpy.run_path(str(HERE/"CodexBContrasteDeMasas.py"))
U = runpy.run_path(str(HERE/"CodexBPatrones.py"))
PADRES, G, M, T, mascara, tipo, pct, masa = (
    V[n] for n in ("PADRES", "G", "M", "POT", "mascara", "tipo", "pct", "masa"))
SELLO, UC, EXCESO = (O[n] for n in ("sello", "UC", "MAL"))
B = 1 << 14
assert PADRES == O["R"] == U["PADRES"] and all(G[r] == U["I"][r] for r in PADRES)
assert all(G[r] == (O["G"][r], O["P"][r]) for r in PADRES)


@lru_cache(None)
def nueva(a):
    """Coordenada entera del sello de R53 dividido por 27."""
    return {(h, (SELLO(a[0])+4096*v) % T[h]) for h, v in mascara(a)}


def forma(a, m, k):
    """Decide si la entrada de m tritos está cubierta, disjunta o partida."""
    datos = nueva(a)
    if any((l, k % T[l]) in datos for l in range(min(14, m)+1)):
        return "toda"
    if m < 14 and any(z % T[m] == k for h, z in datos if h > m):
        return "parte"
    return "nada"


@lru_cache(None)
def directas(a):
    pesos = Counter()
    for m, k in UC[a[0]][0]:
        caso = forma(a, m, k)
        assert caso != "parte"
        if caso == "toda":
            pesos[m] += 1
    return sum((Q(n, T[h]) for h, n in pesos.items()), Q(0))


def competencias():
    """En cada padre emisor, todas las coincidencias tienen la misma respuesta."""
    clase = {}
    for _, datos in UC.values():
        for s, _, _, m, k in datos:
            f = forma(tipo(s), m, k)
            assert f != "parte" and clase.setdefault(s, f) == f
    assert all(clase[r] == "toda" for r in U["ESPECIALES"])
    return clase


J = competencias()


def recorta(t, cubiertas):
    """Se han gastado ocho tritos en la rama opuesta.
    Trasladar los restantes al sello del rival antes del último tramo.
    Una entrada antigua cuesta al menos nueve tritos, luego al fijarla
    la parte nueva ya está determinada.
    """
    i = t % 9

    def sirve(h, k):
        assert h >= 9 and all(0 < m <= 6 for m, _ in cubiertas)
        indice = (k-SELLO(t))*pow(2, -28, T[6]) % T[6]
        return any(indice % T[m] == c for m, c in cubiertas)

    f = Q(0)
    for (h, k), s in O["C"][i].items():
        if sirve(h, k):
            f += (1 if G[s][1] > 11 else EXCESO[3][s % 9])*Q(1, T[h])
    for (h, k), s in O["L"].items():
        if (i, s) in O["COMUNES"] and (s in O["E"] and i in (1, 3, 7) or i == 0):
            continue
        if sirve(h, k):
            f += (1 if G[s][1] > 11 else EXCESO[2][s % 9])*Q(1, T[h])
    assert 0 <= f <= EXCESO[4][i]
    return f


def opuestas():
    datos = Counter()
    casos = Counter()
    parciales = {}
    for a, ts in U["C"]["CRUCES"].items():
        c, d = {5147: (27, 35), 28415: (81, 77), 31847: (27, 31)}[a % 65536]
        for t in ts:
            g, p = G[t]
            y, e = divmod(4*g-d-c*a, 9*c)
            assert e == 0
            m = p-(3 if c == 27 else 4)
            z = SELLO(a)+4096*y
            f = forma(tipo(a), m, z % T[m])
            casos[m, f] += 1
            if f == "nada":
                continue
            if f == "toda":
                v = EXCESO[4][t % 9] if m == 8 else 1
            else:
                assert m == 8
                # Al crecer el índice del rival, el sello del opuesto
                # crece en 2^14 por 3^m.
                trozos = [(h-m, ((b-z)//T[m])*pow(B, -1, T[h-m]) % T[h-m])
                          for h, b in nueva(tipo(a)) if h > m and (b-z) % T[m] == 0]
                v = recorta(t, trozos)
                parciales[a, t] = v
            datos[a] += v*Q(1360, T[m]*B**2)
    assert sum(casos.values()) == 720
    return datos, casos, parciales


A, CASOS, PARCIALES = opuestas()


@lru_cache(None)
def cuenta(r):
    """Antigua, nueva, cuatro intersecciones, común, sólo nueva, sólo antigua y unión."""
    a = tipo(r)
    i, c, j, o = O["cuenta"](r)
    n = masa(mascara(a))
    d = directas(a)
    x = (d, (n-d)*c/(1-i), j if J.get(r) == "toda" else Q(0), A[r])
    assert all(0 <= z <= w for z, w in zip(x, (i, c, j, o))) and sum(x) <= n
    v = i+c+j+o
    return v, n, *x, sum(x), n-sum(x), v-sum(x), v+n-sum(x)


def pareja(r):
    return U["MODELO"][r], tipo(r)


def conjunto(r):
    m, a = pareja(r)
    # La diferencia por competencia en los seis especiales siempre
    # está cubierta por 16. El resto de causas se transporta como en R53.
    return {308863: 91, 112255: 11199}.get(m, m), a


GRUPOS = defaultdict(list)
for padre in PADRES:
    GRUPOS[conjunto(padre)].append(padre)
MODELO = {r: min(l) for l in GRUPOS.values() for r in l}


def cambio(r, s):
    if conjunto(r) != conjunto(s):
        raise ValueError("No hay traslado entre esos patrones")
    if r == s:
        return 0
    assert tipo(r) == tipo(s) and r % 9 == s % 9
    u = (G[r][0]-G[s][0])*pow(3, -2-G[s][1], 1 << 98) % (1 << 98)
    v = (r-s)//9*pow(2, -16, T[23]) % T[23]
    d = v+T[23]*((u-v)*pow(3, -23, 1 << 98) % (1 << 98))
    assert (SELLO(r)-SELLO(s)-(d << 28)) % T[23] == 0
    assert (r-s-M*d) % T[16] == 0
    assert U["corte"](r) == U["corte"](s)
    if U["corte"](r)[0]:
        assert G[r][1] == G[s][1]
        assert (G[r][0]-G[s][0]-T[2+G[s][1]]*d) % (1 << 98) == 0
    return d % U["periodo"](s)


def descarta(x):
    return V["cubre"](mascara(tipo(x)), x//9) or U["busca"](x) is not None


def fila(r):
    s = MODELO[r]
    return r, U["MODELO"][r], V["REP"][tipo(r)], s, cambio(r, s), cuenta(r)[-1]


CAMPOS = ("Anterior", "Ventana de 16", "Entrada", "Camino", "Competencia", "Opuesta",
          "Común", "Sólo ventana de 16", "Sólo anterior", "Unión")


def resumen(datos):
    for nombre, f in zip(CAMPOS, datos):
        print(nombre, f, pct(f))


def verifica():
    assert len(GRUPOS) == len({cuenta(r)[-1] for r in PADRES}) == 113
    assert len({pareja(r) for r in PADRES}) == 115
    for r in PADRES:
        s = MODELO[r]
        assert cuenta(s)[-1] == cuenta(r)[-1]
        assert (cambio(r, s)+cambio(s, r)) % U["periodo"](r) == 0
    pruebas = 0
    for r in sorted(U["ESPECIALES"]):
        s = MODELO[r]
        if r == s:
            s = next(t for t in GRUPOS[conjunto(r)] if t not in U["ESPECIALES"])
        d = cambio(r, s)
        for u in U["casos"](r):
            assert descarta(r+M*u) == descarta(s+M*(u+d))
            pruebas += 1
    print("Dos veredictos", len({pareja(r) for r in PADRES}), "un solo veredicto", len(GRUPOS))
    print("Comprobaciones dirigidas en los seis especiales", pruebas)
    print("Opuestas", sorted(CASOS.items()))
    for (a, t), f in sorted(PARCIALES.items()):
        print("Parcial en opuesta", a, "con", t, f)
    datos = tuple(sum(col)/len(PADRES) for col in zip(*(cuenta(r) for r in PADRES)))
    assert datos[0]+datos[1]-datos[6] == datos[-1]
    resumen(datos)
    print("Cociente de las proporciones", datos[-1]/datos[0], float(datos[-1]/datos[0]))
    print("Padres con mejora estricta", sum(cuenta(r)[7] > 0 for r in PADRES))
    for r in PADRES:
        if G[r][1] == 16:
            a = cuenta(r)
            print("Peso 16", r, "anterior, adicional, unión", pct(a[0]), pct(a[7]), pct(a[9]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    a = p.add_mutually_exclusive_group()
    a.add_argument("--padre", type=int)
    a.add_argument("--tabla", action="store_true")
    p.add_argument("--indice", type=int)
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    o = p.parse_args()
    if not __debug__:
        p.error("Usar Python con las comprobaciones activadas")
    if o.indice is not None and (o.padre is None or o.indice < 0):
        p.error("Se necesita un padre y un índice no negativo")
    if o.tabla:
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(("padre", "anterior", "ventana16", "conjunto", "suma", "proporcion"))
        w.writerows(fila(r) for r in PADRES)
    elif o.padre is None:
        verifica()
    elif o.padre in G:
        r, a, b, s, d, _ = fila(o.padre)
        print("Padre", r, "modelos", a, b, "conjunto", s, "suma", d)
        resumen(cuenta(r))
        if o.indice is not None:
            x = r+M*o.indice
            y = s+M*(o.indice+d)
            assert descarta(x) == descarta(y)
            print("Descarta", x, y, descarta(x))
            V["R"]["muestra"](x, True)
    else:
        p.error("Padre desconocido")


if __name__ == "__main__":
    main()
