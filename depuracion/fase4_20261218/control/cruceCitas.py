"""Cruce de la precisión creciente con las citas en 5 y 6800 casas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import csv
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ganancia import camino, filas
from persisten import fisico
from creciente import hijos
from resumen import presentar


def visita(j, w, c, d):
    # Deshacer un paso a la vez y comparar con la pendiente original.
    # Aun sin pares, los d-a impares restantes no siempre bastan.
    assert 13+d <= w and j <= 46 and d <= 23
    pila = [(c,0,0)]
    while pila:
        y, a, l = pila.pop()
        if 3**(w-a) < 2**(j-l):
            return True
        if a == d or y%3 == 0 or 3**(w-d)*2**(l+d-a) >= 2**j:
            continue
        if y%3 == 2:
            pila.append(((2*y-1)//3, a+1, l+1))
        pila.append((2*y, a, l+1))
    return False


@lru_cache(None)
def queda(j, w, c, s, d):
    return not (visita(j, w, c, d) or
                (visita(j, w+1, 3*c+c%3, d+1) if s else visita(j, w-1, c//3, d-1)))


@lru_cache(None)
def sigue(j, w, c, s, d, D):
    if not queda(j, w, c, s, d):
        return 0
    if j == 46:
        return 1
    return sum(sigue(j+1, *a, D) for a in hijos(w,c,s,d,D))


def cinco(D, cortes):
    por_k = Counter()
    iguales = {}
    for fila in filas(cortes):
        r, k = fila["r"], fila["k"]
        if k < 3:
            assert fila["libres"] == 0
            continue
        sitios = camino(r, k)
        w30 = sitios[30][0]
        cant = 0
        for final in (0,1):
            s = final
            for j in reversed(range(30, len(sitios))):
                w, x = sitios[j]
                if j+1 != len(sitios) and x%3 == 1:
                    s = x%2
                d = min(D,6+w-w30)
                c = x%3**d
                if not queda(j,w,c,s,d):
                    break
            else:
                assert s == int(k>=4)
                w, x = sitios[-1]
                d = min(D,6+w-w30)
                entradas = sigue(len(sitios)-1, w, x%3**d, final, d, D)
                assert final == 1
                cant += entradas
                por_k[k] += fila["signo"+str(s)]*entradas
        assert iguales.setdefault(k, cant) == cant
    print("D",D,"terminaciones en cada una de las cinco",sorted(iguales.items()))
    return sum(por_k.values())


def ciudad(D, tabla):
    casas = set()
    incrementos = Counter()
    for fila in filas(tabla):
        r, w16, d, t14, w30, c30, _, m1 = fila.values()
        if m1 == 0:
            continue
        for k in range((25-d)//3+1, (32-d)//3+1):
            j0 = 16+d+3*k
            for j,t,x,w in fisico(r,d,w16,k,46):
                assert t%2**14 == t14
                if j == 30:
                    assert w == w30 and x%729 == c30
                e = min(D, 6+w-w30)
                if not queda(j, w, x%3**e, int(j<=j0), e):
                    break
            else:
                q = Fraction(m1, 589824*3**14*2**(d+3*k+5))
                if j0 >= 46:
                    q *= Fraction(8,7)
                incrementos[w16,k] += q
                casas.add(r)
    print("D",D,"casas con ganancia",len(casas),"clases",sorted(incrementos))
    return sum(incrementos.values(),Fraction(0))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("cinco","ciudad","restos"):
        p.add_argument("--"+nombre,type=Path,required=True)
    args = p.parse_args()
    for dato in filas(args.restos):
        D = dato["D"]
        if D not in (6,22) or dato["j"] != 46:
            continue
        a = cinco(D, args.cinco)
        b = ciudad(D, args.ciudad)
        if D == 6:
            assert a == 59101046781 and b == Fraction(5942576603,14136003922769290985472)
        print("D",D,"cinco en unidades",a,"ciudad en fracción",b)
        q = 1-Fraction(dato["resto"]-a, 589824*2**31*3**14)+b
        print("D",D,"global",q,"porcentaje",presentar(100*q))
