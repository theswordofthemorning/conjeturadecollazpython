"""Tres formas independientes de determinar la lista de pendientes.
Alturas del atajo, empezando en cero. Ninguna tabla alimenta a las otras.
"""

import argparse
import csv
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def por_componentes(tope):
    """Se incorporan sitios, uniendo sus aristas en el grafo sin orientación.
    Cada componente conserva su mínimo y si ya contiene un ciclo.
    """
    enlace = list(range(tope+1))
    cerrada = bytearray(tope+1)
    activos = set()
    retiros = {}
    ciclos = set()

    def raiz(x):
        while enlace[x] != x:
            enlace[x] = enlace[enlace[x]]
            x = enlace[x]
        return x

    def unir(a, b, techo, fuera):
        u, v = sorted((raiz(a), raiz(b)))
        if u == v:
            assert not cerrada[u]
            activos.remove(u)
            fuera.append(u)
            cerrada[u] = 1
            ciclos.add(techo)
            return
        assert not (cerrada[u] and cerrada[v])
        if cerrada[v]:
            activos.remove(u)
            fuera.append(u)
        else:
            activos.remove(v)
            fuera.append(v)
        cerrada[u] |= cerrada[v]
        enlace[v] = u

    for b in range(1, tope+1):
        activos.add(b)
        fuera = []
        if not b % 2:
            unir(b, b//2, b, fuera)
        if b % 3 == 2:
            unir((2*b-1)//3, b, b, fuera)
        viejos = [z for z in fuera if z != b]
        assert len(viejos) == int(b % 6 == 2)
        assert (b in activos) == (b % 6 in (1, 3))
        if viejos:
            x, = viejos
            assert x not in retiros and x % 6 in (1, 3)
            retiros[x] = b
        assert len(activos) == (b+5)//6 + (b+3)//6 - (b+4)//6
    return retiros, activos, ciclos


def por_salidas(tope):
    """Lectura literal de la primera salida de cada entero a cada altura."""
    viejos = set()
    retiros = {}
    ciclos = set()
    for b in range(1, tope+1):
        minimo = {}
        for x in range(1, b+1):
            z = x
            ruta = set()
            while z <= b and z not in ruta:
                ruta.add(z)
                z = z//2 if not (z & 1) else z + (z+1)//2
            if z > b:
                minimo.setdefault(z, x)
            if x == b and z == b:
                ciclos.add(b)
        activos = set(minimo.values())
        for x in viejos-activos:
            assert x not in retiros
            retiros[x] = b
        viejos = activos
    return retiros, viejos, ciclos


def por_caminos(tope, seleccion):
    """Incorpora orígenes, no techos. Minimiza la altura máxima en los
    dos tramos hasta una reunión, admitiendo también una repetición propia.
    """
    ausente = tope+1
    llegada = [ausente]*(tope+1)
    retiros = {}
    activos = set()
    ciclos = set()
    casos = {}
    for x in range(1, tope+1):
        vistos = {}
        y, alto = x, 0
        mejor = (ausente, 0, 0)
        while y <= tope and y not in vistos:
            h = len(vistos)
            alto = max(alto, y)
            vistos[y] = (h, alto)
            mejor = min(mejor, (max(alto, llegada[y]), h, y))
            y = paso(y)
        if y in vistos:
            mejor = min(mejor, (alto, len(vistos), y))
            ciclos.add(max(list(vistos)[vistos[y][0]:]))
        if x % 6 in (1, 3):
            b, h, v = mejor
            if b <= tope:
                retiros[x] = b
            else:
                activos.add(x)
            if x in seleccion:
                casos[x] = (b, h, v) if b <= tope else (None, None, None)
        for z, (_, l) in vistos.items():
            llegada[z] = min(llegada[z], l)
    return (retiros, activos, ciclos), casos


def comprueba(tope, literal):
    seleccion = {1, 3, 7, 9, 13, 19, 25, 27, 31, 39, 159, 327, 703, 937, 1249, 1665}
    largo = por_componentes(tope)
    corto = por_salidas(literal)
    assert corto == por_componentes(literal)
    otra, ejemplos = por_caminos(tope, seleccion)
    assert largo == otra
    retiros, activos, ciclos = largo
    assert len(retiros) == (tope+4)//6
    print("Alturas por componentes y por caminos", tope, "por salidas", literal, file=sys.stderr)
    print("Pendientes", len(activos), "retirados", len(retiros), "cimas de ciclo",
          sorted(ciclos), file=sys.stderr)
    for x, b in retiros.items():
        n, k = b//2, (b-2)//6
        assert b == 6*k+2 and 3*x+1 <= 4*n
        assert (k % 3 != 1) == (x == 4*k+1)
        if k % 3 == 1:
            t = k//3
            assert n == 9*t+4
            if t % 4 == 3:
                assert x == n
            else:
                assert x <= 8*t+3
                if t % 3 == 0:
                    assert x == 8*t+3
        assert 3*x+1 == 2*b or x == n and x % 36 == 31 or 9*x+5 <= 4*b
    # n_F se toma de la otra comparación. Sus primeros encuentros se
    # verifican por dos recorridos en CodexBFilas, aquí sólo se coteja el nexo.
    with (BASE / "evidencia/CodexBFilas.csv").open(encoding="utf8") as datos:
        nf = {int(r["x"]): int(r["n"]) for r in csv.DictReader(datos)}
    nf[1] = 1
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["x", "techo", "n_G", "n_F", "fecha_x_a_techo_minimo", "sitio_a_techo_minimo"])
    for x in sorted(ejemplos):
        b, h, y = ejemplos[x]
        if b is None:
            continue
        assert nf.get(x, 0) <= 2*b
        w.writerow([x, b, b//2, nf.get(x), h, y])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--techo", type=int, default=125252)
    p.add_argument("--literal", type=int, default=240)
    a = p.parse_args()
    if not __debug__ or not 1 <= a.literal <= a.techo:
        raise ValueError("Ejecutar con controles y con 1 ≤ literal ≤ techo")
    comprueba(a.techo, a.literal)


if __name__ == "__main__":
    principal()
