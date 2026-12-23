"""R63. Encuentros entre dos viajeros de los 6800 padres en sus tramos 0 a 16.

Ejemplos
  --entero 13893631
  --padre 327679 --indice 23 --combinar

En modo normal devuelve el mínimo de la componente de 16. Con --combinar
alterna descensos de 16 y de la red de 14 y 28 hasta que ninguno sirve.
Ese último resultado es mínimo en cada red por separado. La unión de
ambas relaciones puede conectar con otros puntos.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import runpy
import sys

RED = runpy.run_path(str(Path(__file__).with_name("CodexBRedCorta.py")))
M, Recta = RED["M"], RED["Recta"]
PADRES, G, traza = (RED["R"][n] for n in ("PADRES", "ORIGEN", "trazo"))
CORTES = tuple(sorted({p for _, p in G.values()}))
INV = {(p, g): s for s, (g, p) in G.items()}
assert M == 589824 and len(INV) == len(G) == 6800
assert all(0 < g < 3**(2+p) for g, p in G.values())


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def previo(z):
    """Inversa de la fecha 16, si existe, dentro de los 6800 padres."""
    for p in CORTES:
        t, g = divmod(z, 3**(p+2))
        s = INV.get((p, g))
        if s is not None:
            return s + M*t
    return None


@dataclass(frozen=True)
class Paso:
    origen: Recta
    menor: Recta
    fecha: int
    primera: int

    def aplica(self, x):
        return self.menor.en(self.origen.fila(x))

    def verifica(self, x):
        y = self.aplica(x)
        i, j = self.primera, self.fecha
        assert 0 <= i <= j <= 10 and 0 < y < x
        assert traza(x, j)[0] == traza(y, 16)[0]
        assert traza(x, i)[0] == traza(y, 16-j+i)[0]
        if i:
            assert traza(x, i-1)[0] != traza(y, 15-j+i)[0]


def primer_punto(x, y, j):
    z = traza(y, 16-j)[0]
    for i in range(j+1):
        if x == z:
            return i
        x, z = T(x), T(z)
    raise AssertionError("Falta la reunión")


def formula(x, y, j, w):
    """Dos progresiones con el mismo número de fila y encuentros sincronizados."""
    r, s = x % M, y % M
    h, b = G[s][1]-w, 16-j
    assert 4 <= h <= 16 and 2**b < 3**h
    n, v = divmod(x//M, 3**h)
    f, a = divmod(y//M, 1 << b)
    assert n == f
    paso = Paso(Recta(r, v, 0, h), Recta(s, a, b, 0), j, primer_punto(x, y, j))
    assert paso.aplica(x) == y
    paso.verifica(paso.origen.en(0))
    paso.verifica(paso.origen.en(1))
    return paso


def vecinos(x):
    """Por fecha ascendente, que también es orden creciente de los menores."""
    if x <= 0 or x % M not in G:
        raise ValueError("Se necesita un viajero de los 6800 padres")
    z, w = x, 0
    hallados = []
    for j in range(11):
        y = previo(z)
        if y is not None:
            assert 0 < y < x
            p = formula(x, y, j, w)
            if hallados:
                q = hallados[0]
                assert len(hallados) == 1 and q.primera == p.primera
                assert q.aplica(x) < y and q.fecha+6 <= j
                assert traza(q.aplica(x), 16)[0] == traza(y, 16-j+q.fecha)[0]
            hallados.append(p)
        w += z % 2
        z = T(z)
    return hallados


def camino(x, combinar=False):
    while True:
        vecinos_x = vecinos(x)
        p = vecinos_x[0] if vecinos_x else RED["elige"](x) if combinar else None
        if p is None:
            return
        y = p.aplica(x)
        assert 0 < y < x and y % M in G
        yield x, y, p
        x = y


def reduce(x, combinar=False):
    for _, y, _ in camino(x, combinar):
        x = y
    return x


def descripcion(f):
    return (f"P_{f.r}({f.u}+{f.paso}n) [{f.b} bits, {f.h} tritos]")


def muestra(x, combinar):
    print("Viajero", x, "padre", x % M, "índice", x//M)
    print("Mínimo en las 39 plantillas", "sí" if RED["elige"](x) is None else "no")
    print("Vecinos menores a 16", *(p.aplica(x) for p in vecinos(x)))
    u = x
    for a, u, p in camino(x, combinar):
        print(a, "→", u, "fila", p.origen.fila(a))
        print(" ", descripcion(p.origen), "→", descripcion(p.menor))
        if isinstance(p, Paso):
            i = p.primera
            print("  Primera cita", i, 16-p.fecha+i, "en", traza(a, i)[0])
        else:
            print("  Red de 14 y 28, punto común", p.comun.en(p.origen.fila(a)))
    print("Mínimo en ambas redes por separado" if combinar else "Mínimo a 16", u)


def verifica():
    # Se cubren todos los prefijos posibles a cada fecha y los 6800 padres
    # de la otra rama. Las filas se recuperan por la inversa de T^16.
    total = dobles = 0
    for s, (g, p) in G.items():
        assert previo(g) == s
        assert previo(g+3**(p+2)) == s+M
    for r in {x % (9 << 10): x for x in reversed(PADRES)}.values():
        for j in range(11):
            z, w, _ = traza(r, j)
            q = 3**(2+w)
            for s, (g, p) in candidatas(w, z % q):
                h = p-w
                v = ((g-z)//q)*pow(2, j-16, 3**h) % 3**h
                x = r + M*v
                hallados = vecinos(x)
                assert any(f.fecha == j and f.menor.r == s for f in hallados)
                if len(hallados) == 2:
                    dobles += 1
                    a, b = hallados
                    y = b.aplica(x)
                    assert any(f.aplica(y) == a.aplica(x) for f in vecinos(y))
                total += 1
    print("Inversiones en las dos primeras filas de los", len(G), "padres")
    print("Controles de contactos en los prefijos a diez bits", total)
    print("Controles en que el viajero ensayado tiene dos vecinos", dobles)
    for x in (13893631, 1703935, 1048575, 65535, 327679):
        muestra(x, True)


INDICE = {}


def candidatas(w, k):
    if w not in INDICE:
        d = {}
        for s, (g, p) in G.items():
            d.setdefault(g % 3**(w+2), []).append((s, (g, p)))
        INDICE[w] = d
    return INDICE[w].get(k, ())


def main():
    a = argparse.ArgumentParser(description=__doc__)
    v = a.add_mutually_exclusive_group()
    v.add_argument("--entero", type=int)
    v.add_argument("--padre", type=int)
    a.add_argument("--indice", type=int)
    a.add_argument("--combinar", action="store_true")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    o = a.parse_args()
    if not __debug__:
        a.error("Ejecutar sin -O para conservar las comprobaciones")
    if o.padre is not None:
        if o.padre not in G or o.indice is None or o.indice < 0:
            a.error("Se necesita un padre válido y un índice no negativo")
        muestra(o.padre + M*o.indice, o.combinar)
    elif o.indice is not None:
        a.error("--indice requiere --padre")
    elif o.entero is not None:
        if o.entero <= 0 or o.entero % M not in G:
            a.error("El entero debe pertenecer a los 6800 padres")
        muestra(o.entero, o.combinar)
    elif o.combinar:
        a.error("--combinar requiere un viajero")
    else:
        verifica()


if __name__ == "__main__":
    main()
