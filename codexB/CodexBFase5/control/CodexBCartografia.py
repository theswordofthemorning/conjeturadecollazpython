"""R103–104 y R108. Tres ramas por capas, con dos relojes y sin contar dos veces la cola.

python3 -IB control/CodexBCartografia.py 447 511 111 --hasta 65 --capas
python3 -IB control/CodexBCartografia.py 35655 33951 5247 --hasta 200
python3 -IB control/CodexBCartografia.py 159 8751 2811 --hasta 41 --vueltas
python3 -IB control/CodexBCartografia.py --tabla
"""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, zip_longest
from pathlib import Path
import runpy
import sys

B = Path(__file__).resolve().parent
D = runpy.run_path(str(B/"CodexBDistancia.py"))
T, W, M, entradas, traza = (D[k] for k in ("T", "W", "M", "entradas", "traza"))
assert __debug__


def rama(x, hasta=1024, vueltas=False):
    """(lugar T, impares acumulados). Se detiene en el 2 si no se solicitan vueltas."""
    if x < 1 or hasta < 0:
        raise ValueError("Se necesitan viajeros positivos y un plazo no negativo")
    p = 0
    puntos = []
    for _ in range(hasta+1):
        puntos.append((x, p))
        if x == 2 and not vueltas:
            break
        p += x % 2
        x = T(x)
    return puntos


def clasico(x, i):
    for _ in range(i):
        x = 3*x+1 if x % 2 else x//2
    return x


@dataclass(frozen=True)
class Contacto:
    x: int
    y: int
    i: int
    j: int
    p: int
    q: int
    z: int

    @property
    def vector(self):
        return self.i-self.j, self.p-self.q

    def posicion(self):
        """V clásica si hay dos entradas distintas. Un origen puede estar en la otra rama."""
        if self.i and self.j:
            a = traza(self.x, self.i-1)[0]
            b = traza(self.y, self.j-1)[0]
            if a != b:
                assert a % 2 != b % 2 and 2*self.z % 6 == 4
                u, v = self.i+self.p-1, self.j+self.q-1
                assert clasico(self.x, u) == 2*self.z == clasico(self.y, v)
                assert clasico(self.x, u-1) != clasico(self.y, v-1) or u == 0 or v == 0
                return "V", 2*self.z, u, v
            return "cola", self.z, self.i+self.p, self.j+self.q
        return "origen", self.z, self.i+self.p, self.j+self.q


def marca(x, i, y, j):
    z, p = traza(x, i)
    w, q = traza(y, j)
    assert w == z and min(i, j) >= 0
    return Contacto(x, y, i, j, p, q, z)


def triangula(u, v):
    assert u.y == v.x
    t = marca(u.x, u.i+max(0, v.i-u.j), v.y, v.j+max(0, u.j-v.i))
    assert t.vector == tuple(a+b for a, b in zip(u.vector, v.vector))
    return t


def cruces(a, b):
    """Una vez por diagonal, aun con vueltas. Al indexar todas las fechas de B,
    se preservan los desfases distintos que se vuelven visibles tras un ciclo.
    """
    por_z = {}
    for j, (z, q) in enumerate(b):
        por_z.setdefault(z, []).append((j, q))
    for i, (z, p) in enumerate(a):
        for j, q in por_z.get(z, ()):
            if i and j and a[i-1][0] == b[j-1][0]:
                continue
            yield Contacto(a[0][0], b[0][0], i, j, p, q, z)


def cuenta_ruta(x, y, n):
    r = D["busca"](x, y, 45, n)
    assert r.estado == "mínima" and len(r.pasos) == n
    total = marca(x, 0, x, 0)
    for t in r.pasos:
        total = triangula(total, marca(t.x, t.i, t.y, t.j))
    assert total.y == y
    return total


def describe(nombre, t):
    tipo, V, a, b = t.posicion()
    return (f"{nombre}   T({t.i},{t.j}) = {t.z}   impares ({t.p},{t.q})"
            f"   Δ {t.vector}   {tipo} {V}   clásico ({a},{b})")


def mapa(xs, hasta, vueltas=False, capas=False):
    nombres = "ABC"
    ramas = [rama(x, hasta, vueltas) for x in xs]
    for u, x, a in zip(nombres, xs, ramas):
        t, r = divmod(x, M)
        sitio = f"P_{r}({t})" if r in W else "fuera de W"
        print(f"{u} = {x}    {sitio}    última capa {len(a)-1}")
    if capas:
        print("Capa   A [impares]    B [impares]    C [impares]")
        for i, fila in enumerate(zip_longest(*ramas)):
            print(i, *("-" if p is None else f"{p[0]} [{p[1]}]" for p in fila), sep="   ")
    elegidos = {}
    for i, j in combinations(range(3), 2):
        nombre = nombres[i]+nombres[j]
        for t in cruces(ramas[i], ramas[j]):
            elegidos.setdefault(nombre, t)
            print(describe(nombre, t))
        if nombre not in elegidos:
            print(nombre, "sin contacto dentro del corte")
    if "AB" in elegidos and "BC" in elegidos:
        c = triangula(elegidos["AB"], elegidos["BC"])
        print(describe("AC por B", c))
        if max(c.i, c.j) > hasta:
            print("El enlace compuesto sale del corte visible")
        if "AC" in elegidos:
            d = elegidos["AC"]
            print("Diferencia entre rutas", (c.i-c.j-d.i+d.j, c.p-c.q-d.p+d.q))
    return elegidos


@lru_cache(maxsize=None)
def fecha(z):
    f, y = next(entradas(z, 0, 44))
    assert y % M in W and traza(y, f)[0] == z
    return f


def costes(a):
    k, limite = 0, 45
    for i, (z, _) in enumerate(a):
        if i > limite:
            k += 1
            limite += 45-fecha(a[i-1][0])
        assert i <= limite
        yield k


def filas():
    """El origen x siempre es P_x(0). Por tanto se agotan TODOS los y<x de W.
    Cada z guarda el coste mínimo ya visto y un testigo. La primera llegada a 2
    basta porque todos los viajeros considerados pasan por él antes de 1.
    """
    P = runpy.run_path(str(B/"CodexBPatrones.py"))
    anteriores = {}
    for x in sorted(W):
        modelo = P["MODELO"][x]
        descarte39 = P["busca"](x) is not None
        a = rama(x)
        assert a[-1][0] == 2 and len(set(z for z, _ in a)) == len(a)
        cambio = next(i for i, (z, _) in enumerate(a) if z < x)
        mejores = []
        for i, ((z, p), k) in enumerate(zip(a, costes(a))):
            if z in anteriores:
                l, y, j, q = anteriores[z]
                mejores.append((k+l+1, i, j, y, p, q, z, k, l))
            u = k, x, i, p
            if z not in anteriores or u < anteriores[z]:
                anteriores[z] = u
        if not mejores:
            assert x == 27
            yield (x, modelo, int(descarte39), cambio) + ("",)*16
            continue
        n, i, j, y, p, q, z, k, l = min(mejores)
        t = Contacto(x, y, i, j, p, q, z)
        assert k+l+1 == n and x > y and t == marca(x, i, y, j)
        assert cuenta_ruta(x, y, n).vector == t.vector
        tipo, V, f, g = t.posicion()
        assert tipo != "cola"
        _, i0, j0, y0, *_ = min(mejores, key=lambda c: c[1])
        minimo = min((u[0] for u in mejores if u[1] < cambio), default="")
        yield x, modelo, int(descarte39), cambio, n, i, j, y, p, q, z, tipo, V, f, g, i0, j0, y0, minimo, int(i0 < cambio)


CAMPOS = ("x", "modelo_39", "descartado_39", "bajada", "distancia", "i", "j", "y",
          "peso_x", "peso_y", "z", "tipo", "punto_clasico", "fecha_x", "fecha_y",
          "primera_capa", "fecha_del_otro", "testigo_capa", "distancia_antes", "antes_de_bajar")

def resumen(tabla):
    print("Raíz → 6800 padres → un representante por padre, índice cero")
    print("Distancia mínima a un elemento menor de W con plazo 45")
    print("enlaces    total    descartado por 39    cruce antes de bajar")
    assert len(tabla) == len(W) and all(len(f) == len(CAMPOS) for f in tabla)
    assert sum(not f[4] for f in tabla) == 1
    for n in sorted({f[4] or 0 for f in tabla}):
        g = [f for f in tabla if (f[4] or 0) == n]
        print(n or "ninguno", len(g), sum(f[2] for f in g), sum(f[-1] or 0 for f in g), sep="    ")
    print("Mínimos a un enlace, incluido 27", sum(f[4] != 1 for f in tabla))
    print("En los primeros contactos de coste mínimo", sorted(Counter(f[11] for f in tabla if f[4]).items()))
    print("Distancias mínimas exigiendo cruce anterior a la bajada", sorted(Counter(f[-2] for f in tabla if f[-2]).items()))
    print("El mínimo de enlaces aumenta", sum(f[4] != f[-2] and f[-1] == 1 for f in tabla),
          "casos si se exige llegar antes de la bajada")
    print("Descarte de 39, contacto anterior a la bajada, total")
    for p in (0, 1):
        for q in (0, 1):
            print(p, q, sum(f[2] == p and bool(f[-1]) == q for f in tabla))
    print(*CAMPOS)
    for f in tabla:
        if f[0] in (27, 91, 447, 65535, 327679) or (f[4] or 0) >= 6:
            print(*(a if a != "" else "-" for a in f))
    print("Tres ramas vistas hasta 45")
    g = mapa((447, 511, 111), 45)
    assert "AC" not in g and triangula(g["AB"], g["BC"]) == marca(447, 57, 111, 39)
    print("Dos alturas con igual número mínimo de enlaces")
    mapa((35655, 33951, 5247), 190)
    for y in (33951, 5247):
        print(describe(f"Ruta 35655 a {y} con 7", cuenta_ruta(35655, y, 7)))
    print("Vuelta por el ciclo de 1, en tres enlaces")
    ab = marca(159, 38, 8751, 37)
    bc = marca(8751, 37, 2811, 40)
    ac = marca(159, 36, 2811, 40)
    for t in [ab, bc, ac]:
        assert t.x in W and t.y in W
    t = triangula(ab, bc)
    assert tuple(a-b for a, b in zip(t.vector, ac.vector)) == (2, 1)
    print("AB, BC, AC y AC pasando por B", ab.vector, bc.vector, ac.vector, t.vector)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ramas", type=int, nargs="*")
    p.add_argument("--hasta", type=int, default=200)
    p.add_argument("--capas", action="store_true")
    p.add_argument("--vueltas", action="store_true", help="incluir las vueltas por 2 y 1")
    p.add_argument("--tabla", action="store_true")
    args = p.parse_args()
    if args.ramas:
        if len(args.ramas) != 3 or args.tabla or args.hasta < 0 or min(args.ramas) < 1:
            p.error("Se esperan tres enteros positivos y un plazo natural, sin --tabla")
        mapa(args.ramas, args.hasta, args.vueltas, args.capas)
    elif args.tabla:
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(CAMPOS)
        w.writerows(filas())
    else:
        resumen(list(filas()))


if __name__ == "__main__":
    main()
