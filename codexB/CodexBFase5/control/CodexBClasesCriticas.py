"""R76. Subdivide los 18 puntos de partida de R75 y encuentra las clases
sin llegada en fechas 16 a 43. No usa la lista de 95 para guiarse.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import re
import runpy

D = runpy.run_path(str(Path(__file__).with_name("CodexBDieciocho.py")))
BASE, FINALES, G, M, W, T, traza, entradas = (D[k] for k in
    ("BASE", "FINALES", "G", "M", "W", "T", "traza", "entradas"))
FILAS = {(p+2, g): r for r, (g, p) in G.items()}
assert len(FILAS) == 6800 and all(13 <= p <= 18 for p, g in FILAS)
PARCIALES = [{g % 3**k for p, g in FILAS if p > k} for k in range(18)]


def prueba(x, h):
    """Busca una sola llegada para todos los z = x mod 3^h.
    Si sólo se puede certificar una parte, se pedirá un trito más.
    A profundidad d, la preimagen se escribe y + 2^d 3^k n.
    """
    frente = [(x, h)]
    parcial = False
    for d in range(28):
        otro = []
        for y, k in frente:
            if k < 18 and y % 3**k in PARCIALES[k]:
                parcial = True
            for p in range(13, min(18, k)+1):
                t, g = divmod(y, 3**p)
                r = FILAS.get((p, g))
                if r is not None:
                    w = r+M*t
                    z, l = traza(w, 16+d)
                    assert z == x and 2+l <= h
                    return d, w
            otro.append((2*y, k))
            if k > 1 and y % 3 == 2 and y % 9 != 5:
                otro.append(((2*y-1)//3, k-1))
            elif k <= 1 and y % 3 == 2:
                parcial = True
        frente = otro
    return True if parcial else None


def determina():
    hojas, cubiertas = [], []

    def baja(x, h):
        v = prueba(x, h)
        if v is None:
            hojas.append((x, h))
            return ".falta"
        if v is True:
            assert h < 45
            ramas = [baja(x+i*3**h, h+1) for i in range(3)]
            return "(.divide\n    " + " ".join(ramas) + ")"
        d, w = v
        cubiertas.append((x, h, d, w))
        return f"(.sale {d} {w})"

    bosque = [(g, h, baja(g, h)) for _, _, _, g, h in FINALES]
    return sorted(hojas), cubiertas, bosque


def lean(bosque):
    datos = ",\n   ".join(f"({g},{h},{arbol})" for g, h, arbol in bosque)
    return f"""import CodexBArbolDeClases
import CodexBClasesCriticas

/- Codex B · Generado por control/CodexBClasesCriticas.py --lean.
   Cada división se comprueba sobre los tres residuos posibles. -/
namespace CodexBTriadas45
open CodexBArbolDeClases
open CodexBClasesCriticas (clases)
set_option maxRecDepth 40000
set_option maxHeartbeats 400000000
set_option Elab.async false

def bosque : Tabla :=
  [{datos}]

theorem bien : confirma clases bosque=true := by decide +kernel

end CodexBTriadas45
#print axioms CodexBTriadas45.bien
"""


def leidas():
    f = BASE / "cruces/CodexBClasesCriticas.lean"
    return [tuple(map(int, p)) for p in re.findall(r"\((\d+),(\d+)\)", f.read_text())]


def coste(hojas):
    """Densidades exactas por recuento sobre períodos completos."""
    assert all(x % 9 == 7 and 21 <= h <= 29 and x < 3**h for x, h in hojas)
    for i, (x, h) in enumerate(hojas):
        assert all((x-y) % 3**min(h, k) for y, k in hojas[:i])
    usados = {x % 243 for x, h in hojas}
    for r in W:
        y, m = r, 9
        for i in range(1, 16):
            m *= 3**(y % 2)
            y = T(y)
            assert all((y-v) % min(m, 243) for v in usados)
    n = sum(r % 9 == 7 for r in W)
    f = Q(65536-n, 65536)
    assert n == 1360
    total = sum(Q(1, 3**h) for x, h in hojas)
    activas = 0
    print("Por padre, cantidad de hojas y fracción habilitada del bloque de 28 bits")
    for r, t, d, g, k in FINALES:
        ss = [(x, h) for x, h in hojas if x % 3**k == g]
        assert ss and all(h >= k for x, h in ss)
        assert all((g-y) % 3**min(k, l) for _, _, _, y, l in FINALES if (g, k) != (y, l))
        q = sum(f/3**(h-k) for x, h in ss)
        for x, h in ss:
            a = r+M*(t+2**d*((x-g)//3**k))
            assert traza(a, 44) == (x, k-2)
            assert max(w for _, w in entradas(x, 44, 44)) == a
        activas += q
        print(r, len(ss), q)
    assert all(sum(x % 3**k == g for _, _, _, g, k in FINALES) == 1 for x, h in hojas)
    print("Destinos sin llegada en 16 a 43, fracción de los naturales", total)
    print("Destinos críticos tras retirar los de W", total*f)
    print("Proporción de los 18 bloques que recibe la fecha 45", activas/18)
    print("Fracción habilitada de W", activas/(6800*2**28))
    print("Los tres primeros puntos críticos", [x for x, h in hojas if x % M not in W][:3])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true", help="emite el certificado positivo")
    a = p.parse_args()
    hojas, cubiertas, bosque = determina()
    if a.lean:
        print(lean(bosque), end="")
        return
    print("Hojas cubiertas y excluidas", len(cubiertas), len(hojas))
    print("Excluidas por profundidad", sorted(Counter(h for x, h in hojas).items()))
    assert hojas == leidas()
    assert lean(bosque) == (BASE / "cruces/CodexBTriadas45.lean").read_text()
    coste(hojas)


if __name__ == "__main__":
    main()
