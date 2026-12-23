"""R75. Verifica de forma independiente los 18 padres del paso 45.
Comprueba también cada punto usado para la cota inferior.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import re
import runpy

BASE = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(BASE / "control/CodexBUmbralExacto.py"))
M, W, N, G, T, traza, entradas, recorre = (R[k] for k in
    ("M", "W", "N", "G", "T", "traza", "entradas", "recorre"))
assert __debug__


def leer():
    s = (BASE / "cruces/CodexBTarjetas45.lean").read_text()
    patron = r"⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩"
    f = [tuple(map(int, a)) for a in re.findall(patron, s)]
    assert len(f) == 37 and all(d == 28 for _, _, d, _, _ in f[:18])
    assert len({r for r, *_ in f[:18]}) == 18 and all(d < 28 for _, _, d, _, _ in f[18:])
    for r, t, d, g, h in f:
        assert r in W and 0 <= t < 2**d
        y, p = traza(r+M*t, 16+d)
        assert g == y < 3**h and h == p+2 and M*2**d == 2**(16+d)*9
    return f


FICHAS = leer()
FINALES = FICHAS[:18]


def cubre(distancias):
    adicionales = 0
    usados = set()
    niveles = []

    def intenta(x, m, d):
        if distancias[x % N] <= d:
            return True
        if not d or m == N:
            return False
        if intenta(2*x % m, m, d-1):
            return True
        return x % 3 == 2 and intenta((2*x-1)//3 % (m//3), m//3, d-1)

    def divide(x, m, h):
        nonlocal adicionales
        if intenta(x, m, 27):
            adicionales += 1
            return
        for i, (_, _, _, g, l) in enumerate(FICHAS):
            if l <= h and x % 3**l == g:
                usados.add(i)
                return
        assert h < 24, (x, h)
        niveles.append(h+1)
        for j in range(3):
            divide(x+j*m, 3*m, h+1)

    for x, d in enumerate(distancias):
        if d == 255 and x % 3:
            divide(x, N, 16)
    assert usados == set(range(37))
    print("Rutas de peso 11 o 12 tras subdividir", adicionales)
    print("Otras progresiones necesarias para este certificado", len(usados))
    print("Máximo de tritos en destino", max(niveles))


def testigos():
    s = (BASE / "cruces/CodexBTestigosDeDieciocho.lean").read_text()
    patron = r"\| (\d+) => ⟨(\d+),(\d+),(\d+),(\d+),\s*\[([\d,]+)\]⟩"
    casos = re.findall(patron, s)
    assert len(casos) == 18
    vistos = set()
    print("i   padre   índice inicial   g   h   punto de corte   padres a 44")
    for fila, caso in enumerate(casos):
        i, z, b, j, pasos = map(int, caso[:5])
        c = sorted(map(int, caso[-1].split(",")))
        assert i == fila and z > 2 and b % M in W
        assert traza(b, j)[0] == T(z)
        y = b
        for _ in range(pasos):
            assert y != z
            y = T(y)
        assert y == 1
        reales = sorted(entradas(z, 0, 44))
        assert reales == [(44, w) for w in c]
        rs = {w % M for w in c}
        assert rs.isdisjoint(vistos)
        vistos |= rs
        r, t, d, g, h = FINALES[i]
        n, u = divmod(z, 3**h)
        assert g == u and max(c) == r+M*(t+2**d*n) and r in rs
        print(i, r, t, g, h, z, len(rs), sep="   ")
    print("Padres candidatos en los 18 conjuntos disjuntos", len(vistos))
    print("Fracción de W habilitada a 45 con los bloques completos", Q(18, 6800*2**28))


def habilitado(w):
    return (w % M, (w//M) % 2**28) in {(r, t) for r, t, *_ in FINALES}


def relevo(z):
    """Respaldar el paso z a T(z). La regla es 44 más los 18 bloques."""
    if z <= 0 or z % 3 == 0:
        raise ValueError("Se necesita un positivo no múltiplo de tres")
    for i, w in entradas(z, 0, 44):
        if i < 44 or habilitado(w):
            assert traza(w, i)[0] == z and traza(w, i+1)[0] == T(z)
            return i, w
    raise AssertionError(("Falta un relevo", z))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--punto", type=int, help="busca el relevo para z")
    p.add_argument("--breve", action="store_true", help="sólo los 18 testigos de necesidad")
    a = p.parse_args()
    if a.punto is not None:
        if a.punto < 1 or not a.punto % 3:
            p.error("Se necesita un positivo no múltiplo de tres")
        j, w = relevo(a.punto)
        print(R["ficha"](w))
        print(f"fecha {j}   {a.punto}")
        print(f"fecha {j+1}   {T(a.punto)}")
        return
    if not a.breve:
        cubre(recorre(27))
    testigos()


if __name__ == "__main__":
    main()
