"""Codex B. Contraste de la V explícita con los ficheros de F4-135.

Se reconstruye el coste a partir de los precios y centros registrados
en la fase 4. No se ejecuta otra vez el censo de F4-134.
"""
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from pathlib import Path
import re
import runpy

BASE = Path(__file__).resolve().parents[1]
F4 = BASE.parents[1] / "depuracion/fase4_20261218/evidencia"
D = runpy.run_path(str(BASE / "control/CodexBDosCasillas.py"))
M, W, G, T = (D[k] for k in ("M", "W", "G", "T"))
UNIDAD = 10**15


def registros(f):
    with (F4 / f).open(encoding="utf8") as archivo:
        for fila in DictReader(archivo):
            yield {k: int(v) for k, v in fila.items()}


def techo(q):
    return -(-q.numerator//q.denominator)


def costes():
    precios = {f["representante"]: f for f in registros("precios28.csv")}
    orig = {f["padre"]: f for f in registros("118.csv")}
    cotas = {f["padre"]: f for f in registros("cotas.csv")}
    assert set(orig) == set(cotas) == W
    centros = defaultdict(Fraction)
    n = 0
    for f in registros("centros.csv"):
        r = f["padre"]
        z, p = D["R"]["traza"](f["z"], f["L"])
        assert z == f["destino"] and p == G[r][1]+373+f["h"]
        assert 0 < f["M"] <= 2**f["h"]
        assert z+f["M"] == (orig[r]["destino16"]+1)*3**f["h"]
        assert f["z"] & 1
        centros[r] += Fraction(3**746, 2**(2*(f["L"]-16)))
        n += 1
    print("Padres y centros de la fase 4 releídos", len(orig), n)
    for r in W:
        a = orig[r]["representante"]
        assert a == r+M*orig[r]["primer_t"] and 0 < a < (1 << 16)*3**373
        g, w = D["R"]["traza"](a, 16)
        assert w == G[r][1] == orig[r]["peso16"] and g == orig[r]["destino16"]
        p, c = precios[a], cotas[r]
        assert g == p["destino16"]
        j = c["corte"]
        k = Fraction(1 << 16, 3**w)
        margen = k*(1+Fraction(g+1, 3)*(Fraction(p["coste"], p["unidad"])+
                                       Fraction(j+1, p["techo"])))
        razon = Fraction(3**373, 1 << (j-16))
        cola = razon*(margen+4*razon/3)
        assert techo(UNIDAD*cola) == c["colax10a15"]
        assert techo(UNIDAD*centros[r]) == c["centrosx10a15"]
        assert c["cotax10a15"] == c["colax10a15"]+c["centrosx10a15"]
    mayor = max((c["cotax10a15"], r) for r, c in cotas.items())
    assert mayor == (489988974, 166911)
    assert orig[327679]["primer_t"] == 0
    print("Coste máximo sobre 10^15", mayor[0], "padre", mayor[1])
    print("Coste del 327679 sobre 10^15", cotas[327679]["cotax10a15"])
    return cotas[327679]["cotax10a15"]


def comprueba():
    if not __debug__:
        raise RuntimeError("Usar Python con las aserciones activas.")
    coste = costes()
    fuente = (BASE / "cruces/CodexBDel327679Al91.lean").read_text(encoding="utf8")
    u, v = (int(x, 16) for x in re.findall(r"^def [uv] : ℕ := (0x\w+)$", fuente, re.M))
    assert 0 <= u < 2**2265 and 0 <= v < 3**1800
    for n in (0, 1, 2, 1000003):
        y = 327679+(1 << 16)*3**373*(u+(n << 2265))
        x = 91+M*(v+3**1800*n)
        assert (y+1) % (1 << 1430) == 0
        assert 90*y < 100*x < 99*y
        t = y
        for i in range(2266):
            assert (t & 1) == (i < 1430)
            t = (3*t+1)//2 if t & 1 else t//2
            assert t > y
        assert t == (3*x+1)//2
        z = y//2
        assert 0 < z < x < y and z % M == 458751
        a1, a2 = D["R"]["traza"](y, 1431)[0], D["R"]["traza"](z, 1430)[0]
        assert a1 % 3 == 1 and a1 != a2 and T(a1) == T(a2)
        assert t == D["R"]["traza"](z, 2265)[0]
        f = D["verifica"](D["columna"](), (91, 0, 0, 0), 1041, 835,
                           Fraction(9, 10), Fraction(99, 100), 0, n)
        assert f[:2] == (y, x)
    print("Contraste del certificado Lean en las copias 0, 1, 2 y 1000003")
    print("Primeras 1430 entradas impares, siguientes 836 pares")
    print("V de la mitad entre las fechas 1432 y 1431 con el padre 458751")
    print("V elegida entre 2266 y 1 por encima de la partida")
    print("Cota inferior por F4-135 para H = 1432 en unidades de 10^−15",
          UNIDAD-coste)


if __name__ == "__main__":
    comprueba()
