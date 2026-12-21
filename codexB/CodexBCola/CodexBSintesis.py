"""Codex B. Muestra pareada. Cota analítica de los tritos no medidos."""
from argparse import ArgumentParser
from csv import DictReader
from decimal import Decimal, getcontext
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from CodexBCota import resultado


def numero(x):
    return Decimal(x.numerator)/x.denominator


def sintetizar(op):
    sys.path.insert(0, str(op.margen.resolve()))
    from CodexBMarco import cuenta
    getcontext().prec = 25
    m = F(10**9*cuenta(16, 16), 2**373)
    c = resultado(389, 768, 256, None)
    assert c < F(257632, 10**11) and m*c < F(248, 100000)
    print("Coste posterior al nivel 254 en el marco, por 10^9 del padre", numero(m*c))
    con = []
    with op.bandas.open() as a, (op.margen/"CodexBMuestra.csv").open() as b:
        for i, (fila, r) in enumerate(zip(DictReader(a), DictReader(b), strict=True), 1):
            assert int(fila["i"]) == int(r["fila"]) == i
            assert int(fila["w"]) == int(r["peso389"])
            sin_cierre = r["D"] == "0" and (r["L"] == "0" or r["R"] == "0")
            e = int(fila["exceso"])
            assert e <= 16 or sin_cierre
            con.append((e, sin_cierre))
    assert len(con) == 4096
    print("Sin cierre a 416 unos y nivel 14", sum(v for _, v in con))
    for u in (2, 16, 32, 64, 128, 192, 256):
        n = sum(e>u for e, _ in con)
        print("Sin pase en 389 con", u-2, "tritos del padre", n, "estimación por 10^9", numero(m*n/4096))
    print("Último nivel con novedad", max(e-2 for e, _ in con if e <= 256))
    assert n == 1837
    for objetivo, p, a, k in [(100, F(1, 9), F(4), 594), (360, F(3, 8), F(4, 3), 19)]:
        assert objetivo/m+c < p
        cola = (1+p*(a-1))**4096 / a**n
        assert cola*10**k < 1
        print("Si el obstáculo ilimitado es <=", objetivo, "por 10^9, cola inferior a 10^(-"+str(k)+")")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--margen", type=Path, required=True)
    p.add_argument("--bandas", type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    sintetizar(p.parse_args())
