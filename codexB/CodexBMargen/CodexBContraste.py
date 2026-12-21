"""Dos umbrales prefijados para la proporción sin cierre por el criterio de F4-258."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from decimal import Decimal, getcontext
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from CodexBMarco import BITS, N, cuenta

getcontext().prec = 35


def margen(p, factor, casos):
    numerador = (1+p*(factor-1))**N
    cota = numerador / factor**casos
    exponente = 0
    while cota*10**(exponente+1) < 1:
        exponente += 1
    return exponente


def analizar(a, b):
    assert a.read_bytes() == b.read_bytes()
    with a.open() as f:
        filas = [dict(zip(r, map(int, r.values()))) for r in DictReader(f)]
    assert [v["fila"] for v in filas] == list(range(1, N+1))
    assert all(v["peso389"] >= 246 for v in filas)
    c = Counter((v["D"], v["L"], v["R"]) for v in filas)
    abiertos = sum(n for (d, l, r), n in c.items() if not d and not (l and r))
    print("Huellas iguales", sha256(a.read_bytes()).hexdigest())
    print("Muestra", N, "sin cierre", abiertos)
    print("D L R y recuento", sorted(c.items()))
    marco = Fraction(10**9*cuenta(16, 16), 2**BITS)
    print("Marco por mil millones", Decimal(marco.numerator)/marco.denominator)
    estimador = marco*abiertos/N
    print("Estimación por mil millones", Decimal(estimador.numerator)/estimador.denominator)
    for umbral, p, factor in ((100, Fraction(1, 9), Fraction(4)),
                               (360, Fraction(3, 8), Fraction(4, 3))):
        assert marco*p > umbral
        k = margen(p, factor, abiertos)
        assert k > 0
        print("Bajo", umbral, "por mil millones, cota de cola < 10^(-"+str(k)+")")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=Path, required=True)
    p.add_argument("--rachas", type=Path, required=True)
    op = p.parse_args()
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    analizar(op.bloques, op.rachas)
