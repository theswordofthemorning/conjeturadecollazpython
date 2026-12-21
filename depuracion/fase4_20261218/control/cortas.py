"""Coste de imponer la altura en la construcción inicial de 16+d."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from entrada import trayectoria, entrada


def explorar(padres, tope):
    grupos = {}
    for linea in padres.read_text().splitlines():
        r = int(linea.split()[0])
        _, w, d, _, _ = entrada(r, 0)
        grupos.setdefault((w, d), r)
    for (w, d), r in sorted(grupos.items()):
        a = Counter()
        primero = {}
        for k in range(tope+1):
            X, _, _, t, M = entrada(r, k)
            n = r+589824*t
            y = trayectoria(n, 16+d)[0]
            u = (y+5)//(2*8**k)
            v = (9**k*u-13)//16
            j = 16+d+3*k+5
            p, impares, baja = trayectoria(n, j)
            assert p == 3*v+2 and impares == w+2*k+1
            pendiente = Fraction(3**impares, 2**j)
            if k < 1:
                assert p < n
            else:
                m1, m2 = 4**k*u-1, 4*8**(k-1)*u-7
                assert 0 < m1 < n and 0 < m2 < n
                assert trayectoria(m1, 2*k+4)[0] == 9*v+8
                assert trayectoria(m2, 3*k+3)[0] == v
            for b, e in (("j>46", j>46), ("sin bajar", not baja), ("pendiente≥4", pendiente>=4)):
                if e:
                    primero.setdefault(b, k)
            if j <= 46:
                assert pendiente < 1
            a[j<=46, baja] += 1
        print("peso", w, "d", d, "k mínimos", sorted(primero.items()),
              "corte y descenso", sorted(a.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--tope", type=int, required=True)
    o = p.parse_args()
    if o.tope < 26:
        p.error("Incluir al menos el borde k=26")
    explorar(o.padres, o.tope)
