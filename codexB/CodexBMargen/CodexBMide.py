"""Acota empíricamente la capacidad de D o (L y R) con extensiones binarias."""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from CodexBMarco import BITS, TRITOS, PADRE, J, N, cuenta, representante


def racha(x, z, w, u, n):
    salto = 3**(w+u)
    v = 2**n
    t = (-(z+1)*pow(salto, -1, v)) % v
    a, resto = divmod(z+1+salto*t, v)
    assert not resto
    return x+(t*3**u << J), J+n, a*3**n-1, w+n


def tabla(op):
    sys.path.insert(0, str(op.control.resolve()))
    if op.metodo == "bloques":
        from intervaloVisita import salto, visita
    else:
        from separarVisitas import fecha, alzar, camino
    u = TRITOS+2
    indices = list(map(int, op.indices.read_text().splitlines()))
    assert len(indices) == N
    assert sha256(op.indices.read_bytes()).hexdigest() == "16de5d9e9965606ba0e1d7b65e03eea658e365d815ee7f8f55107e4a3ad1fd0b"
    hist = Counter()
    with op.salida.open("w") as f:
        print("fila,peso389,D,L,R", file=f)
        for i, k in enumerate(indices, 1):
            x, z, w = representante(k)
            assert x % 589824 == PADRE and w >= 246
            a, j, q, p = racha(x, z, w, u, 416)
            if op.metodo == "bloques":
                assert salto(a, j) == (q, p)
            else:
                ruta, wt = camino(x, J)
                assert (ruta[-1], wt) == (z, w)
                assert alzar(x, J, z, w, u, [1]*416) == (a, j, q, p)
            assert q%3 == 2
            mascara = []
            for v, g in ((q, p), (q//3, p-1), (3*q+2, p+1)):
                assert v > a > 10**9 and (a-2)*3**g <= v << j <= (a+1000)*3**g
                if op.metodo == "bloques":
                    l, d, y = visita(a, v, g+u) or (-1, -1, 0)
                    assert not y or salto(y, d) == (v, l)
                else:
                    l, d, y = fecha(a, j, v, g, u)
                if y:
                    assert 0 < y < a and 0 <= l <= g+u and (3**g << d) <= (3**l << j)
                mascara.append(int(y > 0))
            hist[tuple(mascara)] += 1
            print(i, w, *mascara, sep=",", file=f)
    abiertos = sum(n for (d, l, r), n in hist.items() if not d and not (l and r))
    print("Padre", PADRE, "marco de palabras", cuenta(16, 16), "muestra", N)
    print("D L R y recuento", sorted(hist.items()))
    print("Sin cierre en la prolongación", abiertos)
    print("Estimación por 10^9 de todas las casillas",
          Decimal(abiertos*cuenta(16, 16)*10**9)/(N << BITS))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--metodo", choices=("bloques", "rachas"), required=True)
    for nombre in ("control", "indices", "salida"):
        p.add_argument("--"+nombre, type=Path, required=True)
    if not __debug__:
        p.error("Se necesitan comprobaciones activas")
    tabla(p.parse_args())
