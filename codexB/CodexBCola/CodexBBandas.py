"""Codex B. Primer pase a cualquier banda. Búsqueda por exceso y supervivencia."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys


@lru_cache(maxsize=None)
def parametros(j, u):
    tres = [3**i for i in range(2*j+2*u+20)]
    corte = {}
    for e in range(-j, u+1):
        # lambda = 2^(d-j) 3^(-e). Se exige 2/3 <= lambda <= 1.
        a, b = tres[max(0, -e)], tres[max(0, e)] << j
        d = b.bit_length()-a.bit_length()
        if d < 1:
            continue
        if a << d > b:
            d -= 1
        assert (a << d) <= b < (a << (d+1))
        if d and 3*a << d >= 2*b:
            corte[e] = d
    return tres, corte


@lru_cache(maxsize=None)
def bloque(k):
    tabla, anteriores = [], []
    libres = []
    for a in range(1 << k):
        z, r, w = a, 1, 0
        firme = True
        for i in range(1, k+1):
            if z & 1:
                w += 1
                r *= 3
                z = 3*z+1
            z //= 2
            if r < (1 << i):
                firme = False
        tabla.append((z, r, w))
        if firme:
            libres.append(a)
    i = 0
    for a in range(1 << k):
        if i < len(libres) and a == libres[i]:
            i += 1
        anteriores.append((a-libres[i-1]) % (1 << k))
    return tabla, anteriores


def primera(x, j, z, w, u, k=16):
    assert 0 < x and 3**w > 1 << j and 0 <= w <= j
    tres, fechas = parametros(j, u)
    tabla, atras = bloque(k)
    m = (1 << k)-1
    for e, d in fechas.items():
        p = w+e
        if not 0 < p <= d:
            continue
        q = ((z+1) << d)//tres[p]
        lo = max(1, q-(d+2)//3)
        y = min(q, x-1) if not e else q
        while y >= lo:
            if d >= k:
                y -= atras[y & m]
            else:
                y -= 1-y%2
            if y < lo:
                break
            v, r, i = y, 0, 0
            while i+k <= d:
                c, a, b = tabla[v & m]
                r += b
                i += k
                if tres[r] < 1 << i or r+d-i < p:
                    break
                v = c+a*(v >> k)
            else:
                while i < d:
                    b = v & 1
                    v = ((1+2*b)*v+b) >> 1
                    i += 1
                    r += b
                h = r-p
                if h >= 0 and 1 <= tres[h]*(z+1)-v <= 1 << h:
                    return e, d, h, q-y
            y -= 1
    return u+1, 0, 0, 0


def muestra(op):
    sys.path.insert(0, str(op.margen.resolve()))
    from CodexBMarco import representante
    indices = op.margen/"CodexBIndices.txt"
    assert sha256(indices.read_bytes()).hexdigest() == "16de5d9e9965606ba0e1d7b65e03eea658e365d815ee7f8f55107e4a3ad1fd0b"
    assert sha256(op.altas.read_bytes()).hexdigest() == "fcd2537ef28805ec78d702789ff81656d2e445015645a4df4b87898faaee7b18"
    lineas = list(zip(indices.read_text().splitlines(), op.altas.read_text().splitlines(), strict=True))
    assert len(lineas) == 4096
    hist = Counter()
    with op.salida.open("w", encoding="ascii", newline="") as f:
        salida = writer(f, lineterminator="\n")
        salida.writerow(("i", "w", "exceso", "d", "h", "atras"))
        for i, (a, b) in enumerate(lineas, 1):
            x, z, w = representante(int(a))
            t = int(b)
            assert 0 <= t < 3**240 and 246 <= w and x%589824 == 262143
            x += t*3**16 << 389
            z += t*3**(w+16)
            r = primera(x, 389, z, w, 256)
            salida.writerow((i, w, *r))
            hist[r[0]] += 1
    print("Primeros excesos", sorted(hist.items()))
    print("Sin pase en ninguna banda", [(u, sum(n for e, n in hist.items() if e>u))
          for u in (2, 16, 32, 64, 128, 192, 256)])
    print(sha256(op.salida.read_bytes()).hexdigest())


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for campo in ("margen", "altas", "salida"):
        p.add_argument("--"+campo, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    muestra(p.parse_args())
