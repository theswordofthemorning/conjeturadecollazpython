"""Descuento exacto por signos, prefijos disjuntos y columnas de F4-255."""
from argparse import ArgumentParser
from csv import DictReader, reader, writer
from decimal import Decimal, getcontext
from itertools import zip_longest
from pathlib import Path


PADRES = (65535, 262143, 327679, 458751, 524287)
DEN = 1 << 373
getcontext().prec = 32


def filas(ruta):
    with ruta.open(encoding="utf-8") as archivo:
        for f in DictReader(archivo):
            yield {k: int(v) for k, v in f.items()}


def por_grupo(anterior, nueva, clases):
    llave = {int(a): int(b) for a, b in
             (s.split() for s in clases.read_text(encoding="utf-8").splitlines())}
    grupos = [[0]*6 for _ in range(max(llave.values())+1)]
    usados = set()
    tocados = 0
    with anterior.open() as antes, nueva.open() as ahora:
        a, b = reader(antes), reader(ahora)
        assert next(a) == next(b) == ["cabecera", "libre", "izquierda", "derecha"]
        for i, (f, g) in enumerate(zip_longest(a, b)):
            x, u, l, r = map(int, f)
            y, U, L, R = map(int, g)
            assert x == y == 65535+65536*i
            assert 0 <= U <= u <= 2**355
            assert 0 <= L <= l <= u and 0 <= R <= r <= u
            # Los tres trozos disjuntos son 0 forzado, 1 forzado y ambos.
            assert 0 <= U-L <= u-l and 0 <= U-R <= u-r
            assert 0 <= L+R-U <= l+r-u <= 2
            if not u:
                continue
            usados.add(x)
            tocados += (U < u)
            t = grupos[llave[x]]
            for k, v in enumerate((u, l, r, U, L, R)):
                t[k] += v
    assert i+1 == 2**18 and usados == llave.keys()
    print("Prefijos con recorte binario previo al cruce", tocados)
    return grupos


def cruce(u, l, r, x, y, z):
    assert 0 <= z <= min(x, y)
    a = r*x+l*y-(l+r-u)*z
    b = (u-l)*x+(u-r)*y+(r+l-u)*(x+y-z)
    assert a == b == u*z+(x-z)*r+(y-z)*l
    return a


def combinar(op):
    grupos = por_grupo(op.antes, op.nueva, op.clases)
    e = op.evidencia
    referencia = {(v["padre"], v["nivel"]): v["despues"]
                  for v in filas(e / "corte34/corte.csv")}
    assert all(v["padre"] not in PADRES for v in filas(e / "racha/saldoRacha.csv"))
    base = {v["cifras"]: v for v in filas(e / "racha/unionRacha.csv")}
    techo = max(v["libre"] for v in filas(e / "ramas/13/ramasBinarias.csv")
                if v["binario"] != 65535)
    final = {}
    with op.columnas.open() as f:
        for padre in PADRES:
            viejo = [0]*15
            nuevo = [0]*15
            for u, l, r, U, L, R in grupos:
                fila = list(map(int, next(f).split()))
                assert len(fila) == 45
                for b in range(15):
                    x, y, z = fila[3*b:3*b+3]
                    assert x+y-z <= 3**b
                    previo = cruce(u, l, r, x, y, z)
                    queda = cruce(U, L, R, x, y, z)
                    assert 0 <= queda <= previo
                    viejo[b] += previo
                    nuevo[b] += queda
            for b in range(15):
                assert viejo[b] == referencia[padre, b]
                assert 0 < nuevo[b] <= (3*nuevo[b-1] if b else DEN)
                final[padre, b] = nuevo[b]
        assert not f.read()
    with op.saldo.open("w", newline="") as f:
        salida = writer(f, lineterminator="\n")
        salida.writerow(("padre", "b", "antes", "despues", "descuento", "denominador"))
        for (r, b), nuevo in final.items():
            previo = referencia[r, b]
            salida.writerow((r, b, previo, nuevo, previo-nuevo, DEN*3**b))
    with op.union.open("w", newline="") as f:
        salida = writer(f, lineterminator="\n")
        salida.writerow(("b", "peor", "abiertas", "denominador", "suma",
                         "cobertura_x10a12", "media_x10a12", "descuento_total"))
        for b in range(15):
            den = DEN*3**b
            m = max(final[r, b] for r in PADRES)
            peor = min(r for r in PADRES if final[r, b] == m)
            assert m > techo*3**b
            assert base[b]["denominador"] == den
            assert base[b]["abiertas"] == max(referencia[r, b] for r in PADRES)
            descuento = sum(referencia[r, b]-final[r, b] for r in PADRES)
            suma = base[b]["suma"]-descuento
            piso = (den-m)*10**14//den
            media = (6800*den-suma)*10**14//(6800*den)
            assert (den-m)*10**14 > piso*den
            salida.writerow((b, peor, m, den, suma, piso, media, descuento))
            print(b, peor, "piso", Decimal(piso)/10**12,
                  "abiertas/10^9", f"{Decimal(m)*10**9/den:.9f}")
    for r in PADRES:
        print(r, "b=14  antes, ahora, recorte por mil millones",
              *(f"{Decimal(n)*10**9/(DEN*3**14):.9f}" for n in
                (referencia[r, 14], final[r, 14], referencia[r, 14]-final[r, 14])))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for campo in ("antes", "nueva", "clases", "columnas", "evidencia", "saldo", "union"):
        p.add_argument("--"+campo, type=Path, required=True)
    if not __debug__:
        p.error("Se necesitan comprobaciones activas")
    combinar(p.parse_args())
