"""Cruza las ramas levantadas con la criba de caída, IPP y el piloto completo."""
import csv
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


def decimal(f):
    with localcontext() as d:
        d.prec = 18
        return Decimal(f.numerator) / Decimal(f.denominator)


def umbrales(h):
    minimo = []
    w = 0
    for j in range(h+1):
        if 3**w < 1 << j:
            w += 1
        assert (j == 0 or 3**(w-1) < 1 << j) and 1 << j <= 3**w
        minimo.append(w)
    return minimo


def calcular(h, evidencia, referencia, salida):
    assert h >= 16+327
    with (evidencia/"histograma.csv").open() as f:
        filas = list(csv.DictReader(f))
    with (evidencia/"raices.csv").open() as f:
        raices = list(csv.DictReader(f))
    minimo = umbrales(h)
    libre = Fraction(3791597, 3**14)
    uno = 212383
    assert uno % 3 == 1
    conteos = {}
    f = [0]*minimo[h]+[1]*(h+1-minimo[h])
    for j in range(h, 15, -1):
        if j <= 16+327:
            for w in range(minimo[j],j+1):
                conteos[j,w] = f[w]
        if j > 16:
            m = minimo[j-1]
            f = [0]*m+[x+y for x,y in zip(f[m:j],f[m+1:j+1])]
    universo = 1 << (h-16)
    total = []
    for linea in referencia.read_text().splitlines():
        total.append(Fraction(*map(int,linea.split())))
    vivas, piloto, ipp, anterior = total
    assert Fraction(f[11],universo) == vivas
    assert 467*libre*conteos[33,21]/universo == ipp
    assert piloto-ipp == anterior
    resumen = []
    for nombre, datos in (("individuales",filas),("grupos",raices),
                          ("pareja",[r for r in raices if int(r["a"]) == 8670])):
        suma = Fraction(0)
        nuevas = 0
        for r in datos:
            j, w = int(r["j"]), int(r["w"])
            if r["inversa"] == "1" and r["fuera_binario"] == "1":
                n = int(r.get("cantidad",1))
                suma += Fraction(n,1 << j)
                nuevas += n*conteos[16+j,11+w]
        gana = nuevas*libre/universo
        assert 0 < gana <= suma*libre and gana < anterior
        print(nombre,"sin prolongar",decimal(suma*libre),"a",h,decimal(gana),
              "fracción del hueco",decimal(gana/anterior))
        resumen.append(gana)
    assert 0 < resumen[2] < resumen[1] < resumen[0] < anterior
    salida.write_text("".join(f"{x.numerator} {x.denominator}\n" for x in resumen),
                      encoding="ascii")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    p = ArgumentParser(description=__doc__)
    for op in ("evidencia","referencia","salida"):
        p.add_argument("--"+op,type=Path,required=True)
    p.add_argument("--h",type=int,required=True)
    calcular(**vars(p.parse_args()))
