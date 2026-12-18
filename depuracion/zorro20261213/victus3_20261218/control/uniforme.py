"""Prefijos que recuperan altura antes de empalmar una cola válida arbitraria."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv

from inversas import construye, decimal, limites
from sitios import paso, x


def arranque(raiz, m, barrera):
    letras = (raiz/"datos/perfil_30.txt").read_text().strip()
    with (raiz/"datos/ramas_ipp.csv").open() as f:
        ipp = {int(r["t_mod_131072"]) for r in csv.DictReader(f)}
    assert len(ipp) == 467
    piso = limites(33)
    bucket = Counter()
    for a in range(1<<17):
        y = x(a)
        w = 11
        nuevo = True
        signo = letras[a % 16384]
        b = {"-": -1, "<": 1, ">": 0, "=": 2, ".": 2}[signo]
        for j in range(16,34):
            if w < piso[j]:
                break
            nuevo = nuevo and w >= barrera[y%m][j]
            if j == 33:
                if a in ipp:
                    assert b == -1 and not nuevo
                    b = 2
                bucket[w,y%m,b,nuevo] += 1
            else:
                if j >= 30 and b in (0,1) and y%3 == 1:
                    b = -1 if y%2 == b else 2
                w += y%2
                y = paso(y)
    return bucket


def prefijos(h,d,estado,destinos,barrera,tipo):
    piso = limites(h)
    contador = 0
    pendientes = estado
    for j in range(33,h+1):
        siguiente = Counter()
        contador *= 2
        for (w,c,b,activo), cantidad in pendientes.items():
            if tipo != "previo" and b == 2:
                continue
            if tipo == "vivo":
                if not activo:
                    continue
                listo = b == -1 and w >= 11+d+piso[j-16-d]
            elif tipo == "ganado":
                listo = not activo and b == -1 and w >= 11+piso[j-16]
            else:
                listo = b == 2 and w >= 11+piso[j-16]
                if b == -1:
                    continue
            if listo:
                contador += cantidad
                continue
            if j == h:
                continue
            for e in range(2):
                v = w+e
                if v < piso[j+1]:
                    continue
                z = destinos[c][e]
                k = b
                if k in (0,1) and c%3 == 1:
                    k = -1 if e == k else 2
                if tipo == "previo":
                    z = z%3
                flag = activo and v >= barrera[z][j+1] if tipo != "previo" else True
                if tipo == "ganado" and not flag:
                    z = z%3
                siguiente[v,z,k,flag] += cantidad
        pendientes = siguiente
    return Fraction(contador, 1 << (h-16))


def control(piloto, h, d):
    assert 33 <= h <= 1024 and 1 <= d <= 10
    m, residuos, destinos, _, barrera = construye(h,d)
    assert len(residuos) == 2*3**(d-1)
    entrada = arranque(piloto,m,barrera)
    valores = [prefijos(h,d,entrada,destinos,barrera,t) for t in ("previo","ganado","vivo")]
    previo,ganado,vivo = valores
    assert 0 < ganado and 0 < vivo and 0 < previo < 1
    assert sum(valores) <= 1
    print("Corte",h,"D",d)
    for k,x0 in zip(("previo", "ganado","vivo"),valores):
        print(k,x0,decimal(x0))
    print("El nuevo resto sobre el anterior está entre",decimal(vivo/(1-previo)),
          "y",decimal(1-ganado/(1-previo)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--piloto",type=Path,required=True)
    p.add_argument("--h",type=int,required=True)
    p.add_argument("--d",type=int,required=True)
    control(**vars(p.parse_args()))
