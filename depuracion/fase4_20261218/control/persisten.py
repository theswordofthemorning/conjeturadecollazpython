"""Medir las salidas k≥26 sin ampliar las consultas de la fase 3."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import csv
import sys

P4 = Path(__file__).resolve().parents[1]
CRUCE = P4.parent/"zorro20261213"/"cruce20261218"
sys.path.insert(0, str(CRUCE/"control"))
from codigos import Prueba, Precios
from resumen import viable


@lru_cache(None)
def inverso(c, h):
    # Permitir duplicaciones incluso antes de la primera inversión impar.
    # Más de piso(log2(3^h)) pasos no mejoran la palabra vacía.
    mejor = Fraction(1)
    cola = [(c, 0, 0)]
    while cola:
        y, i, a = cola.pop()
        mejor = max(mejor, Fraction(3**a, 1 << i))
        if a == h or (2 << i) > 3**h:
            continue
        cola.append((2*y, i+1, a))
        if y%3 == 2:
            cola.append(((2*y-1)//3, i+1, a+1))
    return mejor


def admite(y, j, w, signo):
    if Fraction(3**w, 2**j) < inverso(y%729, 6):
        return False
    if signo:
        return Fraction(3**(w+1), 2**j) >= inverso((3*y+y%3)%2187, 7)
    return Fraction(3**(w-1), 2**j) >= inverso(y//3%243, 5)


def fisico(r, d, w16, k, tope):
    x = r
    for _ in range(16):
        x = (x if x%2 == 0 else 3*x+1)//2
    u0 = 5 if k%2 else 13
    m = 2**(d+3*k+5)
    t = (pow(3**(w16+2), -1, m)*((2*8**k*u0-5)*2**d-x))%m
    y = r+589824*t
    w = 0
    for j in range(tope+1):
        if j >= 30:
            yield j, t, y, w
        if y%2:
            w += 1
            y = 3*y+1
        y //= 2


def edad(r, d, w16, c, w, t14, modelo, tope):
    # Desde j=16+d se lee 110. La fase 0 tiene resto 1 y es impar.
    # A nueve pasos completos se han consumido seis impares.
    limite = max(30, 16+d+9)
    registro = {}
    for j, t, y, peso in fisico(r, d, w16, 26, tope):
        fase = (j-16-d)%3
        assert t%16384 == t14 and y%729 == c and peso == w
        assert y%3 == (1 if fase == 0 else 2)
        if j < 16+d+78:
            assert y%2 == int(fase != 2)
        if j >= limite:
            assert c == (-5, -7, -10)[fase]%729
        pasa = viable(modelo, j, w, 2*c+1)
        assert pasa == admite(y, j, peso, 1)
        if not pasa:
            assert j < limite+3
            return j
        if j >= limite:
            if fase in registro:
                previo, u = registro[fase]
                assert c == previo and w == u+2
            registro[fase] = c, w
        w += int(fase != 2)
        c = ((c if fase == 2 else 3*c+1)*365)%729
    return 0


def principal(archivo, detalle, tope):
    modelo = Prueba(Precios(7), 6)
    causa = Counter()
    clases = Counter()
    masa = Counter()
    nuevos = {}
    visto = set()
    with archivo.open() as f, detalle.open("w") as g:
        print("r,d,marca30,falla,libres", file=g)
        for fila in csv.DictReader(f):
            r, peso, d, t, w, c, m0, m = [int(v) for v in fila.values()]
            assert r not in visto
            visto.add(r)
            if r%65536 == 15775:
                assert d == 0
                # La segunda imitación exige X=6 módulo 8, aquí X=3.
                assert (r+589824*t)%65536 == 15775
                assert (42644+177147*((r+589824*t)//65536))%8 == 3
            fallo = edad(r, d, peso, c, w, t, modelo, tope) if m else -1
            causa[fallo] += 1
            libre = m if fallo == 0 else 0
            if libre:
                clases[d] += 1
                masa[d] += libre
                nuevos[r] = Fraction(libre, 3**14*2**(d+5))*Fraction(8, 7)
            print(r, d, m, fallo, libre, sep=",", file=g)
    assert len(visto) == 6800
    print("consultas", 30, tope, "fallos (-1 anteriores, 0 sobrevive)", sorted(causa.items()))
    print("d, casas, partes por casas", [(d,clases[d],masa[d]) for d in sorted(clases)])
    incremento = sum(nuevos.values(), Fraction(0))/589824/8**26
    print("ganancia global de la unión k≥26", incremento)
    print("casas con ganancia", len(nuevos))
    with (P4/"evidencia"/"17.csv").open() as f:
        h46 = next(csv.DictReader(f))
        assert h46["H"] == "46"
        antes = 1-Fraction(int(h46["resto_con_nueve"])*6800, int(h46["denominador"])*589824)
    assert 0 < incremento < 1-antes
    print("anterior a 46", antes, "tras la unión", antes+incremento)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--detalle", required=True, type=Path)
    p.add_argument("--tope", required=True, type=int, choices=range(46, 94))
    args = p.parse_args()
    principal(args.tabla, args.detalle, args.tope)
