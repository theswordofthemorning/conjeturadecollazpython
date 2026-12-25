"""Medida de visitantes en cada padre a fecha 16 y extensiones de sus tritos.

Para una llegada a T^16(r) contar el centro al invertir el impar de
número w+2. Se cuentan todos los de longitud a lo sumo 27. La masa de
los siguientes se acota, no se los trata como ausentes. El segundo
momento usa 64 iteraciones y el de orden 29/20 usa raíces acotadas
por arriba con racionales. Ver CodexBAvocetasRelojesEnCadaPadre.md.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path

J = 16
FINAL = 27
PASES = 64
PASO = 589824


def pedir(hecho, detalle):
    if not hecho:
        raise ValueError(detalle)


def salto(n, pasos):
    w = 0
    for _ in range(pasos):
        w += n%2
        n = n//2 if n%2 == 0 else (3*n+1)//2
    return n, w


def inversion(x, destino, w):
    """Tramos de a-1 pares seguidos de una inversión impar, a>=1.

    No puede omitirse ninguna derrota previa. Si e<=w+2 y
    2^d 3^w <= 2^16 3^e, entonces d+(w+2-e)<=19.
    En un empate se verifica además el orden del origen.
    """
    p = w+2
    cuenta = [0]*(FINAL-J+1)

    def visita(z, e, d):
        izq, der = 3**w << d, 3**e << J
        if izq < der or (izq == der and z < x):
            raise ValueError(("pase previo", x, z, e, d))
        if e == p:
            pedir(d >= 20, ("inicio del corte", x, d))
            cuenta[d-J] += 1
            return
        if z%3 == 0:
            return
        for a in range(3-z%3, FINAL-d-p+e+2, 2):
            visita(((z << a)-1)//3, e+1, d+a)

    visita(destino, 0, 0)
    return tuple(cuenta[4:])


@cache
def coste(j, p, pasos):
    """Mayorante de alcanzar precio <=1 desde precio 2^j/3^p."""
    if 2**j <= 3**p:
        return Fraction(1)
    if pasos == 0:
        return Fraction(3**(2*p), 2**(2*j))
    return coste(j+1, p, pasos-1)+coste(j+1, p+1, pasos-1)/3


def superior(j, potencia):
    """Techo a 12 decimales de (9/2^j)^(potencia/20)."""
    escala = 10**12
    a, b = 0, escala
    num = 9**potencia*escala**20
    den = 2**(j*potencia)
    while b-a > 1:
        m = (a+b)//2
        if m**20*den >= num:
            b = m
        else:
            a = m
    pedir((b-1)**20*den < num <= b**20*den, ("raíz", j, potencia))
    return Fraction(b, escala)


@cache
def estimaciones(w, tabla):
    """Cada fila de la tabla empieza en j=4 para lambda=16/9."""
    p = w+2
    f = FINAL-J+1
    l = Fraction(2**f, 9)
    dos = sum(n*coste(j, 2, PASES) for j, n in enumerate(tabla, 4))
    dos += Fraction(4, 3)/l**2+p/(3*l)
    otro = sum(n*superior(j, 29) for j, n in enumerate(tabla, 4))
    # Las razones de las colas son menores que 3/8 y 3/4.
    otro += Fraction(8, 5)*superior(f, 29)+Fraction(2*p, 3)*superior(f, 9)
    pedir(dos < Fraction(2, 5) and otro < Fraction(7, 4), ("cota", tabla, dos, otro))
    return dos, otro


def fraccion(q):
    return [str(q.numerator), str(q.denominator)]


def verificar_constantes():
    pedir(173206**2 > 3*10**10 and 273206**20 < 2**29*10**100, "inclinación")
    pedir(8**20 < 3**20*2**29 and 4**20 < 3**20*2**9, "razones")
    for w in range(11, 17):
        for e in range(w+3):
            pedir(((3**w << (20-(w+2-e))) > (3**e << J)), ("tope previo", w, e))


def censar(padres, salida):
    verificar_constantes()
    base = sorted(int(f.split()[0]) for f in padres.read_text(encoding="utf-8").splitlines())
    pedir(len(set(base)) == len(base) == 6800, "catálogo")
    casos = Counter()
    mayor2 = mayor29 = (Fraction(0), 0)
    total = 0
    with salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as z:
            for r in base:
                destino, w = salto(r, J)
                pedir(0 < r < PASO and r%2 and 11 <= w <= 16, ("padre", r, w))
                tabla = inversion(r, destino, w)
                dos, otro = estimaciones(w, tabla)
                datos = [
                    (14, "centros16", "sin_previo", dict(z=destino, w=w, cuentas=tabla)),
                    (8, "coste16", "menos_dos_quintos", dict(tope=fraccion(dos))),
                    (7, "tasa16", "menos_dos", dict(tope=fraccion(otro))),
                ]
                casos[tabla] += 1
                total += sum(tabla)
                mayor2 = max(mayor2, (dos, r))
                mayor29 = max(mayor29, (otro, r))
                fila = [f"P{r}", r, "padre", datos]
                z.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())
    print("Padres", len(base), "tablas distintas", len(casos), "centros", total)
    print("Máximo cuadrático y último padre que lo alcanza", mayor2)
    print("Máximo de orden 29/20 y último padre que lo alcanza", mayor29)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    args = p.parse_args()
    censar(args.padres, args.salida)
