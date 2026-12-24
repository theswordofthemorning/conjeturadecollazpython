"""Comprobación independiente de R1292–1331 por enumeración e intervalos.

En cada altura se recorren todas las columnas naturales desde cero. Las
primeras alturas usan todas las salidas anteriores. La pertenencia al interior
se contrasta formando hacia delante todos los valores visitados. Los
intervalos de logaritmos usan exclusivamente Fraction, sin bibliotecas externas.
"""
import argparse
import csv
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path


def exige(ley, dato):
    if not ley:
        raise ValueError(dato)


def cotas_log(x, pasos):
    """Intervalo cerrado para ln x con 1 <= x <= 3, en fracciones exactas."""
    exige(1 <= x <= 3, ("log", x))
    t = (Fraction(x)-1)/(x+1)
    cuadrado = t*t
    termino = t
    suma = Fraction(0)
    for i in range(pasos):
        suma += 2*termino/(2*i+1)
        termino *= cuadrado
    return suma, suma+2*termino/((2*pasos+1)*(1-cuadrado))


def encierra(a, b, decimales):
    exige(0 < a <= b, "intervalo")
    escala = 10**decimales
    return Fraction(a*escala//1, escala), Fraction(-(-b*escala//1), escala)


def imprime(nombre, a, b, decimales):
    def literal(x):
        n = int(x*10**decimales)
        return f"{n//10**decimales},{n%10**decimales:0{decimales}d}"

    inferior, superior = encierra(a, b, decimales)
    print(nombre, literal(inferior), "<= valor <=", literal(superior))
    exige(superior-inferior <= Fraction(2, 10**decimales), nombre)


def exponente():
    pasos = 56
    a, b = cotas_log(2, pasos)
    c, d = cotas_log(3, pasos)
    u, v = encierra(a/d, b/c, 24)
    imprime("ln(2)/ln(3)", u, v, 18)
    # -p log p = p log(1/p). Se separan factores positivos y crecientes.
    inferior = superior = Fraction(0)
    for x, y in ((u, v), (1-v, 1-u)):
        inferior += x*cotas_log(1/y, pasos)[0]
        superior += y*cotas_log(1/x, pasos)[1]
    imprime("exponente binario", inferior/b, superior/a, 18)
    imprime("distancia a 19/20", Fraction(19, 20)-superior/a,
            Fraction(19, 20)-inferior/b, 18)


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def recorre(d, i, interior):
    frontera = 2**d
    alto = 3*frontera+i
    resiste = firme = True
    peso = 0
    x = i
    if i:
        interior.add(x)
    for n in range(1, d+1):
        peso += x % 2
        x = paso(x)
        alto = paso(alto)
        if i:
            interior.add(x)
        resiste &= alto >= frontera
        firme &= 3**peso >= 2**n
    exige(alto == x+3**(peso+1), (d, i, "paridad de la rama"))
    return peso, x, resiste, firme


def maximo(d, w, y, alturas):
    niveles = []
    anterior = -1
    for u in range(w+1):
        h = alturas[u, y % 3**u]
        exige(anterior < h <= d, (d, w, y, u, "primera altura"))
        niveles.append(3**u*2**(d-h))
        anterior = h
    p = max(niveles)
    exige(niveles.count(p) == 1, (d, w, y, "empate"))
    return p, niveles.index(p)


def comprueba_codigo(d, i, w, y, u, alturas):
    # Se reconstruye el índice con la inversa de la potencia impar módulo
    # una potencia de dos. El recuento de Lean usa cardinalidades finitas.
    j, r, v = 0, 0, i
    while r < w-u:
        r += v % 2
        v = paso(v)
        j += 1
    k = d-j
    z = y % 3**u
    h = alturas[u, z]
    e = k-h
    b = v % 2**k
    delta = (2**k*z)//(3**u)-b
    exige(e > 0 and 0 <= delta < w*2**e, (d, i, "precio"))
    bajo = i % 2**j
    salida = bajo
    for _ in range(j):
        salida = paso(salida)
    leido = (2**k*z)//(3**u)-delta
    alto = (leido-salida)*pow(3**r, -1, 2**k) % 2**k
    exige(i == bajo+2**j*alto, (d, i, "lectura"))


def comprueba_cotas(d, w, nf, central, registros, preguntas, umbral):
    c = math.comb(d, w)
    if w >= umbral:
        exige(c <= (d+1)*nf, (d, w, "rotación"))
    if d >= 4:
        exige(2**(d//4) <= registros, (d, "récords"))
        exige(central <= 2**25*(d+1)**50*registros, (d, "inferior"))
    exige(preguntas <= 45*central, (d, "superior"))
    exige(preguntas**20 <= 3**20*2**(19*d), (d, "R1191"))


def enumera(tope, destino):
    alturas = {}
    retrasos = {}
    acumuladas = conservadas = registros = 0
    contra = None
    with destino.open("w", encoding="utf-8", newline="") as archivo:
        salida = csv.writer(archivo, lineterminator="\n")
        salida.writerow("d,umbral,binomial,firmes,originales,pendientes,records,"
                        "Q,N,R,nuevas_todas_firmes_sin_record,codigos".split(","))
        for d in range(tope+1):
            umbral = next(w for w in range(d+1) if 3**w >= 2**d)
            central = math.comb(d, umbral)
            interior = set()
            grupos = {}
            por_peso = Counter()
            firmes = Counter()
            for i in range(2**d):
                w, y, resiste, firme = recorre(d, i, interior)
                por_peso[w] += 1
                if firme:
                    firmes[w] += 1
                a = grupos.setdefault((w, y), [True, True, []])
                a[0] &= resiste
                a[1] &= firme
                if firme:
                    a[2].append(i)
                alturas.setdefault((w, y), d)
            q = n = r = excepciones = codigos = 0
            for (w, y), (resiste, todas, indices) in grupos.items():
                if not w:
                    continue
                p, u = maximo(d, w, y, alturas)
                m = 3**w
                if p > m:
                    for i in indices:
                        comprueba_codigo(d, i, w, y, u, alturas)
                        codigos += 1
                if alturas[w, y] < d:
                    exige(p > m, (d, w, y, "repetida"))
                    continue
                for b in (1, 2, 3):
                    z = y+b*m
                    exige((z in interior) == (z < p), (d, w, y, b, "interior"))
                queda = resiste and not (y+2*m in interior and y+3*m in interior)
                exige(queda == (p <= y+3*m), (d, w, y, "última rama"))
                q += resiste
                n += queda
                if queda:
                    retrasos[w, y] = None
                if p == m:
                    exige(queda and todas, (d, w, y, "récord"))
                    r += 1
                    for a in range(max(1, w-4), w+1):
                        par = a, y % 3**a
                        if par in retrasos and retrasos[par] is None:
                            retrasos[par] = d-alturas[par]
                elif todas:
                    excepciones += 1
                    if contra is None:
                        contra = d, w, y, p, u, indices
            acumuladas += q
            conservadas += n
            registros += r
            for w in range(d+1):
                exige(por_peso[w] == math.comb(d, w), (d, w, "binomial"))
                comprueba_cotas(d, w, firmes[w], central, registros, acumuladas, umbral)
            salida.writerow([d, umbral, central, sum(firmes.values()), q, n, r, acumuladas,
                             conservadas, registros, excepciones, codigos])
    histograma = Counter(t for par, t in retrasos.items() if alturas[par]+4 <= tope)
    exige(all(t is not None and 0 <= t <= 4 for t in histograma), ("margen", histograma))
    print("Alturas 0 a", tope, "incluidas. Columnas", 2**(tope+1)-1)
    print("Preguntas originales, pendientes, récords", acumuladas, conservadas, registros)
    print("Hasta", tope-4, "por menor retraso de 0 a 4",
          [histograma[i] for i in range(5)])
    print("Primer caso de todas las copias firmes sin récord", contra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, choices=range(4, 21), required=True)
    parser.add_argument("--salida", type=Path, required=True)
    args = parser.parse_args()
    exponente()
    enumera(args.hasta, args.salida)


if __name__ == "__main__":
    main()
