"""Segunda implementación para los 6800 mínimos y los cortes negativos.

Itera por longitud, calcula el peso admisible por comparación entera y
elimina residuos con una bajada comprobada en el representante de su
segunda vuelta. En los centros comprueba el cociente en vez del piso.
"""

import argparse
from collections import Counter
import csv
from fractions import Fraction
import gzip
import json
from pathlib import Path


def exige(ok, detalle):
    if not ok:
        raise ValueError(detalle)


def pasos(n, L):
    sitios = [n]
    pesos = [0]
    for _ in range(L):
        bit = n & 1
        n = (n+bit*(2*n+1)) >> 1
        sitios.append(n)
        pesos.append(pesos[-1]+bit)
    return sitios, pesos


def lecturas(bits):
    M = 1 << bits
    tabla, admitidos = [], []
    for n in range(M, 2*M):
        v, p = pasos(n, bits)
        if min(v[1:]) >= n:
            admitidos.append(n-M)
        else:
            j = next(i for i in range(1, bits+1) if v[i] < n)
            exige(3**p[j] < 2**j, (n, j))
        tabla.append((v[-1]-3**p[-1], 3**p[-1], p[-1]))
    siguiente = []
    j = 0
    for u in range(M):
        while admitidos[j] < u:
            j += 1
        siguiente.append(admitidos[j]-u)
    return tabla, siguiente


def buscar(X, Z, L, datos):
    """Verificar T^k(y)=Z con 0<y<X. Se necesitan sólo las llegadas
    desde y que mantienen el piso X hasta el destino.
    """
    bits, tabla, siguiente = datos
    mascara = (1 << bits)-1
    exige(Z >= X > max(2 << bits, L), (X, Z, L))
    triple, q, p = 3*Z, 1, 0
    for k in range(1, L+1):
        triple *= 2
        while p < k and (2*X-1)*3*q <= triple:
            q *= 3
            p += 1
        # p es el mayor peso permitido por el primer paso. Un peso
        # menor queda fuera por 3*(2*X-1)>3*X-3+p.
        if (2*X-1)*q > triple or triple > (3*X-3+p)*q:
            continue
        bajo = max((2*X+1)//3, (triple-p*q+3*q-1)//(3*q))
        alto = min(X-1, triple//(3*q))
        y = bajo
        while y <= alto:
            if k >= bits:
                y += siguiente[y & mascara]
            else:
                y |= 1
            if y > alto:
                break
            v, resto = y, k
            while resto >= bits:
                c, a, peso = tabla[v & mascara]
                v = c+a*(v >> bits)
                resto -= bits
                if v < X:
                    break
            else:
                for _ in range(resto):
                    v = v//2 if v%2 == 0 else (3*v+1)//2
                if v == Z:
                    ruta, pesos = pasos(y, k)
                    if min(ruta[1:]) >= X:
                        exige(ruta[-1] == Z and pesos[-1] == p, ("llegada", X, k, y))
                        yield y, ruta, pesos
            y += 1


def tarifa(t):
    return max(0, t[4]-t[3]-2)


def cotejo_positivo(fila, fuente, datos):
    r, x, esquinas, mejor, viejo, frontera = fila
    exige(x == fuente["origen"] == r+589824*fuente["t"], ("origen", r))
    n = fuente["primer_descenso"]
    v, w = pasos(x, n)
    exige(min(v[:-1]) == x and v[-1] < x and n >= 390, ("caída", r))
    J = n-1
    fecha = {z: j for j, z in enumerate(v[:n])}
    exige(len(fecha) == n, ("repetición", r))
    puntos = [[n, 0, v[-1], w[-1], 0]]
    for y, z, p in buscar(x, v[J], J+721, datos):
        i = next(j for j, t in enumerate(z) if t in fecha)
        d = fecha[z[i]]
        exige(d+len(z)-1-i == J, ("sufijo", r))
        if i <= 721:
            puntos.append([d, i, y, w[d], p[i]])
    minimos, reglas = {}, {}
    for t in puntos:
        d, k, y, a, b = t
        minimos[d] = min(minimos.get(d, t), t)
        D = max(d, 16)
        coste = tarifa(t)
        reglas[D] = min(reglas.get(D, (coste, t)), (coste, t))
    es = [t for d, t in sorted(minimos.items()) if
          not any(s[0] < d and s[1] <= t[1] for s in puntos)]
    fr = [t for D, (coste, t) in sorted(reglas.items()) if
          not any(max(s[0], 16) < D and tarifa(s) <= coste for s in puntos)]
    elegida = min((s for s in puntos if s[0] <= 389), default=None, key=lambda s: (tarifa(s), s))
    exige(es == esquinas and fr == frontera and mejor == elegida, ("frontera", r, es, fr, mejor))
    exige(viejo == (tarifa(mejor) if mejor and tarifa(mejor) <= 14 else -1), ("recibo", r))
    for t in fr+es:
        d, k, y, a, b = t
        D = max(d, 16)
        u = 2+tarifa(t)
        origen = 2**D*3**u
        socio = 2**(D-d+k)*3**(u+a-b)
        exige(0 < socio <= origen and y < x and u+a >= b, ("pendientes", r, t))
        # Llevar directamente constantes e incrementos al punto común.
        def elevar(n, paso, j):
            for _ in range(j):
                exige(paso%2 == 0, ("paridad", r, j))
                if n%2:
                    n, paso = 3*n+1, 3*paso
                n, paso = n//2, paso//2
            return n, paso
        exige(elevar(x, origen, d) == elevar(y, socio, k), ("identidad", r, t))
    return x, mejor, frontera


def verifica_centros(X, J, fila, datos, admitir_centros=False):
    bits, tabla, _ = datos
    mascara = (1 << bits)-1
    sitios, pesos = pasos(X, J)
    W, Z = pesos[-1], sitios[-1]
    exige(min(sitios) == X and all(3**pesos[j] > 2**j for j in range(1, J+1)),
          ("guía alta", X, J))
    K, P = J+299, W+189
    exige(next(buscar(X, Z, K, datos), None) is None, ("visita de reloj corto", X, J))
    niveles = fila["niveles"]
    exige((fila["peso"], fila["p"], fila["desde"]) == (W, P, K+1), ("corte", X))
    # Para todas estas profundidades la exclusión usa intervalos
    # racionales y el máximo cociente permitido en los cortes de bloque.
    cuenta, centros = 0, []
    for d in range(K+1, K+1+niveles):
        precio = Fraction(2**d, 2**J*3**189)
        fin = Fraction(Z*2**d, 3**P)
        inicio = fin-precio*Fraction(P, 3)
        a, b = -(int((-inicio)//1)), int(fin)
        candidatos = range(a+(1-a%2), b+1, 2)
        cuenta += len(candidatos)
        limites = []
        w = 0
        for j in range(bits, d+1, bits):
            while 2**j*precio.denominator > precio.numerator*3**w:
                w += 1
            limites.append(w)
        limites = list(enumerate(limites, 1))
        ultimos = d%bits
        for y in candidatos:
            n = y
            w = 0
            for i, piso in limites:
                c, m, p = tabla[n & mascara]
                w += p
                if w < piso or w > P:
                    break
                n = c+m*(n >> bits)
            else:
                for _ in range(ultimos):
                    w += n%2
                    n = n//2 if n%2 == 0 else (3*n+1)//2
                if w == P and n == Z:
                    _, ws = pasos(y, d)
                    if all(Fraction(2**i, 3**q) <= precio for i, q in enumerate(ws)):
                        centros.append((d, y))
    guardados = [(d, int(y)) for d, lote in fila["centros"] for y in lote]
    exige((admitir_centros or not centros) and centros == guardados and
          fila["impares"] == cuenta, ("centros", X, centros))
    l = Fraction(2**(300+niveles), 3**189)
    # Sumar la mayorante por progresiones geométricas de razones 1/4 y 1/2.
    resto = 1-(1/l**2)/(1-Fraction(1, 4))-(Fraction(P, 6)/l)/(1-Fraction(1, 2))
    resto -= sum(Fraction(2**J*3**189, 2**d)**2 for d, _ in centros)
    exige(resto > Fraction(1, 8) and
          resto == Fraction(int(fila["margen_n"]), int(fila["margen_d"])), ("margen", X))
    return cuenta


def negativas(ruta, perfiles, modo, datos):
    esperadas = {}
    for r, (x, m, fr) in perfiles.items():
        if modo == "fijo":
            if m is None or tarifa(m) > 0:
                esperadas[r, 389] = 187 if m is None else tarifa(m)-1
        else:
            b = 187
            for regla in fr:
                if regla[0] > 16:
                    esperadas[r, regla[0]-1] = b
                b = tarifa(regla)-1
            exige(b == -1, ("base binaria ausente", r))
    cuantas = len(esperadas)
    impares = 0
    with gzip.open(ruta, "rt", encoding="utf-8") as f:
        for i, linea in enumerate(f, 1):
            r, n, J, b, a, otros, detalle = json.loads(linea)
            x, _, _ = perfiles[r]
            exige(esperadas.pop((r, J)) == b, ("borde", r, J))
            modulo = 2**J*3**(2+b)
            exige(int(n) == x+modulo*a and 0 <= b <= 187, ("clase", r))
            for t, y, k, p in otros:
                u = x+modulo*t
                v, w = pasos(int(y), k)
                exige(0 < int(y) < u and w[-1] == p and v[-1] == pasos(u, J)[0][-1],
                      ("testigo descartado", r, t))
            impares += verifica_centros(int(n), J, detalle, datos)
            if i%1000 == 0:
                print("Exclusiones", modo, i, impares, flush=True)
    exige(not esperadas, ("faltan", len(esperadas)))
    print("Casillas", modo, cuantas, "impares", impares)


def principal(archivo, evidencia, bits, fijo, frontera):
    exige(8 <= bits <= 17, "bits")
    datos = bits, *lecturas(bits)
    with (evidencia/"minimos373.csv").open(encoding="utf-8", newline="") as f:
        fuente = {int(v["padre"]): {k: int(m) for k, m in v.items()} for v in csv.DictReader(f)}
    perfiles, cuenta = {}, Counter()
    with gzip.open(archivo, "rt", encoding="utf-8") as f:
        for i, linea in enumerate(f, 1):
            fila = json.loads(linea)
            r = fila[0]
            perfiles[r] = cotejo_positivo(fila, fuente.pop(r), datos)
            cuenta[len(fila[-1])] += 1
            if i%1000 == 0:
                print("Positivas", i, flush=True)
    exige(not fuente and len(perfiles) == 6800, ("población", len(perfiles)))
    print("Reglas por mapa", dict(cuenta))
    if fijo:
        negativas(fijo, perfiles, "fijo", datos)
    if frontera:
        negativas(frontera, perfiles, "frontera", datos)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archivo", type=Path, required=True)
    p.add_argument("--evidencia", type=Path, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--fijo", type=Path)
    p.add_argument("--frontera", type=Path)
    args = p.parse_args()
    principal(args.archivo, args.evidencia, args.bits, args.fijo, args.frontera)
