"""Cierres globales de Avocetas. Puente de extremos L por primeros pasos.

Para un intervalo [A,B] buscamos n<=A tal que ningún origen en [1,B]
alcance T^d n en menos de d pasos. El corte d permanece abierto para
todo L del intervalo. Los huecos finales se cierran con la cota de R1467.
"""

import argparse
import csv
import sys
from pathlib import Path


def exige(prueba, *contexto):
    if not prueba:
        raise ValueError(contexto)


def candidato(d, n):
    y = n
    for _ in range(d):
        y = (3*y+1)//2 if y & 1 else y//2
    return y


def techos(d, B):
    alturas = [B]
    for _ in range(1, d):
        alturas.append((3*alturas[-1]+1)//2)
    return alturas


def descarta(y, cotas, maximo):
    """Recorrido recursivo de ambas preimágenes, con presupuesto de búsqueda."""
    nodos = 0

    def recorre(z, k):
        nonlocal nodos
        nodos += 1
        if nodos > maximo or z <= cotas[0]:
            return False
        if z > cotas[k] or z % 3 == 0:
            return True
        if z % 3 == 2 and not recorre(2*z//3, k-1):
            return False
        return recorre(2*z, k-1)

    return recorre(y, len(cotas)-1), nodos


def seleccion(A, d, bits, pruebas):
    # Se prueban primero los destinos más altos de orígenes con una racha
    # inicial de impares. Este orden heurístico sólo sirve para buscar.
    paso = 1 << max(0, A.bit_length()-bits)
    lo = (4*A)//5
    hi = ((A+1)//paso)*paso-1
    filas = ((candidato(d, n), n) for n in range(hi, lo, -paso))
    return sorted(filas, reverse=True)[:pruebas]


def genera(desde, d, bits, pruebas, nodos):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("d", "L_inicial", "L_final", "origen", "destino", "nodos"))
    L = desde
    while L < 2**d-1:
        hallado = False
        for s in (bits, bits+2):
            grupo = seleccion(L, d, s, pruebas)
            for divisor in (4, 8, 16):
                U = min(L+L//divisor, 2**d-2)
                cotas = techos(d, U)
                for y, n in grupo:
                    if (3*n+1)//2 <= U:
                        continue
                    vale, coste = descarta(y, cotas, nodos)
                    if vale:
                        writer.writerow((d, L, U, n, y, coste))
                        sys.stdout.flush()
                        hallado = True
                        L = U+1
                        break
                if hallado:
                    break
            if hallado:
                break
        exige(hallado, "ningún testigo encontrado", L, d)


def comprueba(y, B, d):
    """Cálculo independiente por niveles. Se agrupan pasos inversos pares.

    Desde z>B, tras e duplicaciones su valor sólo aumenta. La próxima
    preimagen impar, si existe, es (2^(e+1)*z-1)/3. Al quedar k pasos
    se aplica la cota 2^k(z+1) <= 3^k(B+1) necesaria para una visita.
    """
    techo = [((B+1)*3**k)//(2**k)-1 for k in range(d)]
    niveles = [[] for _ in range(d)]
    niveles[d-1].append(y)
    visitados = 0
    for k in range(d-1, -1, -1):
        while niveles[k]:
            z = niveles[k].pop()
            visitados += 1
            exige(z > B, "llegada prematura", y, z, k)
            for e in range(k):
                if z > techo[k-e]:
                    break
                z *= 2
                if z % 3 == 1:
                    niveles[k-e-1].append((z-1)//3)
    return visitados


def controla(ruta, desde, d):
    L = desde
    visitas = cantidad = nodos = 0
    with ruta.open(encoding="ascii") as archivo:
        for fila in csv.DictReader(archivo):
            t, lo, hi, n, y, coste = map(int, fila.values())
            exige(t == d and lo == L and lo <= hi < 2**d-1 and 1 <= n <= lo, "tramo", fila)
            z = n
            for _ in range(t):
                z = z//2 if z%2 == 0 else z + (z+1)//2
            exige(y == z, "destino", fila)
            ok, vistos = descarta(y, techos(d, hi), coste)
            exige(ok and vistos == coste, "recursión", fila)
            visitas += comprueba(z, hi, t)
            L = hi+1
            cantidad += 1
            nodos += coste
    exige(L == 2**d-1, "extremo final", L)
    print(f"{cantidad} intervalos desde {desde} hasta {L-1}, corte {d}")
    print(f"Visitas por pasos {nodos}, por bloques {visitas}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--plazo", type=int, required=True)
    p.add_argument("--bits", type=int, default=14)
    p.add_argument("--pruebas", type=int, default=32)
    p.add_argument("--nodos", type=int, default=2000000)
    p.add_argument("--control", type=Path)
    a = p.parse_args()
    exige(4 <= a.plazo <= 512 and 1 <= a.desde < 2**a.plazo-1, "extremos")
    if a.control is None:
        exige(4 <= a.bits <= 24 and min(a.pruebas, a.nodos) > 0, "búsqueda")
        genera(a.desde, a.plazo, a.bits, a.pruebas, a.nodos)
    else:
        controla(a.control, a.desde, a.plazo)


if __name__ == "__main__":
    main()
