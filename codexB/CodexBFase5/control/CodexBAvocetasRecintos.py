"""Avocetas. Certificados de franjas y recintos del atajo T sobre positivos.

Las dos lecturas son independientes. Una recorre las columnas de [1,L] por
fecha. La otra cierra el grafo desde sus orígenes y halla sus componentes.
La segunda se ejecuta sólo después del certificado finito de la primera.
"""

import argparse
import csv
import json
import sys
from pathlib import Path


def exige(prueba, *contexto):
    if not prueba:
        raise ValueError(contexto)


def paso(y):
    return (3 * y + 1) // 2 if y & 1 else y // 2


def por_fecha(M, K):
    L = (3 * M + 1) // 2
    actuales = list(range(L + 1))
    menor = {i: (i, 0) for i in range(1, L + 1)}
    plazos = [0] * (L + 1)
    socios = {}
    historia = []
    dentro = None
    origenes = []
    cierre = None
    vivos = L - 1
    arriba = L - M
    for j in range(1, K + 1):
        nuevos = 0
        for n in range(1, L + 1):
            y = actuales[n] = paso(actuales[n])
            rival = menor.get(y)
            if rival is None or n < rival[0]:
                menor[y] = n, j
                if rival is None:
                    nuevos += 1
            elif n > rival[0] and not plazos[n]:
                plazos[n] = j
                socios[n] = [j, y, *rival]
                vivos -= 1
                arriba -= int(n > M)
        historia.append([j, vivos, arriba, nuevos, len(menor)])
        if not nuevos and cierre is None:
            cierre = j
        if not arriba and dentro is None:
            dentro = j
            exige(cierre is not None, "el recinto aún crece", M, j)
            origenes = [n for n in range(2, M + 1) if not plazos[n]]
        if not vivos:
            break
    exige(dentro is not None, "franja sin cubrir en el plazo pedido", M, K)
    return dentro, cierre, origenes, historia, menor, socios, plazos


def por_grafo(M, d, C):
    L = (3 * M + 1) // 2
    grafo = {}
    primer_origen = {}
    componentes = {}
    ciclos = {}
    repeticion = {}
    for n in range(1, L + 1):
        tramo = {}
        x = n
        while x not in componentes and x not in tramo:
            exige(len(grafo) < C, "se rebasa el recinto", M, n, x)
            tramo[x] = len(tramo)
            primer_origen[x] = n
            par = x % 2 == 0
            grafo[x] = x // 2 if par else x + (x + 1) // 2
            x = grafo[x]
        if x in tramo:
            ciclo = list(tramo)[tramo[x]:]
            clave = min(ciclo)
            ciclos[clave] = (n, ciclo)
            for z in ciclo:
                repeticion[z] = len(ciclo)
        else:
            clave = componentes[x]
        for z in reversed(tramo):
            componentes[z] = clave
            if z not in repeticion:
                repeticion[z] = repeticion[grafo[z]] + 1
    exige(all(y in grafo for y in grafo.values()), "grafo no cerrado")
    recinto = set(range(1, M + 1))
    for n in range(M + 1, L + 1):
        y = n
        for _ in range(d):
            recinto.add(y)
            y = grafo[y]
    exige(recinto == grafo.keys(), "conjuntos distintos", M)
    return grafo, componentes, ciclos, primer_origen, repeticion


def comprueba_plazo(grafo, por_origen, componentes, ciclos, L, H):
    """Lee H en binario. Salta r fechas y guarda el menor para 0 <= k < r."""
    saltos = grafo
    menor = {n: n for n in range(1, L + 1)}
    for bit in bin(H)[3:]:
        # De r a 2r. Los mínimos de la primera mitad recorren r pasos más.
        copia = menor.copy()
        for y, n in menor.items():
            z = saltos[y]
            if z not in copia or copia[z] > n:
                copia[z] = n
        menor = copia
        saltos = {n: saltos[y] for n, y in saltos.items()}
        if bit == "1":
            for n in range(1, L + 1):
                y = saltos[n]
                if y not in menor or menor[y] > n:
                    menor[y] = n
            saltos = {n: grafo[y] for n, y in saltos.items()}
    exige(H >= 0, "fecha negativa")
    resultado = [saltos[n] if H else n for n in range(1, L + 1)]
    for n, y in enumerate(resultado, 1):
        if y not in menor or menor[y] > n:
            menor[y] = n
    exige(por_origen == menor, "menores al plazo", H)
    ganan = []
    for n, y in enumerate(resultado, 1):
        x = menor[y]
        if n == x:
            ganan.append(n)
        exige((n == x) == (n == ciclos[componentes[n]][0]), "clase", n, y)
    exige(ganan == sorted(a for a, _ in ciclos.values()), "representantes")
    return ganan


def caso(M, K, carpeta, exhaustivo):
    L = (3 * M + 1) // 2
    d, c, sin_resolver, historia, menor, socios, plazos = por_fecha(M, K)
    N = M + (L - M) * d
    C = len(menor)
    exige(c <= d and C <= N, "cotas", M)
    grafo, componentes, ciclos, primer_origen, repeticion = por_grafo(M, d, C)
    exige(grafo.keys() == menor.keys(), "vértices", M)
    U = max(repeticion[n] for n in range(1, L + 1))
    exige(1 <= U <= C, "plazo de repetición", M, U, C)
    for a, (x, k) in menor.items():
        exige(k < U and primer_origen[a] <= x, "menor de un vértice", a)
    fechas = {U - 1, U}
    if C <= 4096:
        fechas.update({C, 2 * C, N, 2 * N})
    for H in sorted(fechas):
        ganan = comprueba_plazo(grafo, primer_origen, componentes, ciclos, L, H)
    if exhaustivo or carpeta is not None:
        for n in range(M + 1, L + 1):
            j, y, x, k = socios[n]
            exige(0 <= k <= j <= d and x < n, "fechas", n)
            u, v = n, x
            for _ in range(j):
                u = grafo[u]
            for _ in range(k):
                v = grafo[v]
            exige(u == y == v, "socio", n)
    if carpeta is not None:
        datos = dict(base=M, limite=L, plazo=d, primer_cierre=c, tamano=C,
                     cota=N, repeticion=U, historia=historia, origenes=sin_resolver,
                     ganan=ganan, ciclos=ciclos, grafo=grafo,
                     socios={n: socios[n] for n in range(M + 1, L + 1)})
        (carpeta / f"recinto{M}.json").write_text(
            json.dumps(datos, separators=(",", ":")) + "\n", encoding="utf-8")
    return (M, L, d, len(sin_resolver), c, C, max(grafo), N, 2 * C, 2 * N, U, U - 1,
            len(ciclos), max(plazos) if all(plazos[2:]) else "")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bases", type=int, nargs="+", required=True)
    p.add_argument("--pasos", type=int, required=True)
    p.add_argument("--detalle", type=Path)
    p.add_argument("--cotejar-socios", action="store_true")
    a = p.parse_args()
    exige(a.pasos > 0 and min(a.bases) > 0, "parámetros")
    if a.detalle is not None:
        a.detalle.mkdir(exist_ok=True, parents=True)
    salida = csv.writer(sys.stdout, lineterminator="\n")
    salida.writerow(["M", "L", "plazo_franja", "pendientes_base", "primer_cierre",
                     "cardinal", "maximo", "cota", "doble_cardinal", "doble_cota",
                     "primera_vuelta_comun", "clasificacion",
                     "ciclos", "plazo_todos_los_mayores_que_uno"])
    for M in a.bases:
        salida.writerow(caso(M, a.pasos, a.detalle, a.cotejar_socios))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
