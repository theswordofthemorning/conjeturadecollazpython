"""Clasificar los nodos de cada cadena activa por fecha de salida en su octava."""
import argparse
from collections import Counter
from functools import lru_cache

from control_cierre_techo import valor
from control_densidad_circuitos import datos, raiz
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


@lru_cache(maxsize=None)
def corte(h):
    return raiz(h)


def revisar(M):
    pares, entradas, cierres, _ = grafo((M-17)//24, -1)
    exigir(not cierres, cierres[:5])
    abiertos, _ = separar(pares, entradas)
    minimos = {m for m in range(2, M+1) if m % 12 in (3, 7)
               and valor(m) % 4 == 3 and m not in entradas}
    caminos = {c[0]: c for c in abiertos}
    exigir(caminos.keys() <= minimos, M)
    clases = Counter()
    longitudes = []
    etiquetas = set()
    mayores = []
    for m in sorted(minimos):
        c = caminos.get(m, [m])
        n = valor(c[-1])//36
        exigir(24*n+17 > M and n not in etiquetas, (c, n))
        etiquetas.add(n)
        longitudes.append(len(c))
        for x in c:
            h = x.bit_length()-1
            y = x
            for i in range(h):
                k = indice_exterior(M, y)
                if k is not None:
                    exigir(k == n and y > M, (x, i, k, n))
                    clases["temprana"] += 1
                    break
                y = paso(y)
            else:
                if y > corte(h):
                    clases["alto"] += 1
                else:
                    _, precio = datos(x, h)
                    exigir(precio and x < precio[0] <= M, (M, x, h, precio))
                    clases["comun"] += 1
                    mayores.append((x, precio[0]))
    exigir(sum(clases.values()) == sum(longitudes), clases)
    longitudes.sort(reverse=True)
    print(M, len(minimos), sum(longitudes), max(longitudes, default=0),
          sum(longitudes[:10]), clases["temprana"], clases["alto"], clases["comun"])
    if mayores:
        print("Primeros pares de origen y precio compartido", sorted(mayores)[:3])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.techos) < 1:
        parser.error("Se requieren techos positivos")
    print("M mínimos nodos máximo diez_mayores temprana alto común")
    for M in args.techos:
        revisar(M)


if __name__ == "__main__":
    main()
