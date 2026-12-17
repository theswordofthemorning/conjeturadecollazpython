"""Comparar la partición acumulada con el mínimo entre las fuentes recorridas."""
import argparse
from collections import Counter

from control_regreso_total import exigir, hojas
from control_umbral_entrante import comprobar, salida


def precio(t):
    if t % 9 == 4:
        return 1
    if t % 27 == 10 or t % 9 == 6:
        return 2
    if t % 81 == 28 or t % 9 == 3 or t % 27 in (18, 25):
        return 3
    if t % 9 == 1 or t % 27 in (9, 16) or t % 81 in (34, 54):
        return 4
    if t % 243 in (61, 142):
        return 6
    return 5


def revisar(hasta):
    clases = Counter(precio(t) for t in range(243) if t % 3 != 2)
    exigir([clases[k] for k in range(1, 7)] == [27, 36, 48, 39, 10, 2], clases)
    # Este tope incluye los testigos de la construcción, aunque pueden
    # existir más fuentes por encima de él.
    tope = (8*hasta+4)//3
    mejores = {}
    for n in range(tope+1):
        t, k = salida(n)
        if 1 < t <= hasta and (t not in mejores or k < mejores[t][0]):
            mejores[t] = k, n
    votos = Counter()
    minimos = {}
    vistos = set()
    for t in range(2, hasta+1):
        if hojas(t) != {t}:
            continue
        k, n = mejores[t]
        exigir(precio(t) == precio(t % 243) == k, (t, n, k, precio(t)))
        exigir(comprobar(n)[1:] == (t, k), (t, n))
        votos[k] += 1
        vistos.add(t % 243)
        minimos.setdefault(k, (t, n))
    exigir(votos.total() == len(mejores), (votos, len(mejores)))
    print("clases por coste", sorted(clases.items()))
    print("2 ≤ t ≤", hasta, "0 ≤ n ≤", tope, "clases vistas", len(vistos))
    print("terminales", votos.total(), "por coste mínimo", sorted(votos.items()))
    print("primeros pares (t,n) por coste", sorted(minimos.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 2:
        parser.error("Se requiere hasta ≥ 2")
    revisar(args.hasta)


if __name__ == "__main__":
    main()
