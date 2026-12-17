"""Precios y picos de mínimos con regreso bajo la marca en redes pequeñas."""
import argparse
from array import array

from control_precio_minimo import aristas
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from control_todo_doble import techo
from red_finita import indice_exterior


def revisar(X, pasos):
    M = techo(X)
    padre = array("I", range(M+1))
    for h in range(2, M+1):
        anadir(padre, h)
    casos = {}
    for m in range(2, X+1):
        if representante(padre, m) != m:
            continue
        orbita = [m]
        for _ in range(pasos):
            orbita.append(paso(orbita[-1]))
            if orbita[-1] < m:
                break
        if orbita[-1] >= m:
            continue
        j = len(orbita)-1
        v = next(i for i in range(j) if indice_exterior(M, orbita[i]) is not None)
        a = indice_exterior(M, orbita[v])
        c = 24*a+17
        if 2*M >= 36*a+26 or c >= 16*M:
            continue
        exigir(v+2 < j and orbita[v+2] == 27*a+20, (m, a, v))
        if max(orbita[v+3:]) >= 27*a+20:
            continue
        pico = max(orbita)
        exigir(2*M < pico < 72*M, (X, m, pico))
        exigir(all(indice_exterior(c, t) is None for t in orbita), (X, m, c))
        casos[m] = (c, j, pico, orbita[-1])
    destinos = {}
    for m, (c, _, _, destino) in casos.items():
        destinos.setdefault(c, []).append((m, destino))
    vistos = set()
    tempranos = 0
    for h in range(M+1, max((v[0] for v in casos.values()), default=M)+1):
        padre.append(h)
        anteriores = {representante(padre, x) for x in aristas(h)}
        anadir(padre, h)
        if not anteriores:
            continue
        perdidos = anteriores-{representante(padre, h)}
        for m in perdidos.intersection(casos):
            c = casos[m][0]
            exigir(M < h <= c and h % 24 == 17 and h not in vistos, (h, c, m))
            vistos.add(h)
            tempranos += h < c
        for m, destino in destinos.get(h, ()):
            exigir(representante(padre, m) == representante(padre, destino), (h, m))
    exigir(len(vistos) == len(casos), (X, len(casos), len(vistos)))
    print("X", X, "M", M, "casos", len(casos), "precio menor que la marca", tempranos,
          "máximos de precio, plazo y pico", max(vistos, default=0),
          max((v[1] for v in casos.values()), default=0),
          max((v[2] for v in casos.values()), default=0))
    return len(casos)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limites", type=int, nargs="+", required=True)
    parser.add_argument("--pasos", type=int, required=True)
    args = parser.parse_args()
    if min(args.limites) < 2 or args.pasos < 1:
        parser.error("Usar límites desde dos y un número positivo de pasos")
    print("total", sum(revisar(x, args.pasos) for x in args.limites))


if __name__ == "__main__":
    main()
