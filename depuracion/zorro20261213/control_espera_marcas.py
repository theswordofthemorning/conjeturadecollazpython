"""Comprobar las dos pérdidas al pasar de marcas a mínimos con plazo."""
import argparse
from array import array

from control_demora_diadica import arboles, tarda
from control_longitud_prefijos import umbrales, directo
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from red_finita import indice_exterior


def visita(M, x):
    camino = []
    vistos = set()
    while x not in vistos:
        n = indice_exterior(M, x)
        if n is not None:
            return n, camino
        camino.append(x)
        vistos.add(x)
        x = paso(x)
    return None, camino


def pequenos(M, minimos, l, acumulada):
    limite = 2**l
    candidatos = {x for x in minimos if x < limite}
    lentos = {x for x in candidatos if tarda(x, l)}
    saltan = set()
    for x in range(limite):
        y = x
        w = 0
        for i in range(l+1):
            if 2*limite*3**w >= M*2**i:
                saltan.add(x)
                break
            w += y % 2
            y = paso(y)
    exigir(candidatos <= lentos | saltan, (M, l))
    exigir(len(lentos) <= acumulada and M*len(saltan) <= 2*limite**2, (M, l))
    exigir(M*len(candidatos) <= M*acumulada+2*limite**2, M)
    return len(candidatos), len(lentos), len(saltan)


def controlar(M, padre, anchos):
    minimos = {x for x in range(2, M+1) if representante(padre, x) == x}
    h = (9*(M+1)-1).bit_length()-1
    maximos = umbrales(h)
    q = maximos[h-1]
    D = sum(directo(h, t, q, maximos) for t in range(h))
    borde = 3*h*h+h*(h+1)
    marcas = set()
    usados = set()
    longitudes = []
    for x in minimos:
        n, valores = visita(M, x)
        if n is None:
            continue
        exigir(n not in marcas and usados.isdisjoint(valores), (M, x, n))
        marcas.add(n)
        usados.update(valores)
        exigir(all(y < 2**h for y in valores[:-h]), (x, h))
        longitudes.append(len(valores))
    mayor = max(longitudes, default=0)
    for t in range(mayor+1):
        k = sum(l >= t+h for l in longitudes)
        exigir(k*t <= D+k*borde, (M, k, t))
    cotas = list(arboles(max(anchos)))
    resumen = [pequenos(M, minimos, l, cotas[l][2]) for l in anchos]
    print("M", M, "marcas", len(marcas), "valores previos", len(usados),
          "fecha máxima", mayor, "por ancho (mínimos, pendientes, cruces)", resumen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or min(args.anchos) < 0:
        parser.error("Techos positivos y anchos no negativos")
    padre = array("I", [0, 1])
    for M in sorted(set(args.techos)):
        for x in range(len(padre), M+1):
            padre.append(x)
            anadir(padre, x)
        controlar(M, padre, args.anchos)


if __name__ == "__main__":
    main()
