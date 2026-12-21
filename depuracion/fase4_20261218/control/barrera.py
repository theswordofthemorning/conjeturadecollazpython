"""Cota de imágenes a reloj común. Dos recuentos de los primeros cruces."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from math import comb
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from regresos import quedan, directo


def quitar(h, b, pascal):
    # Quitar a cada binomial los descendientes de palabras ya detenidas.
    # Cuando la barrera baja puede haber hasta dos pesos recién excluidos.
    pagos = Counter()
    cruces = []
    minimo = 0
    for j in range(1, h+1):
        distancia = min(j, h-j)+1
        a = b
        while distancia >= 2:
            distancia //= 2
            a += 2
        m = 0
        while 3**m * 2**a <= 2**j:
            m += 1
        for w in range(minimo, m):
            n = pascal[j][w]
            for i, v, r in cruces:
                if 0 <= w-v <= j-i:
                    n -= r*pascal[j-i][w-v]
            assert n >= 0
            if n:
                if not cruces or cruces[-1][0] != j:
                    pagos[h-a] += 1
                cruces.append((j, w, n))
        minimo = m
    total = 2**h - sum(r*2**(h-i) for i, _, r in cruces)
    return total, pagos


def segunda(H, pascal, tabla):
    # La segunda cuenta usa recursión descendente para el reloj.
    # Se consideran siempre los anchos de cero a H, aunque alguno
    # no aparezca como subproblema de la fila final.
    def reloj(h):
        valor = 0
        while h > 0:
            valor += h
            h -= (H+16-h)//4
        return valor

    techos = []
    for h in range(H+1):
        b = (H+16-h)//4
        p, cargas = quitar(h, b, pascal)
        techo = p+sum(techos[i]*c for i, c in cargas.items())
        techos.append(min(techo, 2**h))
        assert (p, cargas, techos[-1], reloj(h)) == tabla[h], (H, h)


def calcular(H, pascal, fisico):
    tabla = [(1, Counter(), 1, 0)]
    for h in range(1, H+1):
        b = 4+(H-h)//4
        g, cortes = quedan(h, b)
        pago = g+sum(tabla[i][2]*n for i, n in cortes.items())
        c = min(pago, 1 << h)
        plazo = h+tabla[max(0, h-b)][3]
        assert plazo > tabla[-1][3]
        assert all(tabla[i][3]+h <= plazo for i in cortes)
        tabla.append((g, cortes, c, plazo))
    segunda(H, pascal, tabla)
    g, cortes, c, plazo = tabla[H]
    imagen = ""
    if H <= fisico:
        q, imagen = directo(H, 4, plazo)
        assert q == g and imagen <= c
    return g, c, plazo, imagen


def medir(anchos, fisico, detalle):
    pascal = [[comb(j, w) for w in range(j+1)] for j in range(max(anchos)+1)]
    with detalle.open("w", encoding="utf-8") as f:
        print("h,plazo,pendientes,techo,imagen", file=f)
        for h in sorted(set(anchos) | set(range(1, fisico+1))):
            g, c, p, i = calcular(h, pascal, fisico)
            print(h, p, g, c, i, sep=",", file=f)
            if h in anchos:
                print("h", h, "plazo", p, "bits para el techo", (c-1).bit_length(),
                      "por billón, redondeo superior", (10**12*c + (1 << h)-1) >> h)
    print("Dos recuentos por fila. Imágenes de todos los naturales desde cero para h de 1 a", fisico)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--anchos", type=int, nargs="+", required=True)
    p.add_argument("--fisico", type=int, required=True)
    p.add_argument("--detalle", type=Path, required=True)
    o = p.parse_args()
    assert min(o.anchos) >= 1 and 0 <= o.fisico <= max(o.anchos)
    medir(o.anchos, o.fisico, o.detalle)
