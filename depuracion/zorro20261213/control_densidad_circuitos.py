"""Cotas de entropía con potencias enteras y cortes de las cadenas en octavas."""
import argparse
from collections import defaultdict

from control_cierre_techo import valor
from control_emparejar_fuente import grafo, separar
from control_longitud_prefijos import directo, umbrales
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def entropia():
    # H2(a/d) frente a u/d por exponenciación de ambos miembros.
    d = 100000
    exigir(3**63092 < 2**d < 3**63093, "p")
    exigir(189*63092 > 200*59620, "producto")
    total = d**d
    for a, u, inferior in [(63093, 94990, True), (63092, 95000, False),
                           (59620, 97400, False)]:
        comparacion = a**a*(d-a)**(d-a)*2**u
        exigir(total > comparacion if inferior else total < comparacion, (a, u))
    print("0.63092 < p < 0.63093, 0.94990 < beta < 0.95, H2(189p/200) < 0.974")


def raiz(h):
    a, b = 0, 2**h
    potencia = 2**(189*h)
    while b-a > 1:
        c = (a+b)//2
        if c**200 <= potencia:
            a = c
        else:
            b = c
    return a


def union(Y, W):
    vistos = set()
    for m in range(1, Y+1):
        x = m
        while x < 2**W and x not in vistos:
            vistos.add(x)
            x = paso(x)
    limites = umbrales(W)
    D = sum(directo(W, t, limites[W-1], limites) for t in range(W))
    exigir(len(vistos) <= D+Y*(3*W*W+W*(W+1)), (Y, W, D))
    return vistos


def datos(x, h):
    y = x
    mayor = -1
    tres = 1
    marcas = None
    for i in range(h):
        n = indice_exterior(0, y)
        if n is not None and n > mayor:
            mayor = n
            marcas = 24*n+17, i, tres, y
        if y % 2:
            tres *= 3
        y = paso(y)
    return y, marcas


def revisar(h, techos):
    N = 2**h
    Y = raiz(h)
    terminales = [x for x in range(N, 2*N) if x % 12 in (3, 7) and valor(x) % 4 == 3]
    tramos = {x: datos(x, h) for x in terminales}
    for M in techos:
        pares, entradas, _, _ = grafo((M-17)//24, -1)
        _, circuitos = separar(pares, entradas)
        tramo = {x for x in terminales if x <= M}
        quedan = tramo.difference(x for ciclo in circuitos for x in ciclo)
        lentos = altos = 0
        bandas = defaultdict(list)
        pesos = defaultdict(set)
        fibras = defaultdict(list)
        for x in sorted(quedan):
            y, marca = tramos[x]
            if y > Y:
                lentos += 1
                continue
            exigir(marca and marca[0] > x, (x, h, y))
            c, i, tres, e = marca
            if c > M:
                altos += 1
                continue
            j = ((c-1)//N).bit_length()-1
            K = 2**j
            exigir(K*N < c <= 2*K*N and K*2**i <= 2*tres <= 26*K*2**i, (x, c))
            bandas[j].append((c-17)//24)
            pesos[j, i].add(tres)
            exigir(len(pesos[j, i]) <= 3, (x, c, i))
            for t in (1, 2, 4, 8, 32, 128):
                if 2**i*e < tres*(x+t):
                    lista = fibras[i, tres, e, t]
                    lista.append(x)
                    exigir(x < lista[0]+t and len(lista) <= t, (x, c, t))
        for j, marcas in bandas.items():
            vistos = union(Y, h+j+4)
            for n in marcas:
                exigir(36*n+26 in vistos or 108*n+80 in vistos, (M, h, j, n))
        resto = sum(map(len, bandas.values()))
        exigir(lentos+altos+resto == len(quedan), (h, M))
        print(h, M, Y, len(tramo), len(quedan), lentos, altos, resto,
              sum(len(set(marcas)) for marcas in bandas.values()))
        if M == 25697 and h == 14:
            exigir(17131 in quedan and 1070 in bandas[0] and pares[17131] == 2287,
                   (M, h, resto))
            print("17131 en cadena, T^14 e información del máximo", tramos[17131])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--factores", type=int, nargs="+", required=True)
    parser.add_argument("--cortes", type=int, nargs="*", default=[])
    args = parser.parse_args()
    if min(args.anchos) < 1 or min(args.factores) < 1 or any(M < 2 for M in args.cortes):
        parser.error("Se necesitan anchos y factores positivos")
    entropia()
    print("h M Y terminales pendientes final>Y exterior resto marcas_distintas")
    for h in args.anchos:
        revisar(h, [2**(h+1)*k for k in args.factores])
    for M in args.cortes:
        revisar(M.bit_length()-1, [M])


if __name__ == "__main__":
    main()
