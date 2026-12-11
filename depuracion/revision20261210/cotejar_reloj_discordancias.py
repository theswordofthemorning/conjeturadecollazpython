"""Contrasta la ley física de la estancia impar y la cota de ocupación por residuos."""
import argparse
from collections import Counter
from math import comb

from cotejar_cola_cigarras import espera, hijos, valoracion


def espera_impar(i, d, k):
    # W>k equivale a que la diferencia de sitios sea divisible por 2^k.
    modulo = 2**k
    return sum(((3**i-1)*x+d) % modulo == 0 for x in range(modulo))


def comprobar(niveles, bits):
    estados = 0
    for i in range(2, niveles+1, 2):
        for d in range(-15, 16, 2):
            ramas = hijos(i, d)
            assert len({z % 2 for _, z in ramas}) == 2
            for k in range(1, bits+1):
                # Dos clases por signo y 2^k prolongaciones de cada nueva coordenada.
                numero = sum(espera_impar(j,z,k) for j,z in ramas)
                assert numero == 2
            estados += 1
    return estados


def comprobar_pares(niveles):
    numero = 0
    for i in range(1, niveles, 2):
        mayor = max(valoracion(v) if v else 0 for v in (i-1, i+1))
        for d in range(-63, 64, 2):
            estados = hijos(i,d)
            if i > 1:
                assert (estados[0][1]-3*estados[1][1]) % 4 == 2
            doble_media = sum(espera(j,z) for j,z in estados if j != 0)
            assert doble_media <= 6+mayor
            numero += 1
    return numero


def ocupacion(pasos, bits):
    for j in range(pasos+1):
        central = comb(j, j//2)
        for k in range(1, bits+1):
            modulo = 2**k
            por_resto = Counter()
            for v in range(j+1):
                por_resto[(2*v-j) % modulo] += comb(j,v)
            assert modulo*max(por_resto.values()) <= 2**(j+1) + 2*central*modulo
    return (pasos+1)*bits


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nivel", type=int, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--pasos", type=int, required=True)
    args = p.parse_args()
    if args.nivel < 2 or min(args.bits,args.pasos) < 1:
        p.error("Se requieren nivel≥2, bits y pasos positivos.")
    n = comprobar(args.nivel,args.bits)
    print(f"Espera tras salir del nivel par: P(W>k)=2^(-k) en {n} estados para k=1…{args.bits}.")
    print("Cota 2A(i) de las dos estancias pares:", comprobar_pares(args.nivel), "estados.")
    m = ocupacion(args.pasos,args.bits)
    print(f"Cota del resto binario cotejada en {m} pares de plazo y módulo.")
