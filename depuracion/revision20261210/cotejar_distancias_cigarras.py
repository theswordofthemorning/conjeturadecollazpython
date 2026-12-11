"""Determina los mayores aditivos que realmente funden en un plazo por dos vías."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations

from construir_visita_cuarto import etiqueta


def palabras(h):
    por_peso = defaultdict(list)
    for resto in range(2**h):
        y, s = etiqueta(resto, h)
        aditivo = 2**h * y - 3**s * resto
        por_peso[s].append((aditivo, resto))
    return por_peso


def por_residuos(h, g, tabla):
    extremo = 0
    for s in range(h-g+1):
        potencia = 3**s
        limites = {}
        for b, resto in tabla[s]:
            clave = b % potencia
            if clave not in limites:
                limites[clave] = [b, b]
            limites[clave][0] = min(b, limites[clave][0])
            limites[clave][1] = max(b, limites[clave][1])
        for a, x in tabla[s+g]:
            for b in limites.get(a % potencia, []):
                d = (a-b)//potencia
                xx = x + (abs(d)+1) * 2**h
                y, peso = etiqueta(xx, h)
                z, cuenta = etiqueta(3**g * xx+d, h)
                assert y == z and peso == cuenta+g
                extremo = max(extremo, abs(d))
    return extremo


def todas_las_distancias(tabla):
    distancias = set()
    for s, palabras_del_peso in tabla.items():
        grupos = defaultdict(list)
        for a, _ in palabras_del_peso:
            grupos[a % 3**s].append(a)
        for grupo in grupos.values():
            for i, a in enumerate(grupo):
                for b in grupo[:i]:
                    distancias.add(abs(a-b)//3**s)
    distancias.discard(0)
    return distancias


def cotejar_bloque():
    aditivos = {9*2**a + 3*2**b + 2**c for a, b, c in combinations(range(16), 3)}
    fisicos = {b for b, _ in palabras(16)[3]}
    assert len(aditivos) == 560 and aditivos == fisicos
    digitos = {a-b for a in aditivos for b in aditivos if -32768 < a-b <= 32768}
    por_clase = Counter(c % 27 for c in digitos)
    tabla = [por_clase[r] for r in range(27)]
    assert min(tabla) == 1675 and 1675**3 > 2**32
    print("Bloque de 16 pasos y tres impares, dígitos distintos por clase módulo 27:", tabla)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizonte", type=int, required=True)
    p.add_argument("--nivel", type=int, required=True)
    args = p.parse_args()
    if min(args.nivel, args.horizonte) < 1:
        p.error("Se requieren parámetros positivos.")
    # 2H_2(3/32)<29/32, comparación entera al multiplicar los logaritmos por 32.
    assert 32**64 < 2**29 * 3**6 * 29**58
    cotejar_bloque()
    for h in range(1, args.horizonte+1):
        tabla = palabras(h)
        for s, filas in tabla.items():
            aditivos = [a for a, _ in filas]
            assert min(aditivos) == 3**s-2**s
            assert max(aditivos) == 2**(h-s)*(3**s-2**s)
        distancias = todas_las_distancias(tabla)
        maximo = max(distancias, default=0)
        assert maximo == 2**(h-1)//3 == por_residuos(h, 0, tabla)
        for g in range(1, min(h, args.nivel)+1):
            assert por_residuos(h, g, tabla) == 2**(h-g)*(3**g-2**g)
        print(f"h={h:2d}  D_máx={maximo:5d}  distancias positivas distintas={len(distancias):5d}")
