"""Coteja el tamaño de un origen de 3 mod 24 que visita la órbita de una unidad."""
import argparse
from fractions import Fraction

from cotejar_una_progresion_suficiente import clases, origen, paso


def tabla_inversa(grado, divisiones):
    modulo = 27
    tabla = {a: (Fraction(4 << e, 9), (e,))
             for a, e in clases(2, 1, 0).items()}
    for _ in range(grado):
        nueva = {}
        for y in range(1, 3 * modulo):
            if y % 3 == 0:
                continue
            pendiente, palabra = tabla[y % modulo]
            for d in range(1, divisiones + 1):
                z, resto = divmod((y << d) - 1, 3)
                if resto or z % 3 == 0:
                    continue
                g, camino = tabla[z % modulo]
                candidata = (1 << d) * g / 3
                if candidata < pendiente:
                    pendiente, palabra = candidata, (d,) + camino
            nueva[y] = pendiente, palabra
        modulo *= 3
        tabla = nueva
    return modulo, tabla


def comprobar_palabra(y, pendiente, palabra):
    z = y
    for d in palabra[:-1]:
        z, resto = divmod((z << d) - 1, 3)
        assert not resto and z > 0 and z % 3
    m = origen(2, palabra[-1], z)
    assert m % 24 == 3 and 0 < m < pendiente * y
    h = 2 + sum(palabra)
    impares = 1 + len(palabra)
    assert pendiente == Fraction(1 << h, 3 ** impares)
    x = m
    for _ in range(h):
        x = paso(x)
    assert x == y


def cotas_por_resto(modulo, directas, horizonte):
    inverso = pow(2, -1, modulo)
    cotas = directas.copy()
    for _ in range(horizonte):
        nuevas = {}
        for a, directa in directas.items():
            par = cotas[a * inverso % modulo] / 2
            impar = 3 * cotas[(3 * a + 1) * inverso % modulo] / 2
            nuevas[a] = min(directa, max(par, impar))
        cotas = nuevas
    return cotas


def cotejar_obstruccion(horizonte, reloj):
    binario = 1 << (horizonte + 3)
    ternario = 3 ** (reloj + 1)
    k = (3 * pow(2 * binario, -1, ternario)) % ternario
    x = binario * (k + ternario) - 1
    assert (2 * x - 1) % ternario == 0
    y = x
    candidatos = 0
    menor = None
    for _ in range(horizonte + 1):
        nivel = {y}
        for h in range(reloj + 1):
            for z in nivel:
                if z % 24 == 3:
                    assert z > 2 * x
                    candidatos += 1
                    if menor is None or z < menor:
                        menor = z
            if h != reloj:
                impares = {(2*z-1)//3 for z in nivel if z % 3 == 2}
                nivel = {2*z for z in nivel} | impares
        y = paso(y)
    if reloj >= 6:
        assert menor is not None and 9 * menor == 64 * x - 5
    print(f'H={horizonte}, D={reloj}, x={x}, '
          f'{candidatos} llegadas desde 3 mod 24, menor={menor}.')


def cotejar(grado, divisiones, horizonte, corte):
    modulo, tabla = tabla_inversa(grado, divisiones)
    directas = {}
    for a, (p, palabra) in tabla.items():
        comprobar_palabra(a, p, palabra)
        comprobar_palabra(a + modulo, p, palabra)
        directas[a] = p
    cotas = cotas_por_resto(modulo, directas, horizonte)
    por_recorrido = dict.fromkeys(directas, 0)
    peor_borde = Fraction(0)
    for x in range(1, max(corte, modulo << horizonte) + 1):
        if x % 3 == 0:
            continue
        y, impares = x, 0
        lineales, fisicas = [], []
        for j in range(horizonte + 1):
            p = directas[y % modulo]
            lineales.append(p * Fraction(3 ** impares, 1 << j))
            if x < corte:
                fisicas.append(p * y / x)
            impares += y % 2
            y = paso(y)
        if x <= modulo << horizonte:
            a = x % modulo
            por_recorrido[a] = max(por_recorrido[a], min(lineales))
        if fisicas:
            peor_borde = max(peor_borde, min(fisicas))
    assert cotas == por_recorrido
    cota = max(cotas.values())
    techo = max(peor_borde, cota * (1 + Fraction((1 << horizonte) - 1, 3 * corte)))
    factor = -(-techo.numerator // techo.denominator)
    print(f'Módulo={modulo}, unidades={len(tabla)}, clases conjuntas={len(tabla) << horizonte}.')
    print(f'Peor pendiente directa={max(directas.values())}, tras {horizonte} pasos={cota}.')
    print(f'Cota física relativa para x<{corte}: {peor_borde}.')
    print(f'Cota global previa al redondeo={techo}, origen estrictamente menor que {factor}x.')
    bases = list(range(3, factor, 24))
    for m in bases:
        x = m
        visitados = set()
        while x != 1:
            assert x not in visitados
            visitados.add(x)
            x = paso(x)
    print(f'Base de la inducción dentro de 3 mod 24: {bases}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--grado', type=int, required=True)
    ap.add_argument('--divisiones', type=int, required=True)
    ap.add_argument('--horizonte', type=int, required=True)
    ap.add_argument('--corte', type=int, required=True)
    ap.add_argument('--relojes', nargs='*', default=[], help='pares H,D para el borde inferior')
    args = ap.parse_args()
    if min(args.grado, args.horizonte) < 0 or min(args.divisiones, args.corte) < 1:
        ap.error('Grado y horizonte no negativos, divisiones y corte positivos.')
    cotejar(args.grado, args.divisiones, args.horizonte, args.corte)
    for par in args.relojes:
        horizonte, reloj = map(int, par.split(','))
        if min(horizonte, reloj) < 0:
            ap.error('Se necesitan relojes no negativos.')
        cotejar_obstruccion(horizonte, reloj)
