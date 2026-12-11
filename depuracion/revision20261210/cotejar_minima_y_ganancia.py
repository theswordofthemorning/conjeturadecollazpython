"""Orden físico y orden de ganancia en las primeras llegadas del atajo positivo."""
import argparse
from array import array
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


def paso(z):
    return (3 * z + 1) // 2 if z % 2 else z // 2


@lru_cache(maxsize=None)
def gana(diferencia_impares, diferencia_relojes):
    """Decide 3^d > 2^e en enteros para exponentes con signo."""
    if diferencia_impares == 0:
        return diferencia_relojes < 0
    piso = (3 ** abs(diferencia_impares)).bit_length() - 1
    if diferencia_impares > 0:
        return piso >= diferencia_relojes
    return piso < -diferencia_relojes


def comparar(limite, completas):
    fuentes = array('Q', [0]) * (limite + 1)
    relojes = array('I', [0]) * (limite + 1)
    pesos = array('I', [0]) * (limite + 1)
    diferencias = {}
    visitas = 0
    for origen in range(1, limite + 1):
        z, reloj, impares = origen, 0, 0
        vistos = set()
        while (completas or z >= origen) and z not in vistos:
            vistos.add(z)
            if z <= limite:
                visitas += 1
                if fuentes[z] == 0:
                    fuentes[z], relojes[z], pesos[z] = origen, reloj, impares
                elif gana(impares - pesos[z], reloj - relojes[z]):
                    diferencias.setdefault(z, (fuentes[z], relojes[z], pesos[z],
                                                origen, reloj, impares))
            impares += z % 2
            z = paso(z)
            reloj += 1
    assert all(fuentes[1:])
    return fuentes, relojes, pesos, diferencias, visitas


def comparar_listas(limite, cantidad, completas):
    factor = 2 ** (cantidad - 1)
    datos = defaultdict(list)
    for origen in range(1, factor * limite + 1):
        z, reloj, impares = origen, 0, 0
        vistos = set()
        while (completas or factor * z >= origen) and z not in vistos:
            vistos.add(z)
            if z <= limite and origen <= factor * z:
                datos[z].append((origen, Fraction(3 ** impares, 2 ** reloj)))
            impares += z % 2
            reloj += 1
            z = paso(z)
    listas = {}
    for y in range(1, limite + 1):
        visitas = datos[y]
        por_ganancia = sorted(visitas, key=lambda par: (-par[1], par[0]))
        assert len(visitas) >= cantidad
        listas[y] = (visitas[:cantidad], por_ganancia[:cantidad])
    return listas


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--completas', type=int, required=True)
    ap.add_argument('--listas', type=int, required=True)
    ap.add_argument('--cantidad', type=int, required=True)
    args = ap.parse_args()
    if not 1 <= args.listas <= args.completas <= args.hasta or args.cantidad < 1:
        ap.error('Se requiere 1≤listas≤completas≤hasta y cantidad≥1.')
    reducido = comparar(args.completas, False)
    entero = comparar(args.completas, True)
    assert reducido[:3] == entero[:3] and reducido[3].keys() == entero[3].keys()
    print(f'Hasta {args.completas}: órbitas completas y corte en el descenso dan '
          f'las mismas mínimas, relojes, pesos y raíces discrepantes.')
    listas = comparar_listas(args.listas, args.cantidad, False)
    assert listas == comparar_listas(args.listas, args.cantidad, True)
    for y, (fisica, ganancias) in listas.items():
        origen, peso = fisica[0]
        assert origen == entero[0][y] and peso == Fraction(3 ** entero[2][y], 2 ** entero[1][y])
        assert (fisica[0] != ganancias[0]) == (y in entero[3])
    for rango in range(1, args.cantidad + 1):
        fallos = [y for y, (a, b) in listas.items() if a[:rango] != b[:rango]]
        print(f'Hasta {args.listas}, primeros {rango}: {len(fallos)} discrepancias. '
              f'Primeros blancos: {fallos[:10]}.')
    for y in (8, 10):
        if y in listas:
            for rotulo, lista in zip(('valor', 'ganancia'), listas[y]):
                print(f'y={y}, por {rotulo}: ' + ', '.join(f'{n} ({g})' for n, g in lista))
    fuentes, relojes, pesos, diferencias, visitas = comparar(args.hasta, False)
    print(f'Hasta {args.hasta}: {visitas} llegadas en el intervalo, '
          f'{len(diferencias)} raíces con alguna ganancia superior a la de la mínima.')
    for y, datos in sorted(diferencias.items())[:10]:
        print(f'y={y}, mínima y rival (origen, reloj, peso): {datos}.')
