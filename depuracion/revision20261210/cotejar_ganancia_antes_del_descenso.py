"""Busca inversiones de ganancia en parejas que llegan antes de caer bajo su origen."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=None)
def potencia_tres(impares):
    return 3 ** impares


def cota_de_origen(grado):
    separacion = Fraction(1)
    for d in range(1, grado + 1):
        tres = 3 ** d
        dos = 1 << (tres.bit_length() - 1)
        separacion = min(separacion, Fraction(tres - dos, dos), Fraction(2 * dos - tres, tres))
    superior = grado * (1 + 1 / separacion) / 3
    return superior.numerator // superior.denominator


def primera_excursion(origen):
    z, impares, reloj = origen, 0, 0
    vistos = set()
    while z >= origen and z not in vistos:
        vistos.add(z)
        yield z, impares, reloj
        if z % 2:
            z = (3 * z + 1) // 2
            impares += 1
        else:
            z //= 2
        reloj += 1


def buscar(limite):
    inversiones = set()
    parejas = radio = peso_mayor = 0
    for menor in range(1, limite + 1, 2):
        posibles = {}
        ultimo = menor
        for y, impares, reloj in primera_excursion(menor):
            peso_mayor = max(peso_mayor, impares)
            tres = potencia_tres(impares)
            numerador = y << reloj
            if numerador > (menor + 1) * tres:
                ultimo = (numerador - 1) // tres
                posibles[y] = impares, reloj
        if posibles:
            radio = max(radio, ultimo - menor)
            for mayor in range(menor + 1, ultimo + 1):
                parejas += 1
                for y, impares, reloj in primera_excursion(mayor):
                    if y in posibles:
                        previos, tiempo = posibles[y]
                        if potencia_tres(impares) << tiempo > potencia_tres(previos) << reloj:
                            inversiones.add((menor, mayor, y))
    return inversiones, parejas, radio, peso_mayor


def contraste(limite):
    """Agrupa por destino; calcula el aditivo normalizado por otra recurrencia."""
    llegadas = defaultdict(list)
    ultimo = limite
    origen = 1
    while origen <= ultimo:
        z, vistos = origen, set()
        aditivo, dos, tres = 0, 1, 1
        while z >= origen and z not in vistos:
            vistos.add(z)
            if origen <= limite:
                ultimo = max(ultimo, origen + (aditivo - 1) // tres)
            llegadas[z].append((origen, Fraction(aditivo, tres)))
            if z % 2:
                aditivo = 3 * aditivo + dos
                tres *= 3
                z = (3 * z + 1) // 2
            else:
                z //= 2
            dos *= 2
        origen += 1
    discordantes = set()
    for y, visitas in llegadas.items():
        for j, (mayor, desplazamiento) in enumerate(visitas):
            for menor, anterior in visitas[:j]:
                if menor <= limite and menor + anterior > mayor + desplazamiento:
                    discordantes.add((menor, mayor, y))
    return discordantes


def ventanas(limite):
    """Consulta los destinos de cada nuevo origen y caduca las comparaciones vencidas."""
    activos = defaultdict(dict)
    caducan = defaultdict(list)
    inversiones = set()
    origen, ultimo = 1, limite
    comparaciones = 0
    while origen <= ultimo:
        for y, menor in caducan.pop(origen, []):
            del activos[y][menor]
            if not activos[y]:
                del activos[y]
        z, aditivo, dos, tres = origen, 0, 1, 1
        vistos = set()
        while z >= origen and z not in vistos:
            vistos.add(z)
            if z in activos:
                for menor, (resto, denominador) in activos[z].items():
                    comparaciones += 1
                    if (resto - (origen - menor) * denominador) * tres > aditivo * denominador:
                        inversiones.add((menor, origen, z))
            if origen <= limite and aditivo > tres:
                fin = origen + (aditivo + tres - 1) // tres
                activos[z][origen] = (aditivo, tres)
                caducan[fin].append((z, origen))
                ultimo = max(ultimo, fin - 1)
            if z % 2:
                aditivo = 3 * aditivo + dos
                tres *= 3
                z = (3 * z + 1) // 2
            else:
                z //= 2
            dos *= 2
        origen += 1
    return inversiones, comparaciones


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--impares', type=int, required=True)
    ap.add_argument('--contraste', type=int, required=True)
    ap.add_argument('--metodo', choices=['parejas', 'ventanas'], default='parejas')
    args = ap.parse_args()
    if args.impares < 1 or args.contraste < 1:
        ap.error('Los parámetros deben ser positivos.')
    limite = cota_de_origen(args.impares)
    pequeno = min(limite, args.contraste)
    assert contraste(pequeno) == buscar(pequeno)[0]
    print(f'Contraste por destino y recurrencia del aditivo hasta el origen {pequeno}.')
    print(f'Grado máximo {args.impares}, cota de origen menor {limite}.')
    if args.metodo == 'parejas':
        discordantes, parejas, radio, peso = buscar(limite)
        print(f'{parejas} parejas candidatas, radio máximo {radio}, '
              f'máximo peso observado en la excursión del menor {peso}.')
    else:
        assert ventanas(pequeno)[0] == contraste(pequeno)
        discordantes, comparaciones = ventanas(limite)
        print(f'{comparaciones} encuentros con ventana aún abierta. Comparador por aditivos.')
    print(f'{len(discordantes)} inversiones estrictas, sin límite de blanco ni de reloj.')
    for menor, mayor, y in sorted(discordantes)[:10]:
        print(f'Menor {menor}, mayor {mayor}, blanco {y}.')
