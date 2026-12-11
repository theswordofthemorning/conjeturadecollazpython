"""Censa la familia suficiente por sus clases afines y por sus unidades candidatas."""
import argparse
from collections import defaultdict

from cotejar_escalon_sesenta_y_cuatro import tabla
from cotejar_una_progresion_suficiente import paso


def plazo(b):
    bits = b.bit_length() - 1
    return max(37, bits + bits//8)


def conserva_suelo(n, b, h):
    for _ in range(h):
        n = paso(n)
        if n < b:
            return False
    return True


def conserva_por_numerador(n, b, h):
    numerador, divisor = n, 1
    for _ in range(h):
        if numerador & divisor:
            numerador = 3*numerador + divisor
        divisor *= 2
        if numerador < b*divisor:
            return False
    return True


def desde_clases(filas, limite):
    pares = set()
    for fila in filas:
        for i, a in enumerate(range(fila.origen, limite+1, fila.salto)):
            b = fila.inicio + i*fila.periodo
            if b % 4 != 3 or (3*a+1)//2 < b:
                continue
            h = plazo(b)
            if conserva_suelo(b, b, h) and conserva_suelo(a, b, h):
                pares.add((b, a))
    return pares


def desde_unidades(filas, limite):
    por_periodo = defaultdict(dict)
    for fila in filas:
        por_periodo[fila.periodo][fila.inicio] = fila
    pares = set()
    for b in range(3, (3*limite+1)//2 + 1, 4):
        h = plazo(b)
        if b % 3 == 0 or not conserva_por_numerador(b, b, h):
            continue
        halladas = [clases[b % periodo] for periodo, clases in por_periodo.items()
                    if b % periodo in clases]
        assert len(halladas) == 1
        fila, = halladas
        a = fila.origen + (b//fila.periodo)*fila.salto
        if a <= limite and conserva_por_numerador(a, b, h):
            pares.add((b, a))
    return pares


def primer_paso_hasta(n, techo, maximo):
    for j in range(maximo+1):
        if n <= techo:
            return j
        n = paso(n)
    return None


def comprobar(limites, pasos):
    filas = tabla()
    limite = max(limites)
    pares = desde_clases(filas, limite)
    assert pares == desde_unidades(filas, limite)
    for cota in limites:
        muestra = [(b, a) for b, a in pares if a <= cota]
        semillas = {a for _, a in muestra}
        criticas = {a for b, a in muestra if a == 64*b+35}
        print(f'Hasta {cota}: {(cota+21)//24} orígenes de 3 mod 24, '
              f'{len(muestra)} parejas, {len(semillas)} semillas distintas, '
              f'{len(criticas)} semillas con el escalón adicional.')
    print('Primeras diez parejas por origen:', sorted(pares, key=lambda par: (par[1], par[0]))[:10])
    pruebas = {}
    for b, a in pares:
        if a >= 64:
            techo = min(a//64, b-1)
            pruebas[a] = min(pruebas.get(a, techo), techo)
    fechas = [primer_paso_hasta(a, techo, pasos) for a, techo in pruebas.items()]
    pendientes = fechas.count(None)
    ultimo = max((j for j in fechas if j is not None), default=0)
    print(f'De {len(fechas)} semillas desde 64, {len(fechas)-pendientes} alcanzan '
          f'el techo exigido hasta {pasos} pasos. Mayor primer reloj confirmado: {ultimo}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--limites', nargs='+', type=int, required=True)
    ap.add_argument('--pasos', type=int, required=True)
    args = ap.parse_args()
    if min(args.limites) < 1 or args.pasos < 0:
        ap.error('Los límites deben ser positivos y el reloj no negativo.')
    comprobar(args.limites, args.pasos)
