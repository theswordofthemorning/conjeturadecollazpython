"""Balance de masa por primer destino en cajas binarias del atajo positivo."""
import argparse
from fractions import Fraction


def paso(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def peso_entero(n, k):
    return 1 << (2 * (k - n.bit_length()))


def por_destinos(k):
    borde = (1 << k) - 1
    llega, sale, ciclo = 1, 2, 3
    marcas = bytearray(borde + 1)
    marcas[1] = llega
    masas = [0, 0, 1 << (k - 1), 0]
    primer_pendiente = borde + 1
    for n in range(1, borde + 1):
        camino = set()
        x = n
        while x <= borde and not marcas[x] and x not in camino:
            camino.add(x)
            x = paso(x)
        if x > borde:
            fin = sale
        else:
            fin = marcas[x] or ciclo
        for y in camino:
            marcas[y] = fin
        masas[fin] += peso_entero(n, k)
        if fin != llega:
            primer_pendiente = min(primer_pendiente, n)
    return masas[1:], primer_pendiente


def por_transporte(k):
    borde = (1 << k) - 1
    viva = {n: peso_entero(n, k) for n in range(2, borde + 1)}
    llega = peso_entero(1, k)
    sale = 1 << (k - 1)
    for _ in range(borde):
        siguiente = {}
        for n, masa in viva.items():
            x = paso(n)
            if x == 1:
                llega += masa
            elif x > borde:
                sale += masa
            else:
                siguiente[x] = siguiente.get(x, 0) + masa
        viva = siguiente
        if not viva:
            break
    return [llega, sale, sum(viva.values())]


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits', nargs='+', type=int, required=True)
    ap.add_argument('--transporte-hasta', type=int, required=True)
    args = ap.parse_args()
    if min(args.bits) < 1 or args.transporte_hasta < 0:
        ap.error('Cada caja requiere al menos un bit y el corte debe ser no negativo.')
    anterior = (Fraction(0), Fraction(1), Fraction(0))
    for k in sorted(set(args.bits)):
        masas, primero = por_destinos(k)
        if k <= args.transporte_hasta:
            assert por_transporte(k) == masas
        denominador = 1 << (2 * k - 1)
        assert sum(masas) == denominador
        llegada, salida, ciclos = (Fraction(v, denominador) for v in masas)
        assert llegada >= anterior[0] and salida <= anterior[1] and ciclos >= anterior[2]
        anterior = llegada, salida, ciclos
        print(f'B={2**k-1}, masa llegada={llegada}, exterior={salida}, '
              f'ciclos ajenos={ciclos}, primer origen sin certificar en la caja={primero}.')
