"""Generate or independently check the affine certificates, using exact integers."""
import argparse
import csv
from collections import defaultdict
from fractions import Fraction

CAMPOS = ['x', 'period', 'source', 'source_increment', 'source_steps', 'target_steps']


def generar(ruta):
    from cotejar_cobertura_ternaria_adaptativa import certificar
    with open(ruta, 'w', newline='', encoding='utf-8') as archivo:
        salida = csv.writer(archivo)
        salida.writerow(CAMPOS)

        def guardar(x, periodo, origen, j, palabra, h, pendiente):
            salto = pendiente * periodo
            assert salto.denominator == 1
            salida.writerow([x, periodo, origen, int(salto), h, j])

        certificar(65, 5, 18, 16, revisar_clase=guardar)


def avanzar(valor, salto, pasos):
    for _ in range(pasos):
        assert salto % 2 == 0
        if valor % 2:
            valor = 3 * valor + 1
            salto *= 3
        valor //= 2
        salto //= 2
    return valor, salto


def verificar(ruta):
    por_periodo = defaultdict(set)
    with open(ruta, newline='', encoding='utf-8') as archivo:
        filas = csv.DictReader(archivo)
        assert filas.fieldnames == CAMPOS
        for fila in filas:
            x, periodo, origen, salto, h, j = (int(fila[c]) for c in CAMPOS)
            assert 0 < x <= periodo and x % 3 and periodo % 96 == 0
            potencia = periodo // 32
            while potencia % 3 == 0:
                potencia //= 3
            assert potencia == 1
            assert 0 < origen <= 64*x+35 and origen < 65*x
            assert 0 < salto <= 64*periodo and salto % 24 == 0 and origen % 24 == 3
            assert 0 <= j <= 5 and 0 <= h <= 37
            assert avanzar(origen, salto, h) == avanzar(x, periodo, j)
            assert x not in por_periodo[periodo]
            por_periodo[periodo].add(x)
    periodos = sorted(por_periodo)
    for i, periodo in enumerate(periodos):
        for menor in periodos[:i]:
            assert periodo % menor == 0
            assert all(x % menor not in por_periodo[menor] for x in por_periodo[periodo])
    masa = sum(Fraction(len(xs), p) for p, xs in por_periodo.items())
    assert masa == Fraction(2, 3)
    print('Verified affine progressions:', sum(map(len, por_periodo.values())), 'density:', masa)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tabla')
    parser.add_argument('--generar', action='store_true')
    args = parser.parse_args()
    if args.generar:
        generar(args.tabla)
    verificar(args.tabla)
