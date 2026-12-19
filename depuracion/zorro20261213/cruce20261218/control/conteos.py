"""Contraste entero por alturas y pesos. No usa el entero empaquetado de Lean."""
import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


def corrida(x, n):
    peso = 0
    for _ in range(n):
        if x % 2:
            x = (3 * x + 1) // 2
            peso += 1
        else:
            x //= 2
    return peso


def recuento_padres(archivo, hasta):
    padres = [int(x.split()[0]) for x in archivo.read_text().splitlines()]
    assert len(padres) == len(set(padres)) == 6800
    assert all(1 < r < 589824 for r in padres)
    fila = Counter(corrida(r, 16) for r in padres)
    assert fila == {11: 2625, 12: 2465, 13: 1250, 14: 385, 15: 70, 16: 5}
    assert 12289**94 < 2**149 * 4096**94
    for i in range(17, hasta - 2):
        nueva = Counter()
        for w, cantidad in fila.items():
            for v in (w, w + 1):
                if 149 * v > 94 * i:
                    nueva[v] += cantidad
        fila = nueva
        if i <= 20:
            real = 0
            for r in padres:
                for t in range(1 << (i - 16)):
                    x = r + 589824 * t
                    real += all(149 * corrida(x, j) > 94 * j for j in range(17, i + 1))
            assert real == sum(fila.values())
        yield i + 3, 1 + sum(fila.values())


def escalones(b, hasta):
    """Cada fila contiene todas las palabras supervivientes, incluida la vacía."""
    fila = Counter({b: 1})
    for j in range(hasta + 1):
        capital = sum((h + 27) * m for h, m in fila.items())
        yield sum(fila.values()), capital
        nueva = Counter()
        for h, m in fila.items():
            nueva[h + 16] += m
            if h > 27:
                nueva[h - 27] += m
        fila = nueva


def fraccion(R, final, tramos, capital):
    n = R - 4
    ancho = 33590 + max(622 - R, 0) + max(38965186 - 17600 * R, 0) // 328
    cola = Fraction(2 * capital, 11 * 2**final)

    def coste(b):
        return sum(Fraction(tramos[b][i][0], 2**i) for i in range(n, final))

    corregido = Fraction(28, 10) * (coste(0) + cola)
    corregido += Fraction(112, 1000) * (coste(80) + Fraction(39, 2) * cola)
    neto = ancho * 48200 * Fraction(494, 1000) * corregido
    return 1 - (neto + Fraction(1208, 1000)) / Fraction(43152, 10)


def porcentaje(f):
    with localcontext() as contexto:
        contexto.prec = 25
        return f'{Decimal(f.numerator * 100) / Decimal(f.denominator):.12f}'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--padres', type=Path, required=True)
    parser.add_argument('--final', type=int, required=True)
    parser.add_argument('--umbrales', type=int, nargs='+', required=True)
    args = parser.parse_args()
    assert all(20 <= R <= 640 and R - 4 <= args.final for R in args.umbrales)
    padres = dict(recuento_padres(args.padres, max(args.umbrales)))
    tramos = {b: list(escalones(b, args.final)) for b in (0, 80)}
    print('R,final,excepciones_por_mil_millones,cota_visita_pct,bits_lista,cota_lista')
    for R in args.umbrales:
        f = fraccion(R, args.final, tramos, tramos[0][-1][1])
        excepciones = int((1 - f) * 10**9) + 1
        assert 1 - Fraction(excepciones, 10**9) < f
        print(R, args.final, excepciones, porcentaje(f), padres[R].bit_length(), padres[R], sep=',')


if __name__ == '__main__':
    main()
