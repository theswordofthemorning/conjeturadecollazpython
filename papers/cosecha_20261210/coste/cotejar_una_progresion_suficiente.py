"""Calcula el primer enlace O^K E^e desde una progresión a cada clase de unidades."""
import argparse
from math import gcd


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def clases(k, j, resto):
    modulo = 3 ** (k + j)
    periodo = 2 * modulo // 3
    objetivo = (3 ** k * (resto + 1) * pow(2, -k, modulo) - 1) % modulo
    inverso = pow(2, -1, modulo)
    clase = objetivo
    exponentes = {}
    for e in range(1, periodo + 1):
        clase = clase * inverso % modulo
        assert clase not in exponentes and gcd(clase, modulo) == 1
        exponentes[clase] = e
    assert len(exponentes) == periodo and clase == objetivo
    return exponentes


def origen(k, e, x):
    u, resto = divmod((x << e) + 1, 3 ** k)
    assert resto == 0 and u % 2
    return (u << k) - 1


def comprobar(k, j, resto, muestra):
    modulo = 3 ** (k + j)
    exponentes = clases(k, j, resto)
    tempranas = 0
    for residuo, e in exponentes.items():
        assert (pow(2, k + e, modulo) * residuo + 2 ** k - 3 ** k * (resto + 1)) % modulo == 0
        tempranas += (1 << (k + e)) < 3 ** k
    limite = (3 ** k).bit_length() - 1 - k
    assert tempranas == limite
    for x in range(1, muestra + 1):
        if x % 3 == 0:
            continue
        e = exponentes[x % modulo]
        m = origen(k, e, x)
        assert m % 3 ** j == resto % 3 ** j
        z = m
        for h in range(k + e):
            assert z % 2 == int(h < k)
            z = paso(z)
        assert z == x
    print(f'K={k}, J={j}, m≡{resto%3**j} mod {3**j}, '
          f'{len(exponentes)} clases, peor e={max(exponentes.values())}, '
          f'clases con origen menor para x grande={tempranas}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--casos', nargs='+', required=True, help='ternas K,J,v separadas por comas')
    ap.add_argument('--muestra', type=int, required=True)
    args = ap.parse_args()
    for caso in args.casos:
        k, j, v = map(int, caso.split(','))
        if k < 1 or j < 0 or args.muestra < 1:
            ap.error('Se requiere K≥1, J≥0 y una muestra positiva.')
        comprobar(k, j, v, args.muestra)
    e = clases(2, 1, 0)
    for x in (1, 31):
        h = e[x % 27]
        print(f'x={x}, m={origen(2,h,x)}≡3 mod 24, dos impares y {h} divisiones.')
