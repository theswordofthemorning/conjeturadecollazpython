"""Comprueba las bases por dos caminos y calcula la extensión del primer descenso."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from time import perf_counter_ns

from control_diez_padres import leer, MODULO, PILOTO


def base(r):
    x = r
    impares = 0
    descenso = None
    for h in range(1, 279):
        if x % 2:
            x = (3*x+1)//2
            impares += 1
        else:
            x //= 2
        if descenso is None and x < r:
            descenso = (h, x, impares)
        if x == 1:
            return h, h+impares, *descenso
    raise ValueError(r)


def clasico(r, h, k, d, y, w):
    x = r
    pares = 0
    impares = 0
    for j in range(1, k+1):
        assert x > 1
        if x % 2:
            x = 3*x+1
            impares += 1
        else:
            x //= 2
            pares += 1
            if pares < d:
                assert x >= r
            if pares == d:
                assert (x, impares) == (y, w)
    assert x == 1 and h == pares
    assert 16 <= d <= 167 and 0 < y < r and 3**w < 2**d
    # Avanzar dos términos consecutivos de la rama y revisar todos los bits.
    a, b = r, r+9*2**d
    for _ in range(d):
        assert a % 2 == b % 2
        if a % 2:
            a, b = 3*a+1, 3*b+1
        a, b = a//2, b//2
    assert (a, b) == (y, y+9*3**w)
    # El vecino con la mitad del incremento cambia la última entrada.
    a, b = r, r+9*2**(d-1)
    for _ in range(d-1):
        assert a % 2 == b % 2
        if a % 2:
            a, b = 3*a+1, 3*b+1
        a, b = a//2, b//2
    assert a % 2 != b % 2


def medir(ruta, reloj):
    restos = sorted(r for _, r, _, _ in leer(ruta))
    inicio = perf_counter_ns()
    datos = {r: base(r) for r in restos}
    medio = perf_counter_ns()
    for r, fila in datos.items():
        clasico(r, *fila)
    fin = perf_counter_ns()
    texto = ''.join(' '.join(map(str, (r, *fila)))+'\n' for r, fila in datos.items())
    print('Total, menor base, mayor base, módulo', len(datos), min(restos), max(restos), MODULO)
    print('Huella r h k d y w por r ascendente', sha256(texto.encode()).hexdigest())
    for i, nombre in enumerate(('llegada por T', 'llegada clásica', 'primer descenso T')):
        print('Máximo', nombre, max((fila[i], r) for r, fila in datos.items()))
    print('r h k d y w fracción de t')
    for r in (*PILOTO, 401151, 230631):
        print(r, *datos[r], Fraction(1, 2**(datos[r][2]-16)))
    cuenta = Counter(fila[2] for fila in datos.values())
    proporcion = sum(c*Fraction(1, 2**(d-16)) for d, c in cuenta.items()) / len(datos)
    print('Promedio de la extensión directa', proporcion, f'{float(100*proporcion):.9f} %')
    print('Primer descenso y número de bases', sorted(cuenta.items()))
    if reloj:
        print('ms atajo y ms control con bordes', (medio-inicio)/1e6, (fin-medio)/1e6)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ruta', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--reloj', action='store_true')
    args = parser.parse_args()
    medir(args.ruta, args.reloj)
