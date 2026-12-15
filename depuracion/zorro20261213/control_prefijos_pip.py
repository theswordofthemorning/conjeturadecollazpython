"""Calendarios PIP con peso 11 al corte 16. Descontar las reglas anteriores."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path

import numpy as np

from control_desplazados import binario, reunir
from control_rama_impar import inversas
from control_reloj_minimo import alzar
from control_salida_ocho import escribir
from verificar_bloques import avanza

BASE = Fraction(85514500495703, 233646220902400)
TIPOS = ('PIPP', 'PIPIP', 'PP corto', 'PP largo', 'PI')
L = 21
N = 1 << L


def particion():
    # Con 21 cifras se deciden los casos de hasta 15 impares tras PIPI.
    # En los otros dos restos, la letra tras el primer par conserva ambas mitades.
    x = np.arange(N, 2*N, dtype=np.int64)
    a = (x%8 == 2)
    for _ in range(3):
        x = (x >> 1)+(x & 1)*(x+1)
    p = a & (x%2 == 0)
    x = (x >> 1)+(x & 1)*(x+1)
    q = a & ~p & (x%2 == 0)
    libre = a & ~p & ~q
    corto = np.zeros_like(libre)
    largo = np.zeros_like(libre)
    otro = np.zeros_like(libre)
    for k in range(1, L-5):
        x = (x >> 1)+(x & 1)*(x+1)
        fin = libre & (x%2 == 0)
        if k <= 2:
            corto |= fin & (x%4 == 0)
        else:
            largo |= fin & (x%4 == 0)
        otro |= fin & (x%4 == 2)
        libre &= ~fin
    assert libre.sum() == 2
    grupos = [int.from_bytes(np.packbits(m), 'little')
              for m in (p, q, corto, largo, otro, libre)]
    assert sum(g.bit_count() for g in grupos) == N//8
    return grupos


def contar(grupos, ocupado):
    # Media unidad de cada clase final para cada mitad. Escala común 2^22.
    cuentas = [2*(g & ocupado).bit_count() for g in grupos]
    espera = cuentas.pop()//2
    cuentas[-2] += espera
    cuentas[-1] += espera
    return cuentas


def clasificar(r, x):
    n, y, w = alzar(r, x, 11, 4, 5)
    assert avanza(n, 20) == (y, 13) and w == 13 and y%3 == 2
    assert y//3 < n and 3**14 <= 9 << 20
    c = [(m, j) for m, j, _ in inversas(y, 15, 20) if m < n]
    if c:
        return ['F', n, *min(c), None]
    a, b = n%4718592, (n+4718592)%9437184
    assert avanza(b, 20)[0] < b and y < 2*n
    assert list(inversas(avanza(a, 19)[0], 14, 19)) == [(a, 19, 9 << 19)]
    k = (-(y+1)*pow(3**15, -1, 1 << 18))%(1 << 18)
    z = n+(9 << 20)*k
    Y, W = avanza(z, 38)
    assert W == 31 and list(inversas(Y, 33, 38)) == [(z, 38, 9 << 38)]
    d = [(m, j) for m, j, _ in inversas(3*y+2, 16, 20) if m < n]
    if d:
        return ['C', n, *min(d), k]
    assert not list(inversas(3*Y+2, 34, 38))
    return ['I', n, None, None, k]


def calcular(ruta):
    anterior = cache(binario)
    marcas = reunir(L, 128)
    grupos = particion()
    unidades = contar(grupos, -1)
    assert unidades == [N//8, N//16, 3*N//128, N//128, N//32]
    cuenta = Counter()
    total = Counter()
    comun = Counter()
    with (ruta/'prefijos_pip_20261215.jsonl').open('w') as salida:
        for r, x, w, lista in map(json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines()):
            if w != 11:
                continue
            datos = clasificar(r, x)
            tipo = datos[0]
            cuenta[tipo] += 1
            if anterior(r%65536) & 4:
                assert tipo == 'F'
                previas = unidades
            else:
                assert lista and tipo != 'F'
                union = 0
                for d, *_ in lista:
                    union |= marcas[d]
                previas = contar(grupos, union)
            escribir(salida, [r, *datos, previas])
            for i, (c, p) in enumerate(zip(unidades, previas, strict=True)):
                assert 0 <= p <= c
                total[tipo, i] += c
                comun[tipo, i] += p
    assert cuenta == {'C': 26, 'F': 1055, 'I': 1544}
    print('Padres por tipo', cuenta)
    print('Unidades por prefijo a escala 2^22', unidades)
    ganancia = 0
    with (ruta/'cruce_pip_20261215.jsonl').open('w') as salida:
        for t, tipo in enumerate(('F', 'C', 'I')):
            for i, nombre in enumerate(TIPOS):
                m, c = total[tipo, i], comun[tipo, i]
                f = m if tipo != 'I' or nombre != 'PI' else 0
                g = min(c, f)
                ganancia += f-g
                print(tipo, nombre, 'total, anteriores, nuevas', m, c, f-g)
                escribir(salida, dict(serie='prefijos_pip', fecha='2026-12-15', indice=5*t+i,
                                      plazo=21, total=m, formula=f, copa=c, ambas=g))
    nueva = Fraction(ganancia, 6800 << 22)
    print('Ganancia', nueva, 'unión', BASE+nueva, 'porcentaje', float(100*(BASE+nueva)))
    print('Entre los positivos', 1-(1-BASE-nueva)*Fraction(6800, 589824))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    calcular(parser.parse_args().ruta)
