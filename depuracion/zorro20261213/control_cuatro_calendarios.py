"""Control físico de los cuatro calendarios y descuento de las tres extensiones."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

from control_rama_impar import inversas
from verificar_bloques import avanza
from verificar_desplazados import encuentros

FILAS = [(9426031, 21), (40235119, 23), (18218095, 23), (134606959, 27)]
BASE = Fraction(88259087653207, 233646220902400)


def comprobar(b, h, maximo):
    x, w = avanza(b, h)
    assert (x+1)%3 == 0 and b%9 == 7
    c = Counter()
    for a in range(maximo+1):
        for resto in (1, 3):
            modulo = 1 << (a+2)
            t = ((resto*3**a << a)-(x+1)//3)*pow(3**(w+1), -1, modulo)%modulo
            n = b+(9 << h)*t
            y, u = avanza(n, h+a)
            assert y%4 == (2 if resto == 1 else 0) and u == w+a
            H = h+a+(1 if a == 0 and h == 23 else 2)
            z, v = avanza(n, H-1)
            assert not any(m < n for m, _, _ in inversas(z, v+2, H-1))
            z, v = avanza(n, H)
            validas = {(m, j) for m, j, _ in inversas(z, v+2, H) if m < n}
            if h == 23 and a == 0:
                assert (z, 0) in validas
                c['temprano'] += 1
            elif resto == 1:
                assert validas == {((8*n+7)//9, H+3)}
                c['PI'] += 1
            else:
                assert ((avanza(n, h)[0]-2)//3, a+2) in validas
                c['PP'] += 1
    print('Inicio, corte, fechas', b, h, dict(c))


def descontar(ruta):
    tabla = {r: [d for d, *_ in lista] for r, _, _, lista in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines())}
    enlaces = {r: [(n, 22+a+len(p)) for a, p, n, *_ in filas]
               for r, filas in map(json.loads, (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines())}
    marcas = encuentros(21, 128)
    ganancia = 0
    for b, h in FILAS[1:]:
        r = b%589824
        libres = directas = 0
        # Índices físicos. Las palabras tras PI y los sitios desplazados se comprueban por separado.
        for t in range(1 << (37-h)):
            n = b+(9 << h)*t
            if any(n%(9 << H) == z for z, H in enlaces[r]):
                continue
            libres += 1
            x = avanza(n, 16)[0]
            destino = avanza(x, 21)
            if not any(destino == avanza(x+d, 21) for d in tabla[r]):
                directas += 1
        # Cruzar de nuevo por el resto X alargando exclusivamente lo que falta.
        k = 3 if h == 23 else 1
        x, w = avanza(b, h)
        i = (-(x+1)*pow(3**(w+2), -1, 1 << k))%(1 << k)
        X = avanza(b+(9 << h)*i, 16)[0]
        largo = h+k-16
        resto = X%(1 << largo)
        mascara = int.from_bytes((1 << resto).to_bytes(1 << (largo-3), 'little')*(1 << (21-largo)), 'little')
        assert libres == mascara.bit_count()
        for d in tabla[r]:
            mascara &= ~marcas[d]
        assert directas == mascara.bit_count()
        print('Inicio, unidades, sin F en cuatro pasos, nuevas', b, 1 << (37-h), libres, directas)
        ganancia += directas
    incremento = Fraction(ganancia, 6800 << 21)
    print('Incremento', incremento, 'unión', BASE+incremento, float((BASE+incremento)*100))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--maximo', type=int, required=True)
    args = parser.parse_args()
    for b, h in FILAS:
        comprobar(b, h, args.maximo)
    descontar(args.ruta)
