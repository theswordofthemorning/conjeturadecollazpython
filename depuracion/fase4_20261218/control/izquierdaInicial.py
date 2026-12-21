"""Inversión hasta consumir el peso del primer destino auxiliar, sin tritos extra."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def visita_inicial(x):
    z, w = x, 0
    for _ in range(16):
        w += z % 2
        z = (3*z+1 if z % 2 else z)//2
    assert 11 <= w <= 16 and z % 3 in (1, 2)

    def retroceder(y, faltan, longitud):
        if y < x and 2**longitud*3**faltan <= 65536:
            return y, longitud
        if not faltan or longitud+faltan > 16:
            return None
        if y % 3 == 2:
            corto = retroceder((2*y-1)//3, faltan-1, longitud+1)
            if corto:
                return corto
        return retroceder(2*y, faltan, longitud+1)

    socio = retroceder(z//3, w-1, 0)
    if socio:
        y, longitud = socio
        assert 0 < y < x
        p = 0
        for _ in range(longitud):
            p += y % 2
            y = (3*y+1 if y % 2 else y)//2
        assert y == z//3 and 2**longitud*3**(w-1-p) <= 65536
    return w, bool(socio)


def comprobar(avisos):
    cuenta = Counter()
    with avisos.open(encoding='utf-8') as archivo:
        for fila in DictReader(archivo):
            x = int(fila['binario'])
            w, nueva = visita_inicial(x)
            previa = int(fila['modo']) != 0
            assert w == int(fila['peso']) and (nueva or not previa)
            cuenta[w, previa, nueva] += 1
    print('peso,cabeceras,previas,izquierda,adicionales')
    for w in range(11, 17):
        a, b, c = (cuenta[w, i, j] for i, j in [(1, 1), (0, 1), (0, 0)])
        print(w, a+b+c, a, a+b, b, sep=',')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--avisos', required=True, type=Path)
    comprobar(parser.parse_args().avisos)
