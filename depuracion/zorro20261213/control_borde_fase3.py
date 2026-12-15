"""Busca las pérdidas de Corto invirtiendo desde 1 y 2 en vez de barrer S."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import base64
import json
import zlib

from control_bandas_fase3 import referencia, trayectoria


def origenes(k, maximo):
    capa = [(1, 0), (2, 0)]
    for _ in range(k):
        capa = [(2*w, p) for w,p in capa] + [
            ((2*w-1)//3, p+1) for w,p in capa if w % 3 == 2 and p < maximo]
    return capa


def candidatos(h, t):
    casos = {}
    for op in (0, 1):
        maximo = 0
        while 3**(maximo+1+op) <= 2 << t:
            maximo += 1
        for v, p in origenes(h+t, maximo):
            x, resto = divmod(v-2, 3) if op else (v, 0)
            if not resto and x % 12 == 8 and x.bit_length() == h+1:
                casos.setdefault(x, []).append(('y' if op else 'x', p))
    return casos


def comprobar(h, primero, datos):
    iniciales = int.from_bytes(datos[::3], 'little')
    filtro = int.from_bytes(bytes([8])*(len(datos)//3), 'little')
    for i,t in enumerate((1, 4), 1):
        bits = iniciales & filtro & ~int.from_bytes(datos[i::3], 'little')
        censo = set()
        while bits:
            j = ((bits & -bits).bit_length()-1)//8
            censo.add(primero+12*j)
            bits &= bits-1
        borde = candidatos(h, t)
        perdidas = {}
        for x, causas in sorted(borde.items()):
            marcas, testigos = referencia(x, h)
            j = (x-primero)//12
            assert marcas == datos[3*j:3*j+3]
            if marcas[0] & 8:
                assert not marcas[i] & 8 and marcas[i] & 1
                perdidas[x] = causas
        assert censo == perdidas.keys()
        print('H, aumento, candidatos, pérdidas, causas', h, t, len(borde), len(censo),
              sorted(Counter(c for lista in perdidas.values() for c in lista).items()))
        if censo:
            x = min(censo)
            j, z = referencia(x, h)[1][h][1][1]
            for k in (h, h+t):
                pareja = [list(trayectoria(w, k))[-1] for w in (x, 3*x+2)]
                anterior = [list(trayectoria(w, j+k-h))[-1][0] for w in (z, 3*z+2)]
                assert sorted(anterior) == sorted(v for v,p in pareja)
                print('x, K, (sitio,peso) de cada lado, z, j', x, k, pareja, z, j+k-h)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bandas', type=Path, required=True)
    args = parser.parse_args()
    with args.bandas.open(encoding='utf-8') as archivo:
        for linea in archivo:
            fila = json.loads(linea)
            comprobar(fila['indice'], fila['primero'], zlib.decompress(base64.b64decode(fila['datos'])))
