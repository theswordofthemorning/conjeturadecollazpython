"""Censo del borde de {1,2}. La población queda fija durante los tres cortes."""
from argparse import ArgumentParser
import base64
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import zlib

from control_borde_fase3 import candidatos
from control_bandas_fase3 import TOPE, punto, trayectoria


def censar(programa, bandas, desde, hasta, salida):
    completos = {}
    with bandas.open(encoding='utf-8') as archivo:
        for linea in archivo:
            fila = json.loads(linea)
            datos = zlib.decompress(base64.b64decode(fila['datos']))
            completos[fila['indice']] = (fila['primero'], datos)
    filas = []
    print('H | borde | Corto en H | pérdidas +1 | pérdidas +4 | primer caso +4 | quedan H,H+1,H+4 en borde')
    with TemporaryDirectory() as carpeta:
        lista, resultado = Path(carpeta)/'sitios', Path(carpeta)/'salida'
        for h in range(desde, hasta+1):
            borde = candidatos(h, 4)
            xs = sorted(borde)
            assert set(candidatos(h, 1)) <= borde.keys()
            lista.write_text(''.join(f'{x}\n' for x in xs), encoding='ascii')
            subprocess.run([programa.resolve(), str(h), '0', resultado, lista],
                           check=True, stdout=subprocess.DEVNULL)
            datos = resultado.read_bytes()
            assert len(datos) == 3*len(xs)
            for i,x in enumerate(xs):
                marcas = datos[3*i:3*i+3]
                if h in completos:
                    primero, crudo = completos[h]
                    j = (x-primero)//12
                    assert marcas == crudo[3*j:3*j+3]
                for extra, marca in zip(TOPE, marcas):
                    bajo = any(list(trayectoria(v,h+extra))[-1][0] <= 2 for v in (x, 3*x+2))
                    if extra == 4:
                        assert bajo
                    if marcas[0] & 8:
                        assert bajo == (not marca & 8)
            perdidas, quedan = [], []
            for i, extra in enumerate(TOPE):
                corto = [int(bool(v & 8))+2*bool(w & 8) for v,w in zip(datos[i::3],datos[::3])]
                mejoras = [v & 3 for v in datos[i::3]]
                filas.append(punto('abc_borde', h, h+extra, xs, corto))
                filas.append(punto('abc_borde_tritonas', h, h+extra, xs, mejoras))
                perdidas.append(corto.count(2))
                quedan.append(mejoras.count(0))
            primero = xs[corto.index(2)] if 2 in corto else '—'
            print(h,len(xs),sum(bool(w & 8) for w in datos[::3]),*perdidas[1:],primero,
                  ','.join(map(str, quedan)),sep=' | ',flush=True)
    salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                      encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--programa', type=Path, required=True)
    parser.add_argument('--bandas', type=Path, required=True)
    parser.add_argument('--desde', type=int, required=True)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    if not 9 <= args.desde <= args.hasta <= 44:
        parser.error('Se requieren bandas entre 9 y 44')
    censar(args.programa, args.bandas, args.desde, args.hasta, args.salida)
