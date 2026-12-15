"""Contraste por la segunda coordenada y conservación de las decisiones de cada x."""
from argparse import ArgumentParser
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import zlib

from control_logaritmo import paso
from variaciones import GRUPOS

CENSOS = (9, 14, 17, 20, 22, 24, 26)
MUESTRAS = (32, 40, 44)
FECHA = '2026-12-14'
TOPE = (0, 1, 4)


def mezcla(n):
    mascara = (1 << 64)-1
    n = (n+0x9e3779b97f4a7c15) & mascara
    n = ((n ^ (n >> 30))*0xbf58476d1ce4e5b9) & mascara
    n = ((n ^ (n >> 27))*0x94d049bb133111eb) & mascara
    return n ^ (n >> 31)


def poblacion(h):
    base = 1 << h
    inicio = base+(8-base) % 12
    banda = range(inicio, 2*base, 12)
    if h in CENSOS:
        return banda
    n = len(banda)
    sitios = []
    for i in range(2048):
        a, b = i*n//2048, (i+1)*n//2048
        sitios.append(banda[a+mezcla((h << 48)+i) % (b-a)])
    return sitios


def punto(serie, indice, plazo, xs, codigos):
    assert len(xs) == len(codigos)
    fila = dict(serie=serie, fecha=FECHA, indice=indice, plazo=plazo,
                bits=max(xs).bit_length(), total=len(xs))
    fila.update({nombre: [] for nombre in GRUPOS})
    etiquetas = list(GRUPOS)
    for x, codigo in zip(xs, codigos):
        fila[etiquetas[codigo]].append(x)
    return fila


def trayectoria(x, k):
    p = 0
    for j in range(k+1):
        yield x, p
        p += x % 2
        x = paso(x)


def referencia(x, h, directa=False):
    # Se parte de b, no de a. Se generan todos sus antecesores, incluso
    # múltiplos de 3, sin podas por altura, peso ni detección previa.
    izq = list(trayectoria(x, h+4))
    der = list(trayectoria(3*x+2, h+4))
    fin = next((i for i in range(h+4) if min(izq[i][0], der[i][0]) == 1), h+4)
    respuesta = {}
    for k in sorted({h, h+1, h+4, fin}):
        a, p = izq[k]
        b, q = der[k]
        elegidos = {}
        capa = [b]
        for j in range(k+1):
            if directa:
                candidatos = range(2, x if j == k else ((max(a,b) << j)-2)//3+1, 3)
            else:
                candidatos = (z for w in capa for z in (w, (w-2)//3)
                              if z % 3 == 2 and (w == z or w == 3*z+2))
            for z in candidatos:
                if j == k and z >= x:
                    continue
                u, r = list(trayectoria(z, j))[-1]
                if u != a and u != b:
                    continue
                v, s = list(trayectoria(3*z+2, j))[-1]
                if (u, v) in ((a, b), (b, a)):
                    elegidos.setdefault(1 if j < k else 2, (j, z))
                    if j == k and z % 12 == 8 and (u,v,r,s) == (a,b,p,q):
                        elegidos.setdefault(4, (j, z))
            if not directa:
                capa = [2*w for w in capa] + [(2*w-1)//3 for w in capa if w % 3 == 2]
        respuesta[k] = sum(elegidos) + 8*(1 in elegidos and min(a,b) > 2), elegidos
    mascaras = []
    for k in (h, h+1, h+4):
        mascaras.append((respuesta[k][0] & 12) | (respuesta[min(k,fin)][0] & 3) | 16*(k>fin))
    return bytes(mascaras), respuesta


def comprobar(h, xs, datos):
    assert len(datos) == 3*len(xs) and max(datos) < 32
    indices = {0, len(xs)-1, len(xs)//2}
    if h <= 14:
        indices = set(range(len(xs)))
    if h <= 26:
        for corte in range(3):
            columna = datos[corte::3]
            for flag in set(columna):
                indices.add(columna.index(flag))
        for inicial in (1, 2, 3, 4, 8, 12):
            # Primer cambio en cada sentido, si existe.
            tabla = bytes(int(bool(i & inicial)) for i in range(256))
            a = datos[::3].translate(tabla)
            for k in (1, 2):
                b = datos[k::3].translate(tabla)
                for u, v in ((a, b), (b, a)):
                    baja = int.from_bytes(u, 'little') & ~int.from_bytes(v, 'little')
                    if baja:
                        indices.add(((baja & -baja).bit_length()-1)//8)
    for i in sorted(indices):
        marca, testigos = referencia(xs[i], h)
        assert datos[3*i:3*i+3] == marca, (h, xs[i], marca, datos[3*i:3*i+3], testigos)
    print('Contraste H, casos, revisados por la derecha', h, len(xs), len(indices), flush=True)


def guardar(carpeta, destino):
    bandas, muestras = [], []
    for h in CENSOS+MUESTRAS:
        xs = poblacion(h)
        datos = (carpeta/f'b{h}').read_bytes()
        comprobar(h, xs, datos)
        if h in CENSOS:
            bandas.append(dict(fecha=FECHA, indice=h, primero=xs[0], total=len(xs),
                               sha256=hashlib.sha256(datos).hexdigest(),
                               datos=base64.b64encode(zlib.compress(datos, 9)).decode()))
        for i, extra in enumerate(TOPE):
            columna = datos[i::3]
            print('K', h+extra, sorted(Counter(columna).items()), flush=True)
            if h in MUESTRAS:
                for serie, pos in [('tritonas', 0), ('empates', 2)]:
                    codigos = [(v >> pos) & 3 for v in columna]
                    muestras.append(punto('abc_'+serie+'_muestra', h, h+extra, xs, codigos))
    for nombre, filas in [('bandas', bandas), ('muestras', muestras)]:
        (destino/f'{nombre}_20261214.jsonl').write_text(
            ''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas), encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--binarios', type=Path, required=True)
    parser.add_argument('--destino', type=Path, required=True)
    args = parser.parse_args()
    for h in range(3, 7):
        for x in range(2**h, 2**(h+1)):
            if x % 12 == 8:
                assert referencia(x, h)[0] == referencia(x, h, True)[0]
    print('Coinciden avance directo e inversión entre H=3 y H=6.')
    guardar(args.binarios, args.destino)
