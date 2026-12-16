"""Contraste de huellas por bandas, corte y expansión directa en los bordes."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from contraste_huellas import ampliar, prefijo
from control_quince_doble import huella, t, valores


BASE = 12253269
BORDE = 604731407530069


def exigir(p, datos):
    if not p:
        raise ValueError(datos)


def maximo(k, H):
    # Cada nodo fija j bits del índice. Usar la menor imagen y el incremento.
    # El orden de exploración favorece imágenes grandes para acotar las restantes.
    cota = [1]
    for _ in range(H):
        cota.append(cota[-1]*3)
    mejor = 0
    pila = [(0, 0, 2, 9), (0, 0, 20, 81)]
    while pila:
        j, r, b, a = pila.pop()
        if r >= k:
            continue
        superior = b+a*((k-1-r) >> j)
        mejor = max(mejor, superior)
        if j == H or (superior+1)*cota[H-j] <= (mejor+1) << (H-j):
            continue
        for u in (b % 2, 1-b % 2):
            z = b+a*u
            pila.append((j+1, r+(u << j), t(z), a*(3 if z % 2 else 1)))
    return mejor


def consultar(orden, entrada):
    resultado = subprocess.run(orden, input=entrada, text=True, capture_output=True)
    exigir(resultado.returncode == 0 and not resultado.stderr, (orden, resultado.stderr))
    return tuple(map(int, resultado.stdout.split()))


def contrastar(args, k, H, puntos, m, esperado, mostrar=False):
    entrada = ' '.join(map(str, (k, H, len(puntos), *sorted(puntos))))+'\n'
    corte = consultar([args.corte, str(m)], entrada)
    bandas = consultar([args.bandas], entrada)
    exigir(len(corte) == 7 and len(bandas) == 6, (corte, bandas))
    exigir(corte[-1] == bandas[-1] == esperado, (k, H, corte, bandas, esperado))
    mayor = maximo(k, H)
    exigir(bandas[0] == mayor, (k, H, bandas, mayor))
    if mostrar:
        print('Corte', m, *corte, flush=True)
        print('Bandas', *bandas, flush=True)
        print('Entrada SHA-256', sha256(entrada.encode('ascii')).hexdigest())
    return mayor


def bordes(args):
    conteo = Counter()
    for k in (1, 2, 3, 8, 17, 31, 64, 111, 303):
        for H in (0, 1, 2, 5, 9, 17):
            pref = set().union(*(prefijo(a, H) for l in range(k) for a in valores(l)))
            salida = ampliar(pref)
            pruebas = [{1}, {2}, {3}, {max(salida)}, {max(salida)+1}, {81*k+20},
                       {b for b in range(6*k+1, 6*k+10)}, {9*k+2, 81*k+20},
                       {b for b in (3, 9, 27, 81, 243) if b in salida} or {243}]
            for i, puntos in enumerate(pruebas):
                contacto = bool(puntos & salida)
                mayor = contrastar(args, k, H, puntos, i % 3, contacto)
                exigir(mayor == max(pref), (k, H, mayor, max(pref)))
                conteo[contacto] += 1
    invalidas = ['', '0 0 1 2', '1 61 1 2', '1 1 0', '1 1 1 2 3', '1 0 1 0',
                 '1 1 1 2x', '1 0 2 1', f'{2**51+1} 1 1 2', f'1 1 1 {2**100}']
    casos = [(orden, datos) for datos in invalidas
             for orden in ([args.corte, '1'], [args.bandas])]
    casos += [([args.corte, m], '1 1 1 2') for m in ('-1', '31', '7x')]
    for orden, datos in casos:
        res = subprocess.run(orden, input=datos, text=True, capture_output=True)
        exigir(res.returncode == 1 and not res.stdout, (orden, datos))
    print('Bordes con apoyo, sin apoyo y entradas inválidas', conteo[True],
          conteo[False], len(casos), flush=True)


def trayectorias():
    exigir(BORDE == BASE+275*2**41 and 6*(BORDE.bit_length()-1)//5 == 58, BORDE)
    for v in (*range(64), 2**160, 2**160+1):
        k = BASE+2**42*v
        u = v//2
        l = 3812809365221+3**27*u if v % 2 else 3540909+3**26*u
        b = valores(l)[1-v % 2]
        exigir(l < k, (v, l))
        for a in valores(k):
            z = a
            for _ in range(40):
                z = t(z)
            exigir(z == 254945465+4*3**28*v and b in ampliar([z]), (k, z))
            exigir(t(t(t(z))) == b, (v, b))
    x, y = valores(BORDE)
    for j in range(136):
        exigir((x == y) == (j >= 15), (x, y, j))
        if j == 135:
            exigir(x == 81*166225828666635+20, x)
        x, y = t(x), t(y)
    print('66 desplazamientos y salida del borde en 135', flush=True)


def ejecutar(args):
    trayectorias()
    bordes(args)
    filas = []
    for k, H, m, apoyo in [(BASE, 39, 15, False), (BASE, 40, 15, True),
                           (BORDE, 58, 25, False)]:
        x, y = valores(k)
        hx, hy = (huella(z, H) for z in (x, y))
        for z, p in [(x, hx), (y, hy)]:
            exigir(p == ampliar(prefijo(z, H)), (k, H, z))
        print('Huellas', k, H, len(hx), len(hy), len(hx & hy), len(hx | hy),
              min(hx | hy), flush=True)
        contrastar(args, k, H, hx | hy, m, apoyo, True)
        filas.append(dict(serie='huellas_levantamiento', fecha='2026-12-16',
                          indice=k, plazo=H, total=len(hx | hy), formula=len(hx),
                          copa=len(hy), ambas=len(hx & hy)))
    datos = ''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas)
    if args.generar:
        args.cruce.write_text(datos, encoding='ascii')
    exigir(args.cruce.read_text() == datos, args.cruce)
    print(sha256(args.cruce.read_bytes()).hexdigest(), args.cruce.name)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bandas', type=Path)
    parser.add_argument('corte', type=Path)
    parser.add_argument('cruce', type=Path)
    parser.add_argument('--generar', action='store_true')
    opciones = parser.parse_args()
    opciones.bandas = opciones.bandas.resolve()
    opciones.corte = opciones.corte.resolve()
    ejecutar(opciones)
