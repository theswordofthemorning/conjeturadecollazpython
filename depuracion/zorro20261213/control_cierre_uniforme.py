"""Huecos circulares y cierre para todos los pasos impares."""
import argparse
import json
from pathlib import Path

from cierre_cola import buenos
from control_regreso_total import exigir, paso


def pares(m, n, q):
    # Fijado el primer intervalo [0,n), barrer el inicio del segundo.
    # Se verifican todos los desplazamientos, incluso los que envuelven.
    cuenta = [0]*m
    for j in range(n):
        cuenta[(j*q) % m] += 1
    ahora = mejor = sum(cuenta[:n])
    for j in range(m):
        ahora += cuenta[(j+n) % m]-cuenta[j]
        mejor = max(mejor, ahora)
    limite = (q*n//m+2)*((n+q-1)//q)
    exigir(mejor <= limite, (m, n, q, mejor, limite))
    exigir(mejor*m*q <= q*n*n+5*n*m, (m, n, q, mejor))
    return mejor


def directo(k, c):
    m = 2**(k+c+4)
    etiquetas = []
    for b in range(m):
        x = b
        for _ in range(k+c):
            x = paso(x)
        etiquetas.append(x % 16 == 11)
    malos = set()
    for d in range(1, m, 2):
        hueco = 0
        for i in range(m+2**k-1):
            hueco = 0 if etiquetas[i*d % m] else hueco+1
            if hueco == 2**k:
                malos.add(d)
                break
    return malos


def medir(k, c, archivo):
    m = 2**(k+c+4)
    mascara = sum(1 << x for x in buenos(k+c))
    todo = (1 << m)-1
    malos = set()
    for d in range(1, m//2, 2):
        a = mascara
        for i in range(k):
            u = d*2**i % m
            a |= ((a >> u) | (a << (m-u))) & todo
        if a != todo:
            malos.update((d, m-d))
    if k+c <= 7:
        exigir(malos == directo(k, c), (k, c))
    # F pide éxito para el paso con todos los inicios, G sólo para un
    # paso entre d y 3d, conservando el mismo reloj final y el módulo.
    dobles = {d for d in malos if 3*d % m in malos}
    triples = {d for d in dobles if 3*d % m in dobles}
    h = 0
    x = 1
    for _ in range(m//4):
        h += int(x in malos)
        x = 3*x % m
    print('cierre', k, c, m//2, len(malos), len(dobles), len(triples), h,
          min(malos, default=0), flush=True)
    fila = dict(serie='cierre_uniforme', fecha='2026-12-17', indice=k, plazo=k+c,
                total=m//2, formula=m//2-len(malos), copa=m//2-len(dobles),
                ambas=m//2-len(malos))
    print(json.dumps(fila, separators=(',', ':')), file=archivo)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', nargs='+', type=int, required=True)
    parser.add_argument('--excesos', nargs='+', type=int, required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    exigir(min(args.bits) >= 1 and min(args.excesos) >= 0, args)
    for k in args.bits:
        for c in args.excesos:
            m, n = 2**(k+c+4), 2**k
            q = 3
            while q*q <= n:
                print('par', m, n, q, pares(m, n, q))
                q *= 3
    with args.salida.open('w') as archivo:
        for c in args.excesos:
            for k in args.bits:
                medir(k, c, archivo)
