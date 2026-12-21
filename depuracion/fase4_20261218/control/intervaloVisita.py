"""Visita a un destino por un menor con el número mínimo de impares."""
from argparse import ArgumentParser
from csv import DictReader, writer
from functools import lru_cache
from pathlib import Path


def paso(n):
    return (3*n+1 if n % 2 else n)//2


def salto(n, l):
    p = 0
    for _ in range(l):
        p += n % 2
        n = paso(n)
    return n, p


@lru_cache(maxsize=None)
def bloques(k):
    # Para cada ruta que empieza en y=u+2^k*t, t>=1, se puede
    # rechazar en bloque si ya en t=1 baja y su pendiente es <1.
    tabla, libres = [], []
    m = 1 << k
    for u in range(m):
        z, w = u, 0
        aceptar = True
        for i in range(1, k+1):
            w += z % 2
            z = paso(z)
            a = 3**w << (k-i)
            if z+a < u+m and a < m:
                aceptar = False
        tabla.append((z, 3**w, w))
        if aceptar:
            libres.append(u)
    anteriores = []
    j = 0
    for u in range(m):
        if j < len(libres) and libres[j] == u:
            j += 1
        anteriores.append((u-libres[j-1]) % m)
    return tabla, anteriores


def posibles(x, z, tope):
    assert x > 0 and z >= x and tope >= 0
    tres = 1
    for p in range(1, tope+1):
        desde = max(p, ((2*x*tres-1)//z).bit_length())
        hasta = ((3*x-3+p)*tres//z).bit_length()-1
        for l in range(desde, hasta+1):
            m = z << l
            a = max((2*x+1)//3, (m-p*tres+3*tres-1)//(3*tres))
            b = min(x-1, (m-tres)//(3*tres))
            if a <= b:
                yield p, l, a, b
        tres *= 3


def visita(x, z, tope, k=14):
    if min(x, z) < 1 or tope < 0 or not 1 <= k <= 18:
        raise ValueError('Se necesitan enteros positivos, tope no negativo y bloque entre 1 y 18')
    if z < x:
        return 0, 0, z
    if x == 1:
        return None
    tabla, anteriores = bloques(k)
    m = 1 << k
    for p, l, a, b in posibles(x, z, tope):
        while a <= b:
            if a >= m and l >= k:
                b -= anteriores[b % m]
            else:
                b -= 1-b % 2
            if b < a:
                break
            y, t, faltan = b, l, p
            while t >= k:
                base, escala, w = tabla[y % m]
                y = base+escala*(y >> k)
                t -= k
                faltan -= w
                if y < x or not 0 <= faltan <= t:
                    break
            else:
                if salto(y, t) == (z, faltan):
                    return p, l, b
            b -= 1
    return None


def desandar(x, j, y, l):
    def ruta(v, i):
        camino = [v]
        for _ in range(i):
            camino.append(paso(camino[-1]))
        return camino

    a, b = ruta(x, j), ruta(y, l)
    assert a[j] == b[l]
    while min(l, j) > 0 and a[j-1] == b[l-1]:
        j -= 1
        l -= 1
    return j, l


def buscar(tabla, salida, j, tritos, bloque):
    n = 0
    with tabla.open(encoding='utf-8') as f, salida.open('w', encoding='utf-8', newline='') as g:
        out = writer(g, lineterminator='\n')
        out.writerow('padre t origen peso destino p d socio j0 d0 tritos'.split())
        for fila in DictReader(f):
            r, t, x = (int(fila[k]) for k in ('padre', 't', 'origen'))
            assert x == r+589824*t
            z, w = salto(x, j)
            cita = visita(x, z, w+2+tritos, bloque)
            if cita:
                p, l, y = cita
                assert y < x and salto(y, l) == (z, p)
                assert (1 << l)*3**w <= (1 << j)*3**p
                i, d = desandar(x, j, y, l)
                resto = [p, l, y, i, d, max(0, p-w-2)]
                n += 1
            else:
                resto = [-1, -1, 0, -1, -1, -1]
            out.writerow([r, t, x, w, z, *resto])
    print('Con visita', n)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('tabla', 'salida'):
        p.add_argument('--'+nombre, type=Path, required=True)
    for nombre in ('fecha', 'tritos', 'bloque'):
        p.add_argument('--'+nombre, type=int, required=True)
    op = p.parse_args()
    buscar(op.tabla, op.salida, op.fecha, op.tritos, op.bloque)
