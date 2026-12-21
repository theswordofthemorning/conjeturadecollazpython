"""Verificar bloques de clase común usando como marca la primera entrada bajo 101."""
from argparse import ArgumentParser
from pathlib import Path
import csv

CASOS = ((5, 8, 7010), (6, 11, 18818), (7, 13, 151444),
         (8, 15, 296592), (8, 15, 311152), (8, 15, 611144))


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def conjunto(n, elegidos):
    # Tras la primera posición ya vista, todo el resto del recorrido
    # es conocido. En 1 se guarda el ciclo y se deja H infinito.
    visto = {1, 2}
    fechas = {}
    for x in range(2, n+1):
        z = x
        i = 0
        while z not in visto:
            visto.add(z)
            z = paso(z)
            i += 1
            if i > 10000:
                raise RuntimeError('Se agotó el límite de comprobación')
        if x in elegidos:
            fechas[x] = i
    return fechas


def menores(n, metas):
    # Por orden de inicio basta seguir hasta la primera caída bajo
    # el mismo inicio. Se protege el ciclo de 1 por separado.
    primero = {1: 1, 2: 1}
    for y in range(2, n+1):
        a = y
        for _ in range(10000):
            if a < y:
                break
            if a in metas and a not in primero:
                primero[a] = y
            if a % 2:
                a += (a+1)//2
            else:
                a >>= 1
        else:
            raise RuntimeError('No se verificó descenso')
    return primero


def tramo(x, k):
    a = [x]
    w = 0
    while a[-1] > 100:
        w += int(len(a) <= k and a[-1] % 2)
        a.append(paso(a[-1]))
        if len(a) > 10000:
            raise RuntimeError('Sin entrada')
    assert len(a) > k and a[-1] > 50
    z = a[-1]
    for _ in range(10000):
        if z == 1:
            return a, w
        z = paso(z)
    raise RuntimeError('Sin entrada en 1')


def cortes(op):
    datos = {x+r: tramo(x+r, k)
             for l, k, b in CASOS for x in (b, b+(9 << k)) for r in range(l)}
    limite = max(datos)
    fechas = conjunto(limite, datos)
    metas = {z for x, (a, _) in datos.items() for z in a[:fechas[x]+1]}
    entrada = menores(limite, metas)
    assert set(entrada) >= metas
    for x, (a, _) in datos.items():
        i = fechas[x]
        assert i < len(a) and entrada[a[i]] < x
        assert all(entrada[z] == x for z in a[:i])
    with op.destino.open('x', newline='') as f:
        p = csv.writer(f, lineterminator='\n')
        p.writerow('largo,k,inicio,otro,peso,destino,segundo,entrada,otra_entrada,fechas'.split(','))
        for l, k, b in CASOS:
            o = b+(9 << k)
            lados = []
            for x in (b, o):
                encabezados = {(datos[x+r][0][k], datos[x+r][1], datos[x+r][0][-1])
                               for r in range(l)}
                assert len(encabezados) == 1
                lados.append(encabezados.pop())
            (z, w, u), (v, j, t) = lados
            assert w == j and v-z == 9*3**w and u != t
            h = [fechas[b+r] for r in range(l)]
            assert h == [fechas[o+r] for r in range(l)] and max(h) > 0
            p.writerow([l, k, b, o, w, z, v, u, t, ' '.join(map(str, h))])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    cortes(p.parse_args())
