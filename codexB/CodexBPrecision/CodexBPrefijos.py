# Codex B. Adaptación de prefijosCasas.py de Astra en F4-307 con tope configurable y consultas separadas.
"""Repartir las continuaciones de cada cabecera en la nueva fecha de lectura."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir, camino
from repartirRamas import Profunda


def fijas(e, pares):
    enteras = defaultdict(set)
    mixtas = []
    for fila in leer(e/'sociosMinimos.csv')+leer(e/'sociosCompletos.csv'):
        x, j, t, b, r = (fila[k] for k in ('origen', 'j', 't', 'tritos', 'padre'))
        if b:
            mixtas.append((r, b, t % 3**b, max(16, j), x % 2**max(16, j)))
            continue
        assert j >= 16
        enteras[x % 65536].add((j, x % 2**j))
    for fila in leer(e/'nuevas/familias.csv'):
        x, j = fila['origen'], fila['j']
        enteras[x % 65536].add((j, x % 2**j))
    for x in (652644807919, 142411890281151):
        enteras[x % 65536].add((389, x))
    for linea in pares.read_text().splitlines():
        x, y = map(int, linea.split())
        if x % 65536 != 65535:
            enteras[x % 65536].add((34, x))
    assert 65535 not in enteras
    assert len({r for r, *_ in mixtas}) == len(mixtas) == 24
    return enteras, mixtas


def emision(z, f, extra):
    # 0/1/2 son las prohibiciones de F4-239, el fichero antiguo
    # distingue además el resto y la marca de altura.
    if not extra:
        return f
    m = f//2
    anterior = (1+(m-1) % 2 if m else 0) | (f % 2)
    nuevo = anterior | extra
    return -1 if nuevo == 3 else 2*(nuevo+2*int(z % 3 == 1))


def generar(op):
    e = op.evidencia
    j = op.fecha
    assert 16 <= j <= 34
    q = Profunda(op)
    previas, mixtas = fijas(e, op.pares)
    modos = {v['binario']:v['modo'] for v in leer(e/'avisos.csv')}
    respuestas = {}
    for ruta in (op.altas,):
        with ruta.open() as f:
            for linea in f:
                *clave, n = map(int, linea.split())
                if clave[0] > 68:
                    assert respuestas.setdefault(tuple(clave), n) == n
    peticiones = set()
    cabecera = (1 << j)-1

    def claves(x, n):
        q.pedidos.clear()
        q.prefijo(x, n, modos[x % 65536])
        if not q.pedidos:
            return None, None, None
        (k, w, z, f), = q.pedidos
        assert k == n
        signo = None
        if n > j:
            lista = camino(x, n)[0]
            signo = next((u % 2 for u in lista[j:n] if u % 3 == 1), None)

        def incorporar(flag):
            if flag and signo is not None:
                if flag == 1+signo:
                    return None
                flag = 0
            a = emision(z, f, flag)
            if a < 0:
                return None
            clave = n, w, z, a
            peticiones.add(clave)
            return clave
        return tuple(incorporar(flag) for flag in range(3))

    def valor(k):
        return 0 if k is None else respuestas[k]

    # Los cilindros de retirada se reducen primero a una anticadena.
    arboles = {}
    for h, lista in previas.items():
        fechas = defaultdict(set)
        for n, x in sorted(lista):
            if all(u >= n or x % 2**u not in v for u, v in fechas.items()):
                fechas[n].add(x)
        arboles[h] = [(n, x) for n, l in fechas.items() for x in sorted(l)]

    def descuentos(coleccion):
        salida = []
        for n, x in coleccion:
            if n > j:
                salida.append((x & cabecera, claves(x, n)))
            else:
                salida.extend((a, claves(a, j)) for a in range(x, 2**j, 2**n))
        return salida

    def hacer():
        for h, modo in sorted(modos.items()):
            if h == 65535:
                continue
            restar = defaultdict(list)
            for a, c in descuentos(arboles.get(h, ())):
                restar[a].append(c)
            for a in range(h, 1 << j, 65536):
                c = claves(a, j)
                if c[0] is not None:
                    yield a, c, restar.get(a, ())

    def condicionales():
        # Una visita con n<=j y las cifras ya fijadas da D al leer j.
        # Para n>j descontar sólo el trozo que sobrevive al resto.
        for r, b, t, n, x in mixtas:
            if n <= j:
                continue
            previos = arboles.get(r % 65536, ())
            if any(l <= n and x % 2**l == y for l, y in previos):
                continue
            pendientes = [(l, y) for l, y in previos if l > n and y % 2**n == x]
            yield r, b, t, n, x, claves(x, n), [c for a, c in descuentos(pendientes)]

    if not op.valores:
        for _ in hacer():
            pass
        list(condicionales())
        with (op.salida/'consultas').open('w') as f, (op.salida/'ultima').open('w') as g:
            for clave in sorted(peticiones, reverse=True):
                print(*clave, file=g if clave[0] > 68 else f)
        print('Consultas', j, len(peticiones))
        return
    with op.valores.open() as f:
        for l in f:
            *c, n = map(int, l.split())
            respuestas[tuple(c)] = n

    def neto(c, lista):
        d, l, r = (valor(k)-sum(valor(v[i]) for v in lista) for i, k in enumerate(c))
        assert max(l, r) <= d <= l+r and min(l, r) >= 0, (d, l, r, c)
        return d, l, r

    cantidad = 0
    with (op.salida/'prefijos').open('w') as f:
        for a, c, l in hacer():
            triple = neto(c, l)
            if triple[0]:
                print(a, *triple, file=f)
                cantidad += 1
    adicionales = []
    for r, b, t, n, x, c, l in condicionales():
        d, iz, dr = neto(c, l)
        if d:
            adicionales.append((r, b, t, n, x, x & cabecera, d, iz, dr))
    escribir(op.salida/'mixtas.csv', 'padre b t n x prefijo total L R', adicionales)
    print('Prefijos', j, cantidad, 'condicionales', len(adicionales))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('evidencia', 'pares', 'altas', 'inversas', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    p.add_argument('--valores', type=Path)
    p.add_argument('--fecha', type=int, required=True)
    p.set_defaults(respuestas=None)
    p.add_argument('--tritos', type=int, required=True)
    generar(p.parse_args())
