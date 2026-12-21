"""Cotejo de la ventana por búsqueda literal y clasificación de los mínimos."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto
from ventanaBandas import completar, recorrer


def literal(x, j, u):
    z, w = salto(x, j)
    if 3**w < 2**j:
        return 0, 0, 0, 1, z
    # Cada palabra admitida ya tiene d≤j+floor(u log2 3) por precio
    # e inicio y < 2^j (z+1) / 3^w. Se recorren hasta las no mínimas.
    respuestas = []
    for y in range(1, ((z+1 << j)-1)//3**w+1):
        Y, i = y, 0
        for d in range(j+(3**u).bit_length()):
            h = 0
            t = z+1
            while t <= Y:
                t *= 3
                h += 1
            p = i-h
            if t-Y <= 1 << h and 0 < p <= w+u:
                a = 3**w << d
                b = 3**p << j
                if a < b or a == b and y < x:
                    respuestas.append((p, d, -y, h, t-Y))
            i += Y % 2
            Y = ((3*Y+1) if Y % 2 else Y)//2
    if respuestas:
        p, d, t, h, M = min(respuestas)
        return p, d, h, M, -t
    return None


def pequenos(tope, maximo):
    # Cada V de la banda tiene h determinado por V y Z, pues
    # el límite inferior es al menos 3^h Z.
    n = Counter()
    for x in range(1, tope+1):
        for j in range(1, maximo+1):
            z, w = salto(x, j)
            for u in range(5):
                q = literal(x, j, u)
                for k in (1, 3, 6):
                    r = recorrer(x, z, w, j, u, k)
                    assert r == q, (x, j, u, k, q, r)
                n[u, -1 if not q else min(q[2], 2)] += 1
    return [(k, *[n[k, i] for i in (-1, 0, 1, 2)]) for k in range(5)]


def clasificar(op):
    datos = defaultdict(dict)
    tabla = {r['padre']:r for r in leer(op.tabla)}
    perfil = {r['padre']:r for r in leer(op.perfil)}
    for f in leer(op.ventanas):
        r, n, w, k, p, d, h, M, y = f.values()
        assert n not in datos[r]
        datos[r][n] = k
        t = tabla[r]
        a, z, b, j = completar(t['origen'], t['destino'], t['peso'], op.fecha, op.tritos+2, n)
        assert (z, w) == salto(a, j) and w == b
        if n == 1:
            q = perfil[r]
            assert k <= min(q['D'], q['R'], q['finito'])
        if k <= op.tritos:
            assert k == max(0, p-w-2) and 0 < y < a
            assert 1 <= M <= 1 << h and 3**w << d <= 3**p << j
            assert salto(y, d) == (3**h*(z+1)-M, p+h)
        else:
            assert k == op.tritos+1 and p == d == h == M == -1 and y == 0
    assert set(tabla) == set(perfil) == set(datos) and len(datos) == 6800
    salidas = []
    grupos = Counter()
    for r in sorted(datos):
        d = datos[r]
        q = perfil[r]
        tope = q['finito']
        if d[1] < tope:
            assert set(d) == set(range(1, 2**(op.bits+1)))
        else:
            assert set(d) == {1}
        for b in range(tope):
            codigo = min(n for n in d if b < d[n])
            grupos[b, codigo] += 1
        if topes := sorted(n for n in d if d[n] >= tope):
            primero = topes[0]
            if primero > 1:
                assert d[1] == 0
                assert not any(d[n] for n in range(1, primero))
                salidas.append((r, tope-1, primero, primero.bit_length()-1))
        else:
            raise ValueError(r)
    codigos = sorted({n for _, n in grupos})
    assert codigos == [1, 2, 6, 12, 30]
    resumen = []
    for b in range(op.tritos+1):
        c = [grupos[b, n] for n in codigos]
        assert sum(c) == sum(q['finito'] > b for q in perfil.values())
        resumen.append((b, sum(c), *c))
    escribir(op.salida/'minimos.csv', 'padre hasta codigo bits', salidas)
    escribir(op.salida/'salidas.csv', 'nivel abiertas inicio sale0 sale10 sale100 sale1110', resumen)
    print(resumen[0], resumen[-1])
    if op.bordes:
        bordes = pequenos(op.bordes, op.reloj)
        escribir(op.salida/'bordes.csv', 'u sin_pase h0 h1 h2_o_mas', bordes)
        print('Literales', op.bordes*op.reloj*5)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('tabla', 'perfil', 'ventanas', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    for c in ('fecha', 'tritos', 'bits', 'bordes', 'reloj'):
        p.add_argument('--'+c, type=int, required=True)
    clasificar(p.parse_args())
