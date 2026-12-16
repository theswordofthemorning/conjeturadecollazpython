"""Costes de saltos por rama y comparación con el plazo máximo ofrecido."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from saltos_simultaneos import leer


def particiones(n):
    def avanzar(a):
        if len(a) == n:
            yield a
        else:
            for i in range(max(a)+2):
                yield from avanzar(a+[i])
    yield from avanzar([0])


def clases(n):
    cuentas = Counter()
    for a in particiones(n+1):
        coste = sum(next((j-i-1 for j in range(i+1, n+1) if a[j] == a[i]), n-i)
                    for i in range(n))
        assert coste == sum(n+1-a.index(c) for c in set(a))-n-1
        assert coste >= n or a[0] == a[1]
        cuentas['total'] += 1
        cuentas['iguales'] += int(a[0] == a[1])
        cuentas['justo'] += int(a[0] != a[1] and coste == n)
        cuentas['admite'] += int(coste < n)
    print('N, particiones, iguales, certificadas y separadas en igualdad', n,
          cuentas['total'], cuentas['iguales'], cuentas['admite'], cuentas['justo'])


def comparar(h, tope):
    primero = otros = ampliado = solape = 0
    nuevos = Counter()
    for k in range(2**h, 2**(h+1)):
        x = 9*k+8
        u = 9*x+2
        a = set(leer(x, h)[0])
        b = set(leer(u, h)[0])
        largo = h+3*(tope-1)
        directo = not set(leer(x, largo)[0]).isdisjoint(leer(u, largo)[0])
        ampliado += int(directo)
        if a & b:
            assert directo
            primero += 1
            continue
        puntos = [x, u]
        for _ in range(1, tope):
            puntos.append(9*puntos[-1]+2)
        d0 = next((j for j in range(2, tope+1) if a.intersection(leer(puntos[j], h)[0])), None)
        if d0 is None:
            continue
        otros += 1
        distancias = [d0]
        for i in range(1, tope):
            limite = h+3*i
            orbita = set(leer(puntos[i], limite)[0])
            d = next((j-i for j in range(i+1, tope+1)
                      if orbita.intersection(leer(puntos[j], limite)[0])), tope+1-i)
            distancias.append(d)
            n = i+1
            if sum(min(dj-1, n-j) for j, dj in enumerate(distancias)) < n:
                nuevos[n] += 1
                solape += int(directo)
                if sum(nuevos.values()) == 1:
                    print('Primer caso, k, distancias y cabezas', k, distancias, puntos[:n+1])
                # Contraste a idéntico máximo local, incluso para ventanas cortas.
                assert set(leer(x, limite)[0]).intersection(leer(u, limite)[0])
                break
    print('h, primer salto, alternativa inicial, ganancias por N, directo largo, solapes',
          h, primero, otros, sorted(nuevos.items()), ampliado, solape)
    return dict(serie='espera_rama', fecha='2026-12-15', indice=h, plazo=h+3*(tope-1),
                total=2**h, formula=primero+sum(nuevos.values()), copa=ampliado, ambas=primero+solape)


def ejecutar(altura, tope, longitud, salida):
    assert 2 <= longitud <= 10 and 2 <= tope <= 16 and all(1 <= h <= 24 for h in altura)
    for n in range(1, longitud+1):
        clases(n)
    with salida.open('w', encoding='utf8') as f:
        for h in altura:
            print(json.dumps(comparar(h, tope), separators=(',', ':')), file=f)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--altura', type=int, nargs='+', required=True)
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--longitud', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    ejecutar(**vars(p.parse_args()))
