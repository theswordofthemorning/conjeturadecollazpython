"""Reconstruir el cruce desde las alturas finales y proyectar W sobre el corte 16."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

import numpy as np

from control_desplazados import reunir
from verificar_bloques import avanza, clasificar
from verificar_tercera_pip import clase

N = 1 << 21


def buscar():
    # Para cada entrada aumentada impar, C = 2^21 T^21(W-1) - 3^v W.
    # La igualdad de C con compensación de pesos decide todo el cilindro.
    w = np.arange(1, N, 2, dtype=np.int64)
    x = w-1
    peso = np.zeros_like(w)
    for _ in range(21):
        impar = x%2
        x = (x+impar*(2*x+1))//2
        peso += impar
    C = N*x-3**peso*w
    W = w[1::2]
    izq = np.full(len(W), 99, dtype=np.int32)
    der = {0: np.zeros(len(W), dtype=bool)}
    for d in [*range(1, 22), -2, -4]:
        u = ((W*pow(3, -d, N))%N)//2
        ok = (C[u] == C[1::2]) & (peso[u] == peso[1::2]+d)
        if d > 0:
            izq[ok] = np.minimum(izq[ok], d)
        else:
            der[-d] = ok
    assert set(np.unique(izq)) == {1, 3, 5, 7, 99}
    return W, izq, der


def proyeccion(W, izq, der):
    # A cada W le corresponde una sola clase de c con 9c+3=T^20(n)+1.
    # Se suman las longitudes a>=17 en la última línea.
    M = 1 << 17
    total = np.zeros(M, dtype=np.int64)
    izquierda = np.zeros_like(total)
    derecha = {d: np.zeros_like(total) for d in der}
    cruce = {d: np.zeros_like(total) for d in der}
    for a in range(1, 18):
        u = (1 << a)*pow(3, -a, M)%M
        c = ((u*W-3)*pow(9, -1, M))%M
        factor = 1 << max(0, 16-a)
        def contar(indices):
            return np.bincount(indices, minlength=M)*factor
        total += contar(c)
        si = izq <= a+1
        izquierda += contar(c[si])
        for d, bits in der.items():
            derecha[d] += contar(c[bits])
            cruce[d] += contar(c[si & bits])
    assert int(total.sum()) == 1 << 35
    return total, izquierda, derecha, cruce


def verificar(ruta):
    W, izq, der = buscar()
    total, izquierda, derecha, cruce = proyeccion(W, izq, der)
    datos = {r: (n, k) for r, tipo, n, _, _, k, _ in map(
        json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines()) if tipo == 'I'}
    tabla = {r: [d for d, *_ in lista] for r, _, _, lista in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines()) if r in datos}
    anteriores = {r: [(a, p) for a, p, *_ in filas] for r, filas in map(
        json.loads, (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines())}
    for r in (127087, 523375):
        anteriores[r].append((1, 'III'))
    anteriores[127087].append((3, 'PII'))
    marcas = reunir(21, 128)
    grupos = Counter()
    nuevas = 0
    for r, visitas, propias, i, j, union, libres in map(
            json.loads, (ruta/'niveles_pip_20261215.jsonl').read_text().splitlines()):
        n, k = datos.pop(r)
        x, w = avanza(n, 20)
        assert w == 13 and n%589824 == r
        z = n+(9 << 20)*k
        y, u = avanza(z, 38)
        assert u == 31
        admisibles = []
        for d in range(1, 9):
            a = clasificar(n, 20, 3**d*(x+1)-1, w+2+d)
            b = clasificar(z, 38, 3**d*(y+1)-1, u+2+d)
            assert a == b and a in (0, 2)
            if a:
                admisibles.append(d)
        assert admisibles == [f[0] for f in visitas]
        nivel = admisibles[0] if admisibles else 0
        for d, m, h, paso in visitas:
            Y, v = avanza(m, h)
            assert 0 < m < n and Y == 3**d*(x+1)-1
            assert paso == 2**h*3**(w+2+d-v) <= 9 << 20
        previo = 0
        for d in tabla[r]:
            previo |= marcas[d]
        ocupado = np.unpackbits(np.frombuffer(previo.to_bytes(N//8, 'little'), np.uint8))[2::16].astype(bool)
        for a, p in anteriores[r]:
            h, x, _, _ = clase(a, p)
            assert x%16 == 2
            ocupado[x//16::1 << (h-20)] = True
        def restante(v):
            return int(v.sum())-int(v[ocupado].sum())
        assert restante(total) == libres and restante(izquierda) == i
        assert restante(derecha[nivel]) == j and restante(cruce[nivel]) == i+j-union
        assert int((izquierda+derecha[nivel]-cruce[nivel]).sum()) == propias
        for nombre, valor in [('total', libres), ('formula', i), ('copa', j), ('ambas', i+j-union)]:
            grupos[nivel, nombre] += valor
        nuevas += union
    assert not datos
    for fila in map(json.loads, (ruta/'cruce_niveles_pip_20261215.jsonl').read_text().splitlines()):
        for nombre in ['total', 'formula', 'copa', 'ambas']:
            assert fila[nombre] == grupos.pop((fila['indice'], nombre))
    assert not grupos
    print('Casos por primer nivel izquierdo', Counter(map(int, izq)))
    print('Unidades nuevas', nuevas, Fraction(nuevas, 6800 << 41))
    print('Coinciden los cruces en los 1544 padres, incluidos los dos extremos de valoración.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    verificar(parser.parse_args().ruta)
