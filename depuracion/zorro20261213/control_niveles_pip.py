"""Cruce de los niveles a ambos lados con las reducciones previas en el mismo X."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json

import numpy as np

from control_rama_impar import inversas
from control_salida_ocho import escribir, reuniones
from verificar_bloques import avanza
from verificar_desplazados import encuentros

BASE = Fraction(3530366259951, 9345848836096)
N = 1 << 21


def derechos(n, k):
    x, w = avanza(n, 20)
    b = n+(9 << 20)*k
    y, u = avanza(b, 38)
    assert (w, u) == (13, 31)
    resultado = []
    for d in range(1, 9):
        a = [(m, j, D) for m, j, D in inversas(3**d*(x+1)-1, 15+d, 20) if m < n]
        if a:
            m, j, D = min(a)
            assert avanza(m, j)[0] == 3**d*(x+1)-1
            resultado.append([d, m, j, D])
        else:
            assert not list(inversas(3**d*(y+1)-1, 33+d, 38))
    assert len(resultado) <= 1
    return resultado


def lados():
    izquierda = np.zeros(1 << 19, dtype=np.uint16)
    derecha = {d: np.zeros_like(izquierda) for d in (0, 2, 4)}
    for k in range(1, 22):
        for h, r in reuniones(k):
            assert h >= 2
            W = (3**k*(r+1))%(1 << h)
            if W%4 == 3:
                assert k <= 8
                izquierda[W//4::1 << (h-2)] |= 1 << (k-1)
            if k in derecha and (r+1)%4 == 3:
                derecha[k][(r+1)//4::1 << (h-2)] = 1
    for i in (0, 2, 4, 6):
        assert np.array_equal((izquierda >> i) & 1, (izquierda >> (i+1)) & 1)
    return izquierda, derecha


def proyectar(izq, der):
    # X=T^16(n)=16c+2, T^20(n)+1=9c+3. Cada c módulo 2^17
    # lleva 2^20 unidades. En a>=17 se suman todas las longitudes.
    c = np.arange(1 << 17, dtype=np.int64)
    x = 9*c+3
    valor = np.zeros_like(c)
    for a in range(1, 16):
        ids = c[(x & -x) == 1 << a]
        w = (3**a*(x[ids] >> a))%(1 << (17-a))
        ok = (w%4 == 3)
        exitos = ((izq & ((1 << min(a+1, 8))-1)) != 0) | (der != 0)
        por_resto = exitos.reshape((-1, 1 << (15-a))).sum(0)
        valor[ids[ok]] = por_resto[w[ok]//4] << (16-a)
    valor[x%(1 << 16) == 0] = int(((izq | der) != 0).sum())
    assert int(valor.max()) <= 1 << 20
    return valor


@cache
def clase(resto, k):
    return int.from_bytes((1 << resto).to_bytes(1 << (k-3), 'little')*(1 << (21-k)), 'little')


def mascara(n, h):
    k = h-16
    return clase(avanza(n, 16)[0]%(1 << k), k)


def calcular(ruta):
    izq, der = lados()
    cero = np.zeros_like(izq)
    pi = proyectar(np.ones_like(izq), cero)
    a = proyectar(izq, cero)
    b = {d: proyectar(cero, tabla) for d, tabla in der.items()}
    u = {d: proyectar(izq, tabla) for d, tabla in der.items()}
    for d, tabla in der.items():
        print('Nivel derecho, izquierdos, derecho, unión sobre 2^19',
              d, int((izq != 0).sum()), int(tabla.sum()), int(((izq | tabla) != 0).sum()))
    tabla = {r: [d for d, *_ in lista] for r, _, _, lista in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines())}
    previas = {r: [(n, 22+a+len(p)) for a, p, n, *_ in filas]
               for r, filas in map(json.loads, (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines())}
    for n, h in [(40235119, 23), (18218095, 23), (134606959, 27)]:
        previas[n%589824].append((n, h))
    marcas = encuentros(21, 128)
    cuentas = Counter()
    grupos = Counter()
    with (ruta/'niveles_pip_20261215.jsonl').open('w') as salida:
        for r, tipo, n, _, _, k, _ in map(json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines()):
            if tipo != 'I':
                continue
            visitas = derechos(n, k)
            d = visitas[0][0] if visitas else 0
            grupos[d] += 1
            anterior = 0
            for distancia in tabla[r]:
                anterior |= marcas[distancia]
            for origen, h in previas[r]:
                anterior |= mascara(origen, h)
            libres = (np.frombuffer(anterior.to_bytes(N//8, 'little'), np.uint8)[::2] & 4) == 0
            propias = int(u[d].sum())
            i, j, union = [int(np.sum(v, where=libres)) for v in (a, b[d], u[d])]
            assert max(i, j) <= union <= min(i+j, propias)
            libre = int(np.sum(pi, where=libres))
            for nombre, v in zip(('propias', 'i', 'j', 'union', 'libre'), (propias, i, j, union, libre)):
                cuentas[d, nombre] += v
            escribir(salida, [r, visitas, propias, i, j, union, libre])
    print('Distribución de padres', grupos)
    assert sum(cuentas[d, "libre"] for d in grupos) == (74358832-2*(18320885+4202)) << 19
    ganancia = 0
    with (ruta/'cruce_niveles_pip_20261215.jsonl').open('w') as salida:
        for d in sorted(grupos):
            p, i, j, union, libre = [cuentas[d, k] for k in ('propias', 'i', 'j', 'union', 'libre')]
            ganancia += union
            print('Nivel, propias, solape, nuevas, sólo derechas nuevas', d, p, p-union, union, union-i)
            escribir(salida, dict(serie='niveles_pip', fecha='2026-12-15', indice=d, plazo=21,
                                  total=libre, formula=i, copa=j, ambas=i+j-union))
    delta = Fraction(ganancia, 6800 << 41)
    print('Aumento y unión', delta, BASE+delta, float(100*(BASE+delta)))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    calcular(parser.parse_args().ruta)
