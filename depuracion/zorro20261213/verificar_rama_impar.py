"""Segundo recorrido desde todos los visitantes enteros, sin usar el árbol inverso."""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path


def proyeccion(r, h):
    x = r
    for j in range(h):
        if j >= 16 and x%2 == 0:
            return None
        x = (x+1)//2 + (x if x%2 else 0)
    return x


def comprobar(filas, hojas, h):
    modulo = 9*2**h
    solas = {}
    metas = defaultdict(set)
    observadas = set()
    for inicial in hojas:
        for r in range(inicial, modulo, 589824):
            y = proyeccion(r,h)
            if y is None:
                continue
            assert inicial not in observadas
            observadas.add(inicial)
            coef = proyeccion(r+modulo,h)-y
            p = 0
            while 3**p < coef:
                p += 1
            assert 3**p == coef and h-3 <= p <= h+2
            if h==18:
                assert y%9==8
            solas[r] = y,p
            z, c = divmod(y,3)
            assert c in (1,2)
            for valor, s in ((y,p),(3*y+c,p+1),(z,p-1)):
                assert 0 < valor < 3**s
                metas[valor].add(s)
    assert len(observadas)==len(hojas)==len(solas)==len(filas)==6800
    # Para cada destino u < 3^s, el término aditivo no negativo implica
    # m <= u 2^j/3^w < 2^j 3^(s-w) <= modulo. Basta el intervalo indicado.
    visitas = defaultdict(list)
    for m in range(1, modulo):
        x, w = m, 0
        for j in range(h+4):
            if x in metas:
                for s in metas[x]:
                    if s>=w and 2**j*3**(s-w)<=modulo:
                        visitas[x,s].append((m,j,2**j*3**(s-w)))
            a = x&1
            x = (x*(1+2*a)+a)//2
            w += a
    for r, (y,p) in solas.items():
        assert visitas[y,p] == [(r,h,modulo)]
        assert not visitas[3*y+y%3,p+1]
        izq = [v for v in visitas[y//3,p-1] if v[0]<r]
        assert filas[r] == [y,p,[list(v) for v in izq[:1]]]
    print('Control directo',h,len(solas),'cortes y',modulo-1,'visitantes.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--datos', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    opciones = parser.parse_args()
    casos = defaultdict(dict)
    for linea in opciones.datos.read_text().splitlines():
        h, r, *fila = json.loads(linea)
        assert r not in casos[h]
        casos[h][r] = fila
    assert sorted(casos)==[16,17,18]
    for h in casos:
        comprobar(casos[h],json.loads(opciones.pendientes.read_text()),h)
