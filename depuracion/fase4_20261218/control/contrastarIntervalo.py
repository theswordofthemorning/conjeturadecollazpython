"""Cotejo por fuerza directa en los bordes y precios de las familias nuevas."""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import visita
from inicioDesdeCero import leer, escribir, camino


def chicos(limite, destinos, peso):
    # Se visitan literalmente todos los y. Para z>=x basta l<2p.
    # Para z<x gana siempre l=p=0.
    total = 0
    for x in range(1, limite+1):
        fichas = {z: (0, 0, -z) for z in range(1, x)}
        for y in range(1, x):
            u, w = y, 0
            for l in range(1, 2*peso):
                w += u % 2
                u = (u+1)//2+u if u % 2 else u//2
                if w > peso:
                    break
                if u not in fichas or (w, l, -y) < fichas[u]:
                    fichas[u] = (w, l, -y)
        for z in range(1, destinos+1):
            dato = fichas.get(z)
            for p in range(peso+1):
                esperado = None
                if dato and dato[0] <= p:
                    esperado = dato[0], dato[1], -dato[2]
                for k in (1, 3, 7):
                    assert visita(x, z, p, k) == esperado, (x, z, p, k, esperado)
                total += 1
    print('Bordes', total, 'triples, tres tamaños de bloque.')


def contar(evidencia, archivo):
    datos = leer(evidencia/'visitasCompletas.csv')
    previos = leer(evidencia/'visitas49.csv')
    antes = leer(evidencia/'vecinosForzados.csv')
    assert len(datos) == len(previos) == len(antes) == 6800
    c = Counter()
    nuevos = []
    for h, a, g in zip(datos, previos, antes):
        r, t, v = h['padre'], h['t'], h['tritos']
        assert (r, t) == (a['padre'], a['t']) == (g['padre'], g['t'])
        assert (a['j14'] < 0 or v >= 0) and (a['j0'] < 0 or v == 0)
        c[v] += 1
        if v < 0:
            continue
        if a['j14'] >= 0:
            assert a['j0'] >= 0 or v > 0
            continue
        assert g['cubierto0'] == g['cubierto14'] == 0
        x, y, j, d = (h[k] for k in ('origen', 'socio', 'j0', 'd0'))
        z, w = camino(x, j)
        u, p = camino(y, d)
        assert z[-1] == u[-1] and 0 < y < x == r+589824*t
        assert d > 49 and j > 34 and z[-2] != u[-2]
        delta = p[-1]-w[-1]
        assert delta <= 0 or delta == 2+v
        m, n = 2**j*3**max(delta, 0), 2**d*3**max(-delta, 0)
        assert 0 < y < x < m and 0 < n <= m
        nuevos.append((r, t, v, j, d, w[-1], p[-1], x, y, m, n))
    assert c[0] == 644 and c[-1] == 5439 and len(nuevos) == 12
    escribir(archivo, 'padre t tritos j d w p origen socio paso_origen paso_socio', nuevos)
    print('Frecuencias de nivel mínimo', sorted(c.items()))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for k in ('limite', 'destinos', 'peso'):
        p.add_argument('--'+k, type=int, required=True)
    p.add_argument('--evidencia', type=Path, required=True)
    p.add_argument('--familias', type=Path, required=True)
    args = p.parse_args()
    contar(args.evidencia, args.familias)
    chicos(args.limite, args.destinos, args.peso)
