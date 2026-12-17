"""Dos orígenes adyacentes de la misma pareja y contraste del corte de Principia."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
from control_visita_siete import trayectoria


def cotejar(maximo):
    for t in range(maximo+1):
        u, q = 9*t+7, 24*t+19
        for origen, pasos in [(16*u, 4), (4*q-2, 5)]:
            assert trayectoria(origen, pasos)[0][-1] == u
            assert trayectoria(origen+1, pasos)[0][-1] == 9*u+1
    print(f't=0..{maximo}, {2*(maximo+1)} pares adyacentes comprobados en positivos')


def contar(datos):
    nodos = datos['nodes']
    aristas = datos['edges']
    vista = datos['inv']['said-duran']
    assert datos['snap'] == 1797500151082
    notas = set(vista['core'])
    papers = set(vista['pap'])
    autor = vista['a']
    grupo = notas | papers | set(vista['next']) | set(vista['lean']) | {autor}
    pares = {(i, j, r) for i, j, r in aristas if i in grupo and j in grupo}
    menciones = {i for i, j, r in pares if r == 'mention' and j == autor}
    directas = {i for i, j, r in pares if r == 'paper' and j in papers}
    assert not (menciones & directas) and notas == menciones | directas
    assert len(directas) == 6 and len(menciones) == 19
    assert {j for i, j, r in aristas if i in notas and r == 'lean'} == {1729, 1863, 2099}
    assert all(nodos[j]['id'].startswith('L:GapTwo') for j in (1729, 1863, 2099))
    print('Nodos, aristas', len(nodos), len(aristas))
    print('Tipos', sorted(Counter('autor' if x.get('au') else x['k'] for x in nodos).items()))
    print('Vista de autor', len(grupo), 'nodos y', len(pares), 'aristas internas')
    print('Aristas', sorted(Counter(r for _, _, r in pares).items()))


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('--maximo', type=int, required=True)
    opciones.add_argument('--mapa', type=Path, help='data.json de la captura pública de las 09:35 UTC')
    args = opciones.parse_args()
    if args.maximo < 0:
        opciones.error('El máximo debe ser no negativo.')
    cotejar(args.maximo)
    if args.mapa:
        contenido = args.mapa.read_bytes()
        print('SHA-256', sha256(contenido).hexdigest())
        contar(json.loads(contenido))
