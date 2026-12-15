"""Contraste de las ternas terminales por predecesores físicos."""
from argparse import ArgumentParser
from collections import defaultdict
import hashlib
import json
from multiprocessing import Pool
from pathlib import Path
import re

import numpy as np

from verificar_continuaciones import estructura, rotar
from verificar_itinerarios import tabla_raices

AQUI = Path(__file__).resolve().parent


def iniciar(datos):
    global LLAVES, PESOS, TABLAS, TERNAS
    LLAVES, PESOS, TABLAS = datos
    TERNAS = sorted({tuple(map(int, re.findall(r'\d+', linea)[:3]))
                     for linea in (AQUI/'UnaDatos.lean').read_text().splitlines()
                     if linea.strip().startswith('⟨')})
    assert len(TERNAS) == 190


def reconstruir(l, p):
    # La red de predecesores de estructura() procede de dos sitios enteros
    # por terna. La primera fecha usa sólo el filtro, sin imponerle padre.
    redes = [TABLAS[k] for k in LLAVES[l-64:l+p+65]]
    pasado = [set(redes[0])]
    for red in redes[1:]:
        pasado.append({i for i, arcos in red.items() if any(j in pasado[-1] for j, _ in arcos)})
    vivos = pasado[-1]
    for s in range(128+p, 64+p, -1):
        vivos = {j for i in vivos for j, _ in redes[s][i] if j in pasado[s-1]}
    restos = {i: np.zeros(1, dtype=np.uint64) for i in vivos}
    for b in range(1, p+1):
        mod = 2**b
        inv = (1+mod*(2-b%2))//3
        assert 3*inv % mod == 1
        s = p+65-b
        ant = defaultdict(list)
        for i, v in restos.items():
            for j, a in redes[s][i]:
                if j in pasado[s-1]:
                    ant[j].append(((v+v+mod-1)*inv) % mod if a else v+v)
        restos = {j: vs[0] if len(vs)==1 else np.concatenate(vs) for j, vs in ant.items()}
    return restos


def comprobar(fila):
    l, z, w, p, usos, huella, referencias = fila
    assert PESOS[l] == w
    estados = reconstruir(l, p)
    digest = hashlib.sha256()
    indices = [defaultdict(list) for _ in range(3)]
    for i in sorted(estados):
        v = np.sort(estados[i])
        digest.update(i.to_bytes(2, 'big'))
        digest.update(v.size.to_bytes(8, 'big'))
        digest.update(v.astype('<u8', copy=False).tobytes())
        e, k = divmod(i, 190)
        q = pow(3, 2**(p-2)-w-e-3, 2**p)
        assert q*pow(3, w+e+3, 2**p) % 2**p == 1
        lista = rotar(v, q, p)
        for tabla, etiqueta in zip(indices, [(e,), (e, TERNAS[k][2]), (e, *TERNAS[k])]):
            tabla[etiqueta].append(lista)
    assert digest.hexdigest() == huella
    for tabla, referencia in zip(indices, referencias):
        minimos = [2**p]*3
        testigos = [None]*3
        tallas = []
        for etiqueta, vectores in sorted(tabla.items()):
            u = np.unique(np.concatenate(vectores)) if len(vectores)>1 else vectores[0]
            tallas.append(len(u))
            delta = np.diff(np.append(u, np.uint64(int(u[0])+2**p)))
            assert int(delta.sum()) == 2**p and int(delta.min()) > 0
            distancia = delta.copy()
            for j in range(min(3, len(u)-1)):
                if j:
                    distancia += np.roll(delta, -j)
                d = int(distancia.min())
                if d < minimos[j]:
                    minimos[j] = d
                    testigos[j] = [list(etiqueta), int(u[distancia.argmin()])]
        assert referencia == [len(tabla), sum(tallas), max(tallas), minimos, testigos], (l, referencia)
    return l


def principal(ruta, procesos):
    filas = [json.loads(x) for x in ruta.read_text().splitlines()]
    assert len(filas) == len({v[0] for v in filas})
    orden = sorted(filas, key=lambda v: -v[3])
    with Pool(procesos, initializer=iniciar, initargs=(estructura(),)) as grupo:
        vistos = set(grupo.imap_unordered(comprobar, orden, chunksize=1))
    assert vistos == {v[0] for v in filas}
    print('Verificadas por predecesores', len(vistos), 'ventanas con las tres agrupaciones.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--procesos', type=int, required=True)
    parser.add_argument('--testigos', type=Path, required=True)
    args = parser.parse_args()
    principal(args.testigos, args.procesos)
