"""B01. Cobertura por altura, resto y terna con un voto por longitud."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
import hashlib
import json
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from control_continuaciones import decidir, potencias, preparar, reducir
from control_reloj_cuatro import firmas

AQUI = Path(__file__).resolve().parent
INICIO, FIN = 276214, 315966
NOMBRE = 'testigos_terminal_20261215.jsonl'
ADICIONAL = 'segunda_ventana_20261215.jsonl'


def seleccion(filas):
    tabla = potencias()
    cubiertas = [set() for _ in range(3)]
    posibles = {}
    for l, z, w, niveles in filas:
        p, _, _, gs = niveles[-1]
        for m, g in enumerate(gs[:3], 1):
            for d in range(min(p, FIN-l-8)+1):
                L = l+8+d
                if not decidir(l, m, z, L, tabla, 0):
                    continue
                if 1 << d <= g:
                    cubiertas[m-1].add(L)
                if m == 2:
                    posibles[L] = max(l, posibles.get(L, 0))
    sin_dos = sorted(set(range(INICIO, FIN+1)).difference(*cubiertas[:2]))
    sin_tres = sorted(set(sin_dos)-cubiertas[2])
    assert len(sin_dos) == 908 and sin_tres == [279062, 286196, 295446]
    usos = defaultdict(list)
    for L in sin_dos:
        usos[posibles[L]].append(L)
    # Además de la elección común, comprobar las tres longitudes de frontera
    # con el menor d disponible para cada m y el tope anterior de separación.
    for L in sin_tres:
        for m in (1, 2, 3):
            l = max(l for l, z, w, niveles in filas if l+8 <= L <= l+8+niveles[-1][0]
                    and decidir(l, m, z, L, tabla, 0))
            usos[l]
    usos[276266]
    return usos


def iniciar(datos):
    global ARCOS, FRANJAS, PESOS, TERNAS
    ARCOS, FRANJAS, PESOS = datos
    TERNAS = sorted(firmas('Una'))


def conjuntos(pasos, p):
    # Desde cada estado vivo se generan las palabras de izquierda a derecha.
    vivos = set(range(380))
    for f in pasos[:64]:
        vivos = {t for i, ts in ARCOS[f] if i in vivos for t in ts}
    futuro = {i for i, _ in ARCOS[pasos[-1]]}
    for f in pasos[-2:63+p:-1]:
        futuro = {i for i, ts in ARCOS[f] if any(t in futuro for t in ts)}
    capas = [dict(ARCOS[f]) for f in pasos[64:64+p]]

    @lru_cache(None)
    def restos(j, i):
        if j == p:
            return np.zeros(int(i in futuro), dtype=np.uint64)
        mod = 1 << (p-j)
        lista = []
        for t in capas[j].get(i, ()):
            a = t//190-i//190+pasos[j+64][2]
            assert a in (0, 1)
            v = restos(j+1, t)
            if len(v):
                lista.append(((2*v-1)*pow(3, -1, mod)) & (mod-1) if a else 2*v)
        return np.concatenate(lista) if lista else np.empty(0, dtype=np.uint64)

    resultado = {i: v for i in sorted(vivos) if len(v := restos(0, i))}
    restos.cache_clear()
    return resultado


def unir(grupos):
    return {k: np.unique(np.concatenate(v)) for k, v in grupos.items()}


def particiones(estados):
    por_resto = defaultdict(list)
    for i, v in estados.items():
        por_resto[i//190, TERNAS[i%190][2]].append(v)
    restos = unir(por_resto)
    por_altura = defaultdict(list)
    for (e, t), v in restos.items():
        por_altura[e,].append(v)
    return unir(por_altura), restos, {(i//190, *TERNAS[i%190]): v for i, v in estados.items()}


def medir(grupos, w, p):
    mod = 1 << p
    limites = [mod]*3
    responsables = [None]*3
    total = mayor = 0
    for k, v in sorted(grupos.items()):
        total += len(v)
        mayor = max(mayor, len(v))
        q = pow(3, -(w+k[0]+3), mod)
        r = (v*q) & (mod-1)
        r.sort()
        cola = np.concatenate((r, mod+r[:3]))
        for m in range(1, min(4, len(r))):
            diferencias = cola[m:m+len(r)]-r
            j = int(diferencias.argmin())
            g = int(diferencias[j])
            assert g > 0
            if g < limites[m-1]:
                limites[m-1] = g
                responsables[m-1] = [list(k), int(r[j])]
    return [len(grupos), total, mayor, limites, responsables]


def calcular(tarea):
    l, z, w, niveles, usos = tarea
    p, a, b, gs = niveles[-1]
    assert w == PESOS[l]
    estados = conjuntos(FRANJAS[l-64:l+p+65], p)
    huella = hashlib.sha256()
    for i, v in estados.items():
        v.sort()
        assert (v[1:] > v[:-1]).all()
        huella.update(i.to_bytes(2, 'big')+len(v).to_bytes(8, 'big'))
        huella.update(v.astype('<u8', copy=False).tobytes())
    grupos = particiones(estados)
    assert [len(grupos[0].get((e,), ())) for e in (0, 1)] == [a, b]
    valores = [medir(g, w, p) for g in grupos]
    assert valores[0][3] == gs[:3]
    assert all(u <= v <= t for u, v, t in zip(*(x[3] for x in valores)))
    return [l, z, w, p, usos, huella.hexdigest(), valores]


def generar(procesos, salida, segunda):
    filas = list(map(json.loads, (AQUI/'testigos_continuaciones_20261214.jsonl').read_text().splitlines()))
    # Segundo ensayo, separado del tablero. Retroceder una ventana desde
    # el último hueco que dejó el resto. Conservar el plazo propio de l.
    usos = {286166: [286196]} if segunda else seleccion(filas)
    tareas = [(*fila, usos[fila[0]]) for fila in filas if fila[0] in usos]
    tareas.sort(key=lambda v: -v[3][-1][0])
    datos = preparar()
    with Pool(procesos, initializer=iniciar, initargs=(datos,)) as grupo:
        resultados = sorted(grupo.imap_unordered(calcular, tareas, chunksize=1))
    with (salida/(ADICIONAL if segunda else NOMBRE)).open('w', encoding='utf-8') as archivo:
        for fila in resultados:
            print(json.dumps(fila, separators=(',', ':')), file=archivo)


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--procesos', type=int, required=True)
    argumentos.add_argument('--salida', type=Path, required=True)
    argumentos.add_argument('--segunda', action='store_true')
    opciones = argumentos.parse_args()
    generar(opciones.procesos, opciones.salida, opciones.segunda)
