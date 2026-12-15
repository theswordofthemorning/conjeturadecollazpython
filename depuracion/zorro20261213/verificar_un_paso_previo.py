"""Reproducir la lectura del reloj uno en cada entero del corte final."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from verificar_bloques import avanza
from verificar_enlace_previo import firme, M


def verificar(ruta, pendientes):
    lista = json.loads(pendientes.read_text())
    tabla = {(w, c): [int(m, 16) for m in fila] for w, c, _, fila in
             map(json.loads, (ruta/'un_paso_previo_20261215.jsonl').read_text().splitlines())}
    d = len(next(iter(tabla.values())))-1
    assert all(len(l) == d+1 for l in tabla.values())
    esperadas = {r['indice']: r['formula'] for r in
                 map(json.loads, (ruta/'cruce_un_paso_20261215.jsonl').read_text().splitlines())}
    cruzadas = Counter()
    nuevas = Counter()
    tardias = Counter()
    primeros = Counter()
    for r in lista:
        assert firme(r, 16)
        x, w = avanza(r, 16)
        mascaras = tabla[w, x%3]
        vistos = [0]*(d+1)
        usados = [0]*(d+1)
        fecha = d+1
        for i in range(1 << d):
            n = r+M*i
            y, v = avanza(n, 16)
            assert v == w
            encontrado = False
            s = 0
            for j in range(d+1):
                if 3**v < 1 << (16+j):
                    break
                assert n <= y
                if i < 1 << j:
                    m, resto = divmod(2*y-1, 3)
                    paso = 2*3**(v+1)
                    if resto == 0 and paso <= M << j:
                        assert 0 < m and avanza(m, 1) == (y, 1)
                        # Se evalúa el primer representante de cada clase.
                        if m >= n:
                            assert paso < M << j
                            tardias[j] += 1
                        vistos[j] |= 1 << s
                        fecha = min(fecha, j)
                        if not encontrado:
                            nuevas[j+16] += 1
                    usados[j] |= 1 << s
                if y%3 == 2 and 2*y <= 3*n and (2*3**(v+1) <= M << j):
                    encontrado = True
                if i < 1 << j and encontrado:
                    cruzadas[j+16] += 1
                a = y%2
                s = 2*s+a
                v += a
                y = (3*y+1)//2 if a else y//2
        assert vistos == mascaras
        assert all(not (m & ~u) for m, u in zip(mascaras, usados))
        primeros[fecha+16] += 1
    print('Orígenes del último corte', len(lista) << d)
    print('Primeras fechas por padre', sorted(primeros.items()))
    print('Primeras visitas por corte', sorted(nuevas.items()))
    print('Clases con visita acumulada', sorted(cruzadas.items()))
    print('Requieren esperar en la clase', sum(tardias.values()))
    assert all(cruzadas[h] == n for h, n in esperadas.items())
    print('OK. Cada máscara coincide con los visitantes físicos permitidos por la pendiente.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    args = parser.parse_args()
    verificar(args.ruta, args.pendientes)
