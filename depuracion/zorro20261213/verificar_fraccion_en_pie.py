"""Recalcular las primeras visitas por índice del origen e inversión desde el último impar."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from verificar_bloques import avanza, clasificar
from verificar_enlace_previo import firme, M


def comprobar(ruta, pendientes, tope):
    tabla = {r: (w, fila) for r, w, fila in map(json.loads,
             (ruta/'fraccion_en_pie_20261215.jsonl').read_text().splitlines())}
    lista = json.loads(pendientes.read_text())
    assert len(tabla) == len(lista) == 6800 and sorted(tabla) == sorted(lista)
    grupos = Counter()
    for r in lista:
        peso, visitas = tabla[r]
        assert len(visitas) == tope-15 and firme(r, 16)
        assert avanza(r, 16)[1] == peso
        anteriores = {}
        for d in range(tope-15):
            halladas = [0, 0, 0]
            actuales = {}
            for i in range(1 << d):
                n = r+M*i
                h = 16+d
                if not firme(n, h):
                    continue
                x, w = avanza(n, h)
                s = 0
                y = avanza(n, 16)[0]
                for _ in range(d):
                    s = 2*s+y%2
                    y = (3*y+1)//2 if y%2 else y//2
                assert x == y and w == peso+s.bit_count() and s not in actuales
                estado = clasificar(n, h, x, w+2)
                actuales[s] = estado
                previo = anteriores[s//2] if d else 0
                if previo:
                    assert estado >= previo
                elif estado:
                    halladas[estado] += 1 << s
                grupos[h, s, w, estado] += 1
            assert [int(z, 16) for z in visitas[d]] == halladas[2:0:-1]
            anteriores = actuales
    print('Corte, clases sin descenso por pendiente, con F, sólo en cola, grupos por palabra y peso, grupos mixtos')
    for h in range(16, tope+1):
        corte = {(s, w) for g, s, w, _ in grupos if g == h}
        cuenta = [sum(grupos[h, s, w, e] for s, w in corte) for e in range(3)]
        mixtos = sum(0 < grupos[h, s, w, 0] and grupos[h, s, w, 2] > 0 for s, w in corte)
        print(h, sum(cuenta), cuenta[2], cuenta[1], len(corte), mixtos)
    print('OK. Lista de Lean y primeras visitas coinciden en todos los padres y prefijos.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    parser.add_argument('--tope', type=int, required=True)
    args = parser.parse_args()
    comprobar(args.ruta, args.pendientes, args.tope)
