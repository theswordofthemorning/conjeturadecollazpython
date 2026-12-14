"""Envolventes hacia delante y últimas paridades hacia atrás."""
from argparse import ArgumentParser
from pathlib import Path

from control_franjas import construir, hijos, tapado


def vivas(tabla):
    bandas = {(1, 1): (500, 500)}
    cola = [(1, 1)]
    for z, c in cola:
        if not c:
            continue
        for j, d, x, y, _ in hijos(z, c, *bandas[z, c]):
            if tapado(tabla, j, d, x, y):
                continue
            l, r = bandas.get((j, d), (4250, 0))
            if x < l or r < y:
                bandas[j, d] = min(x, l), max(y, r)
                cola.append((j, d))
    return bandas


def retroceso(bandas):
    clave = 1, 0
    camino = [(*clave, *bandas[clave], 0, 0)]
    for k in range(1, 24):
        objetivo, distancia, l, r, _, _ = camino[-1]
        anteriores = []
        for (z, c), (x, y) in sorted(bandas.items()):
            if not c:
                continue
            for j, d, _, _, a in hijos(z, c, x, y):
                if (j, d) != (objetivo, distancia):
                    continue
                u = max(x, (2*l-a)//3**a)
                v = min(y, (2*r+3**a-1)//3**a)
                if u <= v:
                    anteriores.append((z, c, u, v, a, (c+a) % 2))
        if k == 23:
            assert {f[4] for f in anteriores} == {0, 1}
            print('Predecesores restantes a distancia 23', anteriores)
        else:
            (padre,) = anteriores
            camino.append(padre)
    return camino


def fuente(bandas, camino):
    filas = [
        '/- Generado por control_final.py. Los índices cuentan desde la primera fusión. -/',
        'import Encierro', 'namespace Franjas',
        'structure Fila where', '  z : Nat', '  c : Nat', '  r : Banda',
        'def vivas : List Fila := [']
    fichas = [f'  ⟨{z},{c},({x},{y})⟩' for (z, c), (x, y) in sorted(bandas.items())]
    filas.append(',\n'.join(fichas)+']')
    filas.append('def objetivo : Nat → Fila')
    for i, (z, c, x, y, _, _) in enumerate(camino):
        filas.append(f'  | {i} => ⟨{z},{c},({x},{y})⟩')
    filas.append('  | _ => ⟨0,0,(0,0)⟩')
    for j, lado in enumerate(['izquierda', 'derecha'], 4):
        palabra = ''.join(str(f[j]) for f in camino[:0:-1])
        print(lado, palabra)
        filas.append(f'def {lado} : List Nat := ['+', '.join(palabra)+']')
    return '\n'.join(filas+['end Franjas', ''])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    bandas = vivas(construir())
    print('Envolventes alcanzables por las reglas de intervalo', len(bandas))
    camino = retroceso(bandas)
    args.salida.write_text(fuente(bandas, camino), encoding='utf-8')
