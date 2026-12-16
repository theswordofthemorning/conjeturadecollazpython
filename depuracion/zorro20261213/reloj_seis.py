"""Buscar un potencial por resto del nivel y del aditivo. Enteros en unidades de 1/4096."""
from argparse import ArgumentParser
from pathlib import Path

UNIDAD = 4096
NIVELES = 32
RESTOS = 64


def doses(x):
    return (x & -x).bit_length()-1


def construir(ajustes, comunes):
    f = [[0]*RESTOS for _ in range(NIVELES)]
    for paso in range(ajustes+1):
        tabla = []
        for i in range(NIVELES):
            e = doses(3**i-1) if i else 7
            w = []
            for a in range(RESTOS):
                if a % 2:
                    w.append(UNIDAD+f[i][a])
                elif a and doses(a) < e:
                    w.append(UNIDAD*(1+doses(a)))
                else:
                    w.append(UNIDAD*(2+e))
            for _ in range(comunes):
                v = w.copy()
                for a in range(0, RESTOS, 2):
                    if not a and not i:
                        continue
                    peor = max(w[b//2 % RESTOS]+w[((3*b+1-3**i)//2) % RESTOS]
                               for b in (a, a+RESTOS))
                    v[a] = min(w[a], UNIDAD+(peor+1)//2)
                w = v
            tabla.append(w)
        tarifas = []
        for i in range(NIVELES):
            candidatos = []
            for a in range(1, RESTOS, 2):
                peor = max(3*tabla[(i+1) % NIVELES][((3*b+1)//2) % RESTOS] +
                           tabla[i-1][((b-3**((i-1) % NIVELES))//2) % RESTOS]
                           for b in (a, a+RESTOS))
                candidatos.append((peor+3)//4)
            m = max(candidatos)
            tarifas.append(max(q-f[i][2*j+1] for j, q in enumerate(candidatos)))
            for j, q in enumerate(candidatos):
                a = 2*j+1
                f[i][a] = (3*f[i][a]+7*(q-m))//10
    # Desplazar todas las entradas por la misma cantidad para tener naturales.
    tabla = [[w+16*UNIDAD for w in fila] for fila in tabla]
    return tarifas, tabla


def guardar(destino, ajustes, comunes):
    h, w = construir(ajustes, comunes)
    destino.write_text('\n'.join(' '.join(map(str,[t]+fila)) for t, fila in zip(h, w))+'\n')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--ajustes', type=int, required=True)
    p.add_argument('--comunes', type=int, required=True)
    guardar(**vars(p.parse_args()))
