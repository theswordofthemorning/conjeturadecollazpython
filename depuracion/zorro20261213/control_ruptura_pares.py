"""Primera ruptura por PP tras s impares. La unidad es la progresión de un padre."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from control_bandas_fase3 import punto
from control_bloques import visita
from control_pares_separados import alzar, padres
from control_salida_ocho import escribir


def medir(salida, longitudes):
    datos = padres()
    assert len(datos) == 6800
    with (salida/'ruptura_20261215.jsonl').open('w') as testigos, \
            (salida/'clases_ruptura_20261215.jsonl').open('w') as clases:
        for s in longitudes:
            h = 16+s
            columnas = {s+1: [], s+2: []}
            registro = Counter()
            for r, x, p in datos:
                n, y, u = alzar(r,x,p,'I'*s+'PP')
                assert y%3 == 2 and u == p+s
                base = (x+3**(p+2)*((n-r)//589824))//2
                inicial = visita(n,17,base,p+2)
                izquierdo = visita(n,h+1,2*y//3,u+1)
                f = visita(n,h+2,y,u+2)
                a = visita(n,h+2,y//3,u+1)
                b = visita(n,h+2,3*y+2,u+3)
                assert bool(f) == bool(izquierdo)
                if s >= 2:
                    assert bool(f) == bool(inicial) and not b
                assert not visita(n,h+1,2*y,u+2) and not visita(n,h+1,6*y+1,u+3)
                columnas[s+1].append(0)
                columnas[s+2].append(int(bool(f))+2*int(bool(a and b)))
                registro[bool(inicial),bool(f),bool(a and b)] += 1
                registro['derecho'] += bool(b)
                escribir(testigos,[s,r,n,y,u,inicial,izquierdo,f,a,b])
            print('Longitud', s, 'izquierdo a 17, F, terna', dict(registro))
            for h1, votos in columnas.items():
                fila = punto('abc_ruptura',s,h1,[r for r,x,p in datos],votos)
                fila['fecha'] = '2026-12-15'
                escribir(clases,fila)
                print('Longitud, plazo, códigos 0 a 3', s, h1, *[votos.count(i) for i in range(4)])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--longitudes', nargs='+', type=int, required=True)
    args = parser.parse_args()
    assert min(args.longitudes) >= 1 and len(set(args.longitudes)) == len(args.longitudes)
    medir(args.salida, args.longitudes)
