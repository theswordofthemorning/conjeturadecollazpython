"""Levantar por una congruencia e invertir por el último impar, sin cota de reloj externa."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_bandas_fase3 import punto
from verificar_bloques import avanza, clasificar


def revisar(salida, pendientes, longitudes):
    restos = sorted(json.loads(pendientes.read_text()))
    assert len(restos) == 6800
    vecinos = set()
    for r in restos:
        x,w = avanza(r,16)
        d = (x+1)%2
        z = (x+d*3**(w+2))//2
        v = clasificar(r+589824*d,17,z,w+2)
        assert v != 1
        if v:
            vecinos.add(r)
    print('Padres con izquierdo fijo, sin visita posible',len(vecinos),len(restos)-len(vecinos))
    assert len(vecinos) == 1915
    clases = iter(map(json.loads,(salida/'clases_ruptura_20261215.jsonl').read_text().splitlines()))
    testigos = iter(map(json.loads,(salida/'ruptura_20261215.jsonl').read_text().splitlines()))
    cambios = Counter()
    for s in longitudes:
        votos = {s+1: [], s+2: []}
        for r in restos:
            x,w = avanza(r,16)
            q = pow(3**s,-1,4)
            d = ((q << s)-1-x)*pow(3**(w+2),-1,4 << s)%(4 << s)
            n = r+589824*d
            h = 18+s
            y,u = avanza(n,h)
            fila = next(testigos)
            assert fila[:5] == [s,r,n,y,u]
            assert avanza(n,h-2)[0] == 4*y and u == w+s
            sitios = [(17,avanza(n,16)[0]//2,w+2),(h-1,2*y//3,u+1),
                      (h,y,u+2),(h,y//3,u+1),(h,3*y+2,u+3)]
            estados = []
            for i, (reloj,z,p) in enumerate(sitios):
                testigo = fila[5+i]
                res = clasificar(n,reloj,z,p)
                assert bool(testigo) == (res == 2)
                if res == 1:
                    cambios[s,i] += 1
                if testigo:
                    m,j,B = testigo
                    destino,v = avanza(m,j)
                    assert 0 < m < n and destino == z and v <= p
                    assert B == (3**(p-v) << j) <= 9 << reloj
                estados.append(res)
            a,b,f,g,t = estados
            assert (a == 2) == (r in vecinos) and f == b
            assert s == 1 or (f == a and not t)
            assert clasificar(n,h-1,2*y,u+2) == clasificar(n,h-1,6*y+1,u+3) == 0
            votos[s+1].append(0)
            votos[s+2].append(int(f == 2)+2*int(min(g,t) == 2))
        for k, codigos in votos.items():
            fila = punto('abc_ruptura',s,k,restos,codigos)
            fila['fecha'] = '2026-12-15'
            assert fila == next(clases)
    assert next(clases,None) is None and next(testigos,None) is None
    print('Posibles cambios de orden', dict(cambios))
    assert not cambios
    print('Progresiones y votos cotejados',len(restos)*len(longitudes),2*len(restos)*len(longitudes))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    parser.add_argument('--longitudes', nargs='+', type=int, required=True)
    args = parser.parse_args()
    revisar(args.salida,args.pendientes,args.longitudes)
